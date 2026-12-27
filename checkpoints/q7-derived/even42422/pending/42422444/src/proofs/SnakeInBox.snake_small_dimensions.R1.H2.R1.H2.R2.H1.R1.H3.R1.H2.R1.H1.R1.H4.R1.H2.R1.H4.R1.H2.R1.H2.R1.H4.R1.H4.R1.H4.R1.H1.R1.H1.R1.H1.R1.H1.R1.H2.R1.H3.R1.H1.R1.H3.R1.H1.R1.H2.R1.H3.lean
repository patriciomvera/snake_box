import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 828755800930730020) (lf 90117)) (node (lf 15235080355) (lf 9150422815860589019164) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1026922978078392378) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 972891874627551240) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 9060483112) (lf 855785096081817648) (lf 1663115)) (node (lf 7449485359) (lf 102259413696552) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 136347898544200) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315186360) (lf 8191327223218675843084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3556941843) (lf 102263910219834) (lf 7969930297422576746566) (lf 3556941843)) (node (lf 135802505322663) (lf 102261024309300) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 936830094608564244) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 6125039690877872898070) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 9329164374) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691421857) (lf 100062001168438) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 127553683800072) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 6272631660065350516762) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138823) (lf 102263641554955) (lf 972878685588357156) (lf 1138823)) (node (lf 125355399856260) (lf 85770363273244) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 9150503900445091135552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 105562444922932) (lf 7969930285327948841008) (lf 1187979)) (node (lf 16040583343) (lf 105561572507688) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 1026932873683042380) (lf 6510223433) (lf 6510223433)) (node (lf 14093884496544902529086) (lf 828750302298767380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100065692762246) (lf 105558888153099) (lf 1071984269562069086) (lf 100065692762246)) (node (lf 34638576050203) (lf 119852807815220) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 936857582399258694) (lf 6510321755) (lf 6510321755)) (node (lf 3375405) (lf 1044925283570057238) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 136348770959456) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 1116992771199778870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1062975421309026468) (lf 882795691481792520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539287) (lf 7969732118148251156512) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630618117) (lf 85766739034123) (lf 828759099599880230) (lf 4630618117)) (node (lf 819750800901554310) (lf 1035913683048071196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140365) (lf 9150611986836148224064) (lf 51132727140365) (lf 51132727140365)) (node (lf 958565) (lf 6051225687487578062860) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 136348502523956) (lf 972886383511928902) (lf 1140957193)) (node (lf 3691421747) (lf 6443155496) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 126452293746774) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 1261056276323008520) (lf 9328918600) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12685107357) (lf 126450683002932) (lf 12685107357) (lf 12685107357)) (node (lf 122610177917086) (lf 909804095508938760) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 7969786155846221561878) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1116992771602710582) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 972870983906312200) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 972878685319921696) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 3489988619) (lf 7969876236634862157862) (lf 1368199)) (node (lf 12550758563) (lf 125351036878888) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 136347495612488) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136356019617974) (lf 1044928581433901068) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1204243) (lf 981884783653765174) (lf 7969930293024530235454) (lf 1204243)) (node (lf 34638307581975) (lf 1117019159478976552) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 126452293746784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 1026932871938015243) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 126452293746740) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738600517664) (lf 720658405899026440) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522881) (lf 1044942875756363798) (lf 3522881) (lf 3522881))) (node (node (lf 88521290514576) (lf 981870486713958428) (lf 88521290514576) (lf 88521290514576)) (node (lf 1026932878448541828) (lf 981886979388653626) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16644907238) (lf 130854232637448) (lf 16644907238) (lf 16644907238)) (node (lf 3506545) (lf 7969930276531855818784) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 828759099465662500) (lf 155659)) (node (lf 1351717) (lf 864776896805077020) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 918839882200711232) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 127557845057544) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321394720901) (lf 126450682626059) (lf 972878686393663536) (lf 86321394720901)) (node (lf 4228243495) (lf 102261024309288) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1117004865827684428) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 6124994653782087483412) (lf 1040507) (lf 1040507))) (node (node (lf 10537312389) (lf 1026922978950807610) (lf 1044953874094030918) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 102263037575220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 999883787524096026) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227943) (lf 7674566193072293806102) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 1035947770123173978) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 100064014434358) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604253569890156580) (lf 101165807435784) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391821) (lf 891813891624452122) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 9060728843) (lf 7674728330355460833316) (lf 1204363)) (node (lf 56627600613411) (lf 8486421093999130017820) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698520779) (lf 1035933474257289280) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 112155286732811) (lf 936853188446388286) (lf 1695889)) (node (lf 401449) (lf 6443040808) (lf 401449) (lf 401449)) (node (lf 14027440332) (lf 1026940568519524438) (lf 14027440332) (lf 14027440332)) (node (lf 3162371) (lf 7969714097152671875092) (lf 3162371) (lf 3162371))) (node (node (lf 1543675913) (lf 1116998269764829248) (lf 1543675913) (lf 1543675913)) (node (lf 11585104749883086422042) (lf 136347495497780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 999913474740699216) (lf 6510321693) (lf 6510321693)) (node (lf 3506477) (lf 7969741119849947774998) (lf 3506477) (lf 3506477))) (node (node (lf 6375612447) (lf 1035953265466703883) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8486484158687564480566) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 999889283538255880) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 7969741125347505913888) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 85771235803164) (lf 855785095410728998) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 1116998269160849472) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 8456142859) (lf 936859785516154954) (lf 3288473609)) (node (lf 12550856883) (lf 8456421416) (lf 12550856883) (lf 12550856883)) (node (lf 14161584277) (lf 1117012562409160794) (lf 14161584277) (lf 14161584277)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 126450682888203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 720657306387382280) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506491) (lf 891813891356016662) (lf 3506491) (lf 3506491))) (node (node (lf 14966841503) (lf 981870486713860124) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8486367067296275890234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 891809487940616200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 1044939577892519968) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2751602697) (lf 100064886702120) (lf 7969930279830390702118) (lf 2751602697)) (node (lf 2885984269) (lf 837769590141796392) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 1035947767908483144) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 1044931879968833548) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3422773267) (lf 1035927976698888203) (lf 7674737355146901635140) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 918834384642424884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 1117018060370149476) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 8191246162823429537812) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 1117004867103031372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 837769592691966006) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 792716001010696200) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 1044943975268007958) (lf 3342661) (lf 3342661))) (node (node (lf 105563922071696) (lf 1116978477548339228) (lf 105563922071696) (lf 105563922071696)) (node (lf 47834058006599) (lf 102263037804602) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960171) (lf 999903577189629960) (lf 16040960171) (lf 16040960171)) (node (lf 3473779) (lf 1044953871543894048) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 7453277329477995986980) (lf 548883)) (node (lf 6778331173) (lf 864776898818342940) (lf 6778331173) (lf 6778331173)) (node (lf 48933166948361) (lf 1026926274868215872) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 9060728872) (lf 1044939578966261808) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 105557948629032) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8486484170782192386124) (lf 16040845519) (lf 16040845519)) (node (lf 958557) (lf 7010438369321756573716) (lf 958557) (lf 958557))) (node (node (lf 5838659603) (lf 1116994970222805003) (lf 8191327257303536304202) (lf 5838659603)) (node (lf 136902151184567) (lf 981890277923356724) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825607806998102042) (lf 936838890701586468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375401) (lf 8781370837496880168982) (lf 3375401) (lf 3375401))) (node (node (lf 103914654638229) (lf 119855828156506) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 8412634131997808754742) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 999887084514967560) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 1044943975536443418) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 85765396856843) (lf 1044943976207532068) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1026906483659030556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 8412697187890150195264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 119855827861556) (lf 891820490707484740) (lf 1302663)) (node (lf 4362477585) (lf 112155958018088) (lf 4362477585) (lf 4362477585)) (node (lf 14027440272) (lf 125351037239382) (lf 14027440272) (lf 14027440272)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 5972877321) (lf 105561572507659) (lf 5972877321) (lf 5972877321)) (node (lf 105015911211163) (lf 112156629106740) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 675616911396012040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 828755799991205910) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 1117019159478976523) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1035927976699232310) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777123) (lf 882796790993436680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375457) (lf 7453250305681208459296) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 85771235885084) (lf 936849888703545382) (lf 13221798021)) (node (lf 26940786647049) (lf 100059182432296) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 1026932871938015304) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 7969732107153134878732) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 999917876880851032) (lf 5436219409)) (node (lf 12550824083) (lf 119855223881768) (lf 12550824083) (lf 12550824083)) (node (lf 118761350267028) (lf 1026940570264436826) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326221) (lf 1044931880505704468) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 9329164360) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705583) (lf 125351037239348) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 792714901499052040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 999900282413105174) (lf 3277119) (lf 3277119))) (node (node (lf 6509830173) (lf 1116978477548240924) (lf 6509830173) (lf 6509830173)) (node (lf 11953940559313576148996) (lf 1026922976333332538) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 104465953177608) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3285391) (lf 8191237162221244547104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 105562444922920) (lf 1071984265803972646) (lf 1138699)) (node (lf 1351106279309082636) (lf 100061329932328) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 7449747535) (lf 126450683084872) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456473) (lf 999900281742016524) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 1044946177378304068) (lf 14161191059)) (node (lf 105015777091735) (lf 1026920777309929524) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 666609718516678668) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 8191291198819703324692) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 9060483158) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 891795194289242120) (lf 1876195) (lf 1876195)) (node (lf 3260743) (lf 1044949472826228758) (lf 3260743) (lf 3260743))) (node (node (lf 3422871587) (lf 819740899860201500) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 972885277557686280) (lf 15235375275) (lf 15235375275)) (node (lf 3408249) (lf 6272640672762163413028) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1044931881579446308) (lf 1138821)) (node (lf 6778429477) (lf 85768350007324) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 918839882871832640) (lf 1663051) (lf 1663051)) (node (lf 202317522141232) (lf 6124985642184786214924) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 253969) (lf 100064886702132) (lf 7674737344151785357360) (lf 253969)) (node (lf 12819226795) (lf 105559559241768) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1117004865827766348) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941693) (lf 1044917586854330388) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546408279781031942) (lf 105562176553024) (lf 1044957173300052048) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 1116998268757737524) (lf 16644513974) (lf 16644513974)) (node (lf 122060489244826) (lf 101166210834470) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522857) (lf 828752501456273430) (lf 3522857) (lf 3522857))) (node (node (lf 846764701413228692) (lf 126452897726560) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197695649) (lf 981884780365398070) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497435301) (lf 765702099425329160) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 6125057710773940551712) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 837755296490422283) (lf 8191327236412815376420) (lf 1409359877)) (node (lf 100617059360931) (lf 8412697168098940895260) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 1026926274868412480) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 125351036878859) (lf 999906881764573252) (lf 1695903)) (node (lf 105564995960976) (lf 1035940071326973992) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107586579) (lf 1035953265466703958) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 7969732111551181389844) (lf 3350935) (lf 3350935))) (node (node (lf 5972959241) (lf 9060401224) (lf 5972959241) (lf 5972959241)) (node (lf 855787295844155546) (lf 112158642372660) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451415) (lf 765688905285599240) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359031) (lf 8191120063133374562326) (lf 3359031) (lf 3359031))) (node (node (lf 10805829783) (lf 136347898544139) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 999890383049900040) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 855785095008075808) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 1116978478555529244) (lf 1071957877524906022) (lf 188423)) (node (lf 1400875) (lf 112155286732840) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 119852807929928) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 828755799320117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 100064618528822) (lf 130857454469230) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 8456503336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775720983) (lf 1035953265466703968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 1035953265466703924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332555800609) (lf 936830091722391560) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408193) (lf 7969849206241004863510) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820304) (lf 864776894657495068) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369609413) (lf 8043699252721969889338) (lf 15369609413) (lf 15369609413)) (node (lf 136904835916005) (lf 114361557975048) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408241) (lf 8191246169420499304480) (lf 3408241) (lf 3408241)))) (node (node (node (lf 614411) (lf 9060401192) (lf 1044931881982099498) (lf 614411)) (node (lf 1433647) (lf 1035927976698888232) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1117018059967332424) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 7969885229540465754124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 8191327254005001420868) (lf 12013756563)) (node (lf 105015642841255) (lf 864793387331960884) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 936825696159399948) (lf 6510288969) (lf 6510288969)) (node (lf 3391773) (lf 6272586621870053474326) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 126450683002891) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047604256) (lf 9150449851752004452406) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 999881586956746760) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 1044957169407737878) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 837755297430192156) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 1116994970223116346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129757540335786) (lf 972886377069330440) (lf 129757540335786) (lf 129757540335786)) (node (lf 3506553) (lf 7305658340891777351716) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 7010528450110397169700) (lf 286725)) (node (lf 12013887651) (lf 864776895194464284) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 9150620990736868098106) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 999913472794427400) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 6442778635) (lf 882806693846089776) (lf 1155085)) (node (lf 3154468903) (lf 918836583665713192) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 981896874993303628) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315055288) (lf 1071984264059142156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3557007381) (lf 981886979388424203) (lf 8191291226307494019142) (lf 3557007381)) (node (lf 135802505322647) (lf 1026922976333217844) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 101165137092630) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178785) (lf 6493974572352735019030) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 119853210615819) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1026920777310076982) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 738678302235164680) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260747) (lf 6493992588950267789338) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 9060286475) (lf 999900283352629284) (lf 1204359)) (node (lf 125355399856260) (lf 8043699236229295472668) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214411) (lf 981890277923536960) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 9060286516) (lf 8191327243009885143088) (lf 1187975)) (node (lf 1450033) (lf 112155286896680) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 9150621000632472748108) (lf 53331750363153) (lf 53331750363153)) (node (lf 14093884496544902398014) (lf 7010483405318030360596) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100066162565254) (lf 981890277923356683) (lf 100066162565254) (lf 100066162565254)) (node (lf 11585104751532957909034) (lf 6443040820) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869901) (lf 972891876573773904) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 6494001593950499291158) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 9060728928) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 100064014549046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1062977070777794724) (lf 891802890870751240) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359067) (lf 1044925284241145888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 85771235688476) (lf 7305703377987562766374) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1116978477548699676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052440094493458500) (lf 1026926276613275712) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 958517) (lf 828747003226963980) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 136347495333899) (lf 999907981276201030) (lf 2214731789)) (node (lf 3959857203) (lf 125351037157416) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 136347898544214) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 7674593213570546450452) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 125353386082376) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 136347495612468) (lf 12953559197) (lf 12953559197)) (node (lf 14967062686) (lf 936825693675814920) (lf 14967062686) (lf 14967062686)) (node (lf 3391803) (lf 8191147084731138834454) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 85766739132444) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 864793387868880954) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 127554757672968) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 999900283084193824) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 9328558120) (lf 7674737338654227218470) (lf 1630343)) (node (lf 837765199679471754) (lf 126450682724392) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697804) (lf 8456421448) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 828759097855049740) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 100064618610742) (lf 1044953873557159998) (lf 1543675923)) (node (lf 65424633159703) (lf 126452293746728) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 136347898544224) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 1035940071326973963) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 136347898544180) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600452128) (lf 738672804676943880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 105563922088092) (lf 85768349843484) (lf 105563922088092) (lf 105563922088092)) (node (lf 1630279) (lf 102261024538682) (lf 1630279) (lf 1630279)) (node (lf 16644907236) (lf 891817184522125320) (lf 16644907236) (lf 16644907236)) (node (lf 3539313) (lf 8191291205416773091360) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 7010555471708161441828) (lf 286731)) (node (lf 29139809902627) (lf 8412580074508629049372) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964745) (lf 105558888218688) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 1071975465952673800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112710479126669) (lf 136348502523944) (lf 999900284157935664) (lf 112710479126669)) (node (lf 7449468967) (lf 1026922976333217832) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 112158642454604) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 6272568606372032331796) (lf 1007707) (lf 1007707))) (node (node (lf 85771907383428) (lf 1035930177937129530) (lf 1044957172628963398) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 105557948629044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 101165808132128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260711) (lf 7969714098252183502870) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186389) (lf 1035947767908483083) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 918834385313693750) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603345245796859940) (lf 891800691847462920) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3457357) (lf 936849887898239002) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 85764591550471) (lf 1044942876695887908) (lf 1335435)) (node (lf 56628540153895) (lf 9150503880653881835548) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 1116998268757917760) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 9060401204) (lf 999903583229689918) (lf 1302667)) (node (lf 532529) (lf 125351037042728) (lf 532529) (lf 532529)) (node (lf 114912791199888) (lf 1035947767908483158) (lf 114912791199888) (lf 114912791199888)) (node (lf 3187075) (lf 1044923084412551188) (lf 3187075) (lf 3187075))) (node (node (lf 5972877333) (lf 1116998268757737483) (lf 5972877333) (lf 5972877333)) (node (lf 103916399583387) (lf 8456306740) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 127557308424272) (lf 6241755165) (lf 6241755165)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9150566945342316298294) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 127554354970632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539291) (lf 8191102054232423186464) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 981870486713761803) (lf 882806693175001126) (lf 13221601413)) (node (lf 26940786663461) (lf 1026906485403975708) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052440094493409292) (lf 112155958018120) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8121147479) (lf 828752500785184780) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 9329164340) (lf 972891881070067792) (lf 5435957257)) (node (lf 12282388643) (lf 119853210615848) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 119855223930970) (lf 14564237461) (lf 14564237461)) (node (lf 3178765) (lf 7969759133148945661972) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 136348502523976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1035947767908483124) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051161) (lf 738671705165299720) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522875) (lf 909828289865531414) (lf 3522875) (lf 3522875))) (node (node (lf 8191210140627843104918) (lf 85768349745180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 936845484885409800) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 7305793446681575456800) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899086345) (lf 102258474024971) (lf 1044949473899970598) (lf 4899086345)) (node (lf 3288637453) (lf 864791188308672552) (lf 3288637453) (lf 3288637453)) (node (lf 5436465227) (lf 1117012562409111624) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144792) (lf 882806691430170636) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10134659219) (lf 1116992771199516683) (lf 7969885260326791331908) (lf 10134659219)) (node (lf 101717107957927) (lf 100061329932340) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 1117019159881777254) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 1044943975133790228) (lf 3424537) (lf 3424537))) (node (node (lf 8043618172539877081226) (lf 119855827861590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 8486340043499488362550) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 101165136265224) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7674755344256643710998) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 85770363109404) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 981886979791339578) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906463915) (lf 127556100014088) (lf 15906463915) (lf 15906463915)) (node (lf 3506547) (lf 8781623044573571514400) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 7674638258362913259556) (lf 548899)) (node (lf 29139809902597) (lf 918820090991411228) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852041) (lf 1035933474257174592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449747505) (lf 5682263784414951669772) (lf 7449747505) (lf 7449747505))) (node (node (lf 918813498284261508) (lf 8456044555) (lf 7305793455477668479024) (lf 918813498284261508)) (node (lf 12819243183) (lf 918839882200645672) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 9150566957436944203852) (lf 1712209) (lf 1712209)) (node (lf 208915397509212) (lf 7674521155976508391444) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 3691241495) (lf 1116994971498381370) (lf 1044953874362466378) (lf 3691241495)) (node (lf 12886417590) (lf 105559559241780) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 972867687720615972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 6125057705276382412822) (lf 3408169) (lf 3408169))) (node (node (lf 103914654638221) (lf 119855223881739) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 8486421108292781178934) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307766132933) (lf 127554086502408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 1044949473094664218) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 85771235524636) (lf 7969930278730879074340) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1116978477548617756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 8486484164185122619456) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 6051207673089068548108) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 119852807651339) (lf 909834889216999492) (lf 1433735)) (node (lf 105564995960976) (lf 981896874993221672) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027423888) (lf 126450683084886) (lf 14027423888) (lf 14027423888)) (node (lf 3285391) (lf 828752501322055700) (lf 3285391) (lf 3285391))) (node (node (lf 2214764553) (lf 112159246352456) (lf 2214764553) (lf 2214764553)) (node (lf 102816351084699) (lf 1026932871938015284) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001999) (lf 720652908340805640) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473717) (lf 7305676347593705472022) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1116992771199860790) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643271) (lf 891803990382395400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408225) (lf 828759099197227040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 882795696851353733) (lf 1026906483658555399) (lf 972878685722574886) (lf 882795696851353733)) (node (lf 1333091880732508196) (lf 102258474123304) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886871749) (lf 1035940071326974024) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800631) (lf 1044925282898968588) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 100064618414134) (lf 127557845844056) (lf 10805715085)) (node (lf 837769598262853778) (lf 125351037239336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094467220) (lf 9150621008329054142554) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 891813891221798932) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 112159246434380) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672815) (lf 126450683084852) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 101165002031112) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 127555698081814) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777233) (lf 85770363011100) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 1035930175722291258) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 107764488110088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309935) (lf 1044942876427452448) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 9060286504) (lf 828759099868315690) (lf 106507)) (node (lf 164929965735948) (lf 981884780365135912) (lf 164929965735948) (lf 164929965735948)) (node (lf 5302214727) (lf 136347495694408) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 127555697999884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 102263641669690) (lf 7969930296323065118788) (lf 10403111059)) (node (lf 101717107859607) (lf 1035927976698888244) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 666609718919331852) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 1044949472692011028) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 6443155467) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 8043645207327418089526) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 909809593067159560) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 8191327228716233981974) (lf 3293511) (lf 3293511))) (node (node (lf 6644097059) (lf 8043600157037493141532) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 981886981804605498) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723248842) (lf 999906875724562440) (lf 130857723248842) (lf 130857723248842)) (node (lf 3424633) (lf 6494001601647080685604) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 882806693040783396) (lf 1204357)) (node (lf 11074289796) (lf 1026906483658915868) (lf 11074289796) (lf 11074289796)) (node (lf 99739700883462732043010058) (lf 8043699256020504772672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696717360) (lf 6272559594774731063308) (lf 24696717360) (lf 24696717360))) (node (node (lf 647185) (lf 102258474123275) (lf 7969885249331675054128) (lf 647185)) (node (lf 16040452267) (lf 1026926274868150312) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 112158642536524) (lf 5436448841) (lf 5436448841)) (node (lf 17181802684) (lf 828747003763834900) (lf 17181802684) (lf 17181802684))) (node (node (lf 100615985488019) (lf 105562444988480) (lf 1071984268622544976) (lf 100615985488019)) (node (lf 136352328261814) (lf 105561572507700) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489179290) (lf 101166479269930) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 7305649325995941199894) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228684) (lf 126450683084811) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197630113) (lf 100062001283126) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062977070778040516) (lf 792723697592205320) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408215) (lf 6272631663363885400096) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 837755301926486044) (lf 1044953871812329508) (lf 2483101701)) (node (lf 127005338427555) (lf 9150566931048665137180) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1035933474257371200) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7305586270103599759372) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 125353654517812) (lf 127556503666756) (lf 1695919)) (node (lf 105564995960976) (lf 1117004865827602472) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 1117018059967332438) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 1044925283435839508) (lf 3449251) (lf 3449251))) (node (node (lf 1261056276323024916) (lf 5771952139) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 846779546229620890) (lf 119852807929908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 792710503452475400) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 828759098526138390) (lf 3408183) (lf 3408183))) (node (node (lf 12819112095) (lf 85765396955164) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1026920779055136822) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 127554489204744) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 882806692772347936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 1116978477548142603) (lf 1044939578295173158) (lf 319495)) (node (lf 10994520702000933650442) (lf 5771788328) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306155323533) (lf 6443155528) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130791) (lf 7010528436916257636364) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 100064886964278) (lf 7674737351848366751806) (lf 14027071633)) (node (lf 1387172460461588500) (lf 1035953265466703912) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48934106488855) (lf 1117018059967332448) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 127555698065428) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 112159246516300) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 1117018059967332404) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332555735073) (lf 972858889278226440) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440961) (lf 7305793441184017317910) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910173) (lf 85766739230748) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931077) (lf 918836585008037946) (lf 13758931077) (lf 13758931077)) (node (lf 136355080093924) (lf 118759604551688) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441009) (lf 1044943975939096608) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155211) (lf 5771689995) (lf 909828291207708714) (lf 1155211)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 125352782102600) (lf 7449731143) (lf 7449731143)) (node (lf 141303956054201) (lf 1044943974596919308) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 1044953873959813188) (lf 14161240211)) (node (lf 105015642841239) (lf 102259413696564) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 936825696562053132) (lf 8120967257) (lf 8120967257)) (node (lf 3440925) (lf 828747003898052630) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 136348502523990) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926222913568) (lf 918834384642572342) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 127553415331848) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 828750302701420570) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 8043618171436002656284) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 102263037886522) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857051963562) (lf 999907975236206600) (lf 130857051963562) (lf 130857051963562)) (node (lf 3539321) (lf 7674593222366639472676) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 7969759141945038684196) (lf 548869)) (node (lf 15235113123) (lf 864776896133988380) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1035930177333149754) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 127557308121096) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167620109) (lf 125351036780555) (lf 891813893100847152) (lf 5167620109)) (node (lf 4228243499) (lf 102260353220648) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 112156629188684) (lf 16040730831) (lf 16040730831)) (node (lf 1121531562716496056) (lf 5682272796012252938260) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3556941829) (lf 981886982677020730) (lf 1044949476047454278) (lf 3556941829)) (node (lf 7010591510958326464662) (lf 1035930175722176564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 936831194120192022) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 828750302432985110) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 119856096346202) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 1035927976699035702) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603345245797105732) (lf 747685501624123400) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3293515) (lf 828753601236353050) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 112159246352395) (lf 127555698196516) (lf 1335431)) (node (lf 15302172804) (lf 918820092333621276) (lf 15302172804) (lf 15302172804)) (node (lf 120410282221763) (lf 105559559422016) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007715) (lf 7305577262904345001996) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 4832264203) (lf 1044957171152568368) (lf 1302673)) (node (lf 3288719401) (lf 5771952168) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 1117004866230616140) (lf 5436416017) (lf 5436416017)) (node (lf 17249018049) (lf 7305631310497920057364) (lf 17249018049) (lf 17249018049))) (node (node (lf 819742003734659206) (lf 105559559241739) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 125351037042740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869853) (lf 972891876976427088) (lf 6241869853) (lf 6241869853)) (node (lf 3440941) (lf 828753600967917590) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 8456503307) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 981884780768084022) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 936838887815544840) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 6494001599448057430048) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 85770967367708) (lf 7969786164642314584102) (lf 4630683653)) (node (lf 1035927981061849222) (lf 85770363469852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 9150620994035402981440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 6272613637970259607564) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 136348770959412) (lf 127556637884486) (lf 5435957261)) (node (lf 3557187603) (lf 126450683002920) (lf 3557187603) (lf 3557187603)) (node (lf 14564352197) (lf 1026940568519573594) (lf 14564352197) (lf 14564352197)) (node (lf 3178761) (lf 8191102047635353419796) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 125353654517832) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565801365660) (lf 8456421428) (lf 105565801365660) (lf 105565801365660)) (node (lf 122610177917086) (lf 127552744161288) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440955) (lf 855785094336987158) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 918820090991149084) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 864793388808405050) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 101166881308680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 127555698163744) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2751537157) (lf 100064618266664) (lf 7969885243834116915238) (lf 2751537157)) (node (lf 3288686629) (lf 136347495333928) (lf 3288686629) (lf 3288686629)) (node (lf 1062962225558880396) (lf 119853210615880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 7010555458514021908492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 100062001020939) (lf 1044957172092092478) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 136347898544168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7674737328758622568468) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 1035940073810214988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 837769591081353270) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738332016672) (lf 747680004065902600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195205) (lf 7969885235038023893014) (lf 3195205) (lf 3195205))) (node (node (lf 864779649745649808) (lf 1026906483658752028) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47833655337027) (lf 1035930175722405946) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960227) (lf 936853181466918920) (lf 16040960227) (lf 16040960227)) (node (lf 3359091) (lf 1044949473497317408) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3539325) (lf 7231916400593078714404) (lf 548875)) (node (lf 3557072931) (lf 8486367050803601473564) (lf 3557072931) (lf 3557072931)) (node (lf 48933703852101) (lf 981890277923422272) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 127558247759880) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 136347495235595) (lf 127555698294832) (lf 112710479093893)) (node (lf 7449600047) (lf 1116994970222805032) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 981896875395989580) (lf 14966972615) (lf 14966972615)) (node (lf 1007675) (lf 6493929535256949604372) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 1071984267951456326) (lf 1237015)) (node (lf 9076653869361651826838) (lf 918839882200645684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 936836691275677728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 1117012562409111563) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197744801) (lf 8043699250522946633782) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425541) (lf 936836688792256520) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 999900282681540634) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 85764591550475) (lf 7674737337554715590692) (lf 1597579)) (node (lf 56628540137507) (lf 981870486714236956) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698537163) (lf 105561572687936) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 5771788299) (lf 127556101013566) (lf 1433739)) (node (lf 401425) (lf 136347495497768) (lf 401425) (lf 401425)) (node (lf 114912791199888) (lf 1117012562409111638) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139))) (node (node (lf 2214780937) (lf 1116998270033264704) (lf 2214780937) (lf 2214780937)) (node (lf 105015911276715) (lf 112155958018100) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 127557308473424) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 1044926383081701398) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 981884782781349942) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 792724797103849480) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 1044926383752790048) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 981870490002604060) (lf 891813892429758502) (lf 11074183301)) (node (lf 22542605918217) (lf 9150620974244193681436) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 981896874993221704) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 837769595309211702) (lf 999913478834339920) (lf 3288604689)) (node (lf 12282388627) (lf 1026940568519524392) (lf 12282388627) (lf 12282388627)) (node (lf 14497235140) (lf 8486529214475047567450) (lf 14497235140) (lf 14497235140)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 136348770959432) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 1117012562409111604) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690051153) (lf 747678904554258440) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211583) (lf 936849887629803542) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 1026906483658653724) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 102260353335354) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 972874282441244680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 7674728328156437577760) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899282953) (lf 102263909990440) (lf 8191327237512327004198) (lf 4899282953)) (node (lf 1351106279309082636) (lf 100060390408232) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 5436465223) (lf 119855223881800) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299993) (lf 909828289194442764) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10403094675) (lf 100064618856502) (lf 8191246189211708604484) (lf 10403094675)) (node (lf 101717107957911) (lf 981884780365135924) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 87969184874504) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 7674755343157132083220) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 119852807929867) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 9150422830154240180278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 855766396733407240) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 7969930271034297679894) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 819740898920677404) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8412697184591615311930) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 891820483057057800) (lf 16040878251) (lf 16040878251)) (node (lf 3252619) (lf 1044957170078826528) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 7969786163542802956324) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 85767678918684) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095364) (lf 1116998268757803072) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 24696963152) (lf 5903624713299868942348) (lf 24696963152) (lf 24696963152))) (node (node (lf 918820095555379338) (lf 100064618266676) (lf 7674728336952530599984) (lf 918820095555379338)) (node (lf 16040468655) (lf 105558888153128) (lf 16040468655) (lf 16040468655)) (node (lf 5436465229) (lf 1026932871938179148) (lf 5436465229) (lf 5436465229)) (node (lf 2105581) (lf 7969669061156398088212) (lf 2105581) (lf 2105581))) (node (node (lf 5838725143) (lf 102263642112058) (lf 8191327260602071187536) (lf 5838725143)) (node (lf 136352328261814) (lf 1026926274868150324) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 127554355683364) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 6272631657866327261206) (lf 3424553) (lf 3424553))) (node (node (lf 103914386137229) (lf 119856096591962) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 9150503894947532996662) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132901) (lf 1071944679626637320) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 8191327230915257237530) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 819740897712504843) (lf 8191291207615796346916) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 85770363387932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 9150566950839874437184) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 6272568601973985820684) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 119856096297012) (lf 936856486981271620) (lf 1695879)) (node (lf 12886352046) (lf 112156629106728) (lf 12886352046) (lf 12886352046)) (node (lf 1728595) (lf 136347495694422) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 5972959253) (lf 112155286896651) (lf 5972959253) (lf 5972959253)) (node (lf 855787295844221098) (lf 1035940071326974004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 738667307118723080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 7674611229068567592982) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 126452897923174) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 100064014630966) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643239) (lf 936839987327189000) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440993) (lf 7969786161343779700768) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 1026906483658555403) (lf 999900283486847014) (lf 1105927)) (node (lf 1333088032240467976) (lf 105557411659816) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112713566560397) (lf 1117004865827602504) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 100064886849590) (lf 1071975470918910040) (lf 11879456909)) (node (lf 1387172460461703204) (lf 126450683084840) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14497120404) (lf 1035947769519194202) (lf 14497120404) (lf 14497120404)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 112155958018059) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 136347495694388) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 855765297221763080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 1071957876451164182) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 819740897712701468) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 1116994970222919738) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266164902) (lf 108863999754248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342703) (lf 7674737335355692335136) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 112159246352424) (lf 7010555475006696325162) (lf 221195)) (node (lf 164929563033612) (lf 100062001020968) (lf 164929563033612) (lf 164929563033612)) (node (lf 6375989323) (lf 8456503368) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 7305793435686459179020) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 102259413696523) (lf 8191291225207982391364) (lf 12013723795)) (node (lf 135802102669479) (lf 1116992771199516724) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 792710508083281932) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 8191327227616722354196) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 9328918614) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 864791190456238134) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 936831191234035720) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 1044953870872805398) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 819740900531290140) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1026922976333529146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723248810) (lf 127556502716424) (lf 130857723248810) (lf 130857723248810)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 85770966892555) (lf 891813892295540772) (lf 1335429)) (node (lf 15302172834) (lf 1035913683047874588) (lf 15302172834) (lf 15302172834)) (node (lf 12175202411205714526218) (lf 918839883542921280) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007735) (lf 6493920523659648335884) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 102263909990452) (lf 8191246178216592326704) (lf 647215)) (node (lf 12819226791) (lf 1035933474257109032) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 8486529206778466173004) (lf 6510223437) (lf 6510223437)) (node (lf 69826438225983) (lf 6125039689778361270292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 819742003734659206) (lf 918839882200645643) (lf 1044957173836922968) (lf 819742003734659206)) (node (lf 16644571321) (lf 112155286896692) (lf 16644571321) (lf 16644571321)) (node (lf 120410617757850) (lf 936845487771353136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260715) (lf 7674584207470803320854) (lf 3260715) (lf 3260715))) (node (node (lf 846763051944411276) (lf 136348502524000) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7121298999747529801888) (lf 1026920777310191670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062977070778040484) (lf 101166075904008) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424599) (lf 6493992592248802672672) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 1044957170347261988) (lf 4630585349)) (node (lf 127005875298467) (lf 981870489130188828) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 105561572769856) (lf 51132727140421) (lf 51132727140421)) (node (lf 135255098540210) (lf 7674521151578461880332) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7600842271574581133446) (lf 126452897726516) (lf 909835988728627270) (lf 7600842271574581133446)) (node (lf 12886352016) (lf 112158642372648) (lf 12886352016) (lf 12886352016)) (node (lf 1728707) (lf 125352782102614) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 8781388850795878055956) (lf 3482023) (lf 3482023))) (node (node (lf 1261056275651919880) (lf 119855827861576) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 855786745484361882) (lf 6443155508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424664121374) (lf 101164465094664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 819740897712603164) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 792726996127137800) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539297) (lf 891813892027105312) (lf 3539297) (lf 3539297)))) (node (node (node (lf 581639) (lf 85770967695388) (lf 7305793449980110340134) (lf 581639)) (node (lf 11745452195) (lf 119852807651368) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 125351037157448) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 981884783385329718) (lf 7969885257028256448574) (lf 14027202705)) (node (lf 1499191) (lf 1117018059967332392) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 125352782102624) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326223) (lf 7969849205141493235732) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 112156629106699) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405487) (lf 125352782102580) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 127553281097736) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473729) (lf 7674728322658879438870) (lf 3473729) (lf 3473729))) (node (node (lf 106113677893777) (lf 918820090991247388) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 8412634134196832010298) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 122058139484168) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457393) (lf 7674755349754201849888) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1269899) (lf 9328836648) (lf 936849888971980842) (lf 1269899)) (node (lf 3288719399) (lf 100064014286888) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1117019159478976584) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 1044946173620207628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 102263641784378) (lf 1044957172494745668) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 102260353220660) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 999876090942701580) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 7305604289999667413014) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875818004) (lf 9060728918) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691421881) (lf 100061330079798) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 1071939182068416520) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 7674566195271317061658) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 837755299040804892) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 8486529196882861523002) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941733) (lf 127556636950536) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 7969741127546529169444) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 1044928583044513828) (lf 548871)) (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 1116994970625966138) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735119) (lf 999917870841004040) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 125353654517800) (lf 936849889374634032) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 981886979388424232) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1026932871938097228) (lf 13893198023) (lf 13893198023)) (node (lf 1153058409375531192) (lf 5903633724897170210836) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537312403) (lf 102263910301754) (lf 8191327255104513048646) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1116994970222805044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 101165405528090) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 7305631311597431685142) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638235) (lf 1026940568519524363) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744825) (lf 1116992771199664182) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603345245797105700) (lf 792721498568917000) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3342667) (lf 882806692369694746) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 9060401163) (lf 7305793448880598712356) (lf 1597575)) (node (lf 1368103) (lf 8412634117704157593628) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1026926274868330560) (lf 13758980291) (lf 13758980291)) (node (lf 1007667) (lf 7453151215494289850380) (lf 1007667) (lf 1007667))) (node (node (lf 1433745) (lf 9328721972) (lf 891817192172601406) (lf 1433745)) (node (lf 4362477609) (lf 119852807815208) (lf 4362477609) (lf 4362477609)) (node (lf 101553310987325458780586000) (lf 119853210615894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249009856) (lf 7674566191972782178324) (lf 17249009856) (lf 17249009856))) (node (node (lf 2214780949) (lf 1035933474257109003) (lf 2214780949) (lf 2214780949)) (node (lf 11585104751532957843482) (lf 126450682888244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 999913474338046032) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 9329164384) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 8412697182392592056374) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 56631493189671) (lf 972867685371379720) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440987) (lf 828753601639006240) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 85767678558219) (lf 1044931881713664038) (lf 10000375941)) (node (lf 1035927981531652230) (lf 8486529180390187106332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249052440094493458444) (lf 1035933475868033088) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8523817079) (lf 828750301761896460) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 9060728884) (lf 1071965575314260038) (lf 2214731785)) (node (lf 3959873587) (lf 136347495612456) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 1035947767908532314) (lf 14564352149) (lf 14564352149)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 126452897726536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 119853210615860) (lf 1564735) (lf 1564735)) (node (lf 14966964382) (lf 675621309442588680) (lf 14966964382) (lf 14966964382)) (node (lf 3473723) (lf 882806692101259286) (lf 3473723) (lf 3473723))) (node (node (lf 14966579351) (lf 85767678656540) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 864793389479493690) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 882802288551657480) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 1071957877122252832) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4899020805) (lf 100059182333963) (lf 8191246172719034187814) (lf 4899020805)) (node (lf 3288686605) (lf 8456142888) (lf 3288686605) (lf 3288686605)) (node (lf 1062963875027648652) (lf 1026940568519524424) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161204) (lf 7969786150348663422988) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812127763) (lf 100064887046198) (lf 1071984267414585406) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 100060390408244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 1035953267077333092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 7969885233938512265236) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 1117004865827602443) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 7527109351664846848054) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12986944727638820388896) (lf 765694402843820040) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227973) (lf 8191246163922941165590) (lf 3227973) (lf 3227973))) (node (node (lf 105563922088080) (lf 1035913683047710748) (lf 105563922088080) (lf 105563922088080)) (node (lf 56629748359235) (lf 1116994970223034426) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040960203) (lf 972881979022753800) (lf 16040960203) (lf 16040960203)) (node (lf 3391859) (lf 8191327234213792120864) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 7305703376888051138596) (lf 286739)) (node (lf 3557105701) (lf 9150449837458353291292) (lf 3557105701) (lf 3557105701)) (node (lf 44535120437257) (lf 105559559307328) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 130857453862920) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 136348770959400) (lf 1071957878195994672) (lf 702640716170477700)) (node (lf 11879702699) (lf 102263037575208) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8412697194487219961932) (lf 16040714439) (lf 16040714439)) (node (lf 1007709) (lf 828744804740546580) (lf 1007709) (lf 1007709))) (node (node (lf 3691175955) (lf 1035930178205564986) (lf 1044949476315889738) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 105558888153140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 936836691678330912) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326247) (lf 1044923084546768918) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 918834385984782390) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425509) (lf 972865486348091400) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539277) (lf 1044942876024799258) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 7969885242734605287460) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 85768350122012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 981890278326222912) (lf 14698504387) (lf 14698504387)) (node (lf 111830139851395718072385586) (lf 1044916486805815308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 9328836660) (lf 1071961177267748926) (lf 1695883)) (node (lf 4362477609) (lf 8456306728) (lf 4362477609) (lf 4362477609)) (node (lf 114912791199888) (lf 119855223881814) (lf 114912791199888) (lf 114912791199888)) (node (lf 3219847) (lf 6272631656766815633428) (lf 3219847) (lf 3219847))) (node (node (lf 5972959255) (lf 105562176995392) (lf 5972959255) (lf 5972959255)) (node (lf 105015911276699) (lf 981896874993221684) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 666609712007053320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 6494019608349008805910) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 125352782102539) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1026920777310273590) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 101166210138120) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 828755800662294560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 85768349646859) (lf 909828290939273254) (lf 13221666949)) (node (lf 26940786663433) (lf 1116978477951549468) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 112156629106760) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 7674584201973245181964) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 837769590141796363) (lf 127557308973136) (lf 5436088337)) (node (lf 12550824099) (lf 1117012562409111592) (lf 12550824099) (lf 12550824099)) (node (lf 14497235092) (lf 9150612001129799385178) (lf 14497235092) (lf 14497235092)) (node (lf 3244301) (lf 7674638249566820237332) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 9060728904) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 119855223881780) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051105) (lf 765693303332175880) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244351) (lf 972878684648833046) (lf 3244351) (lf 3244351))) (node (node (lf 4362346525) (lf 1035913683047612444) (lf 4362346525) (lf 4362346525)) (node (lf 11953832472922519257092) (lf 102261024423994) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 127555160375304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260783) (lf 7969876233336327274528) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760605864921497911300) (lf 105557411561483) (lf 1044957170481479718) (lf 79791760605864921497911300)) (node (lf 164929965735972) (lf 918834384642424872) (lf 164929965735972) (lf 164929965735972)) (node (lf 6376005711) (lf 125351037239368) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299961) (lf 936849886958714892) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013707411) (lf 100064014286859) (lf 1044943978355015748) (lf 12013707411)) (node (lf 105015777091751) (lf 100062001020980) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288983) (lf 114357464334344) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 7969930269934786052116) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 119856096297046) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 864791188845625398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 882787994900283400) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 8191291199919214952470) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8486484160886587736122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 936856480001851400) (lf 16040681643) (lf 16040681643)) (node (lf 3375481) (lf 1071984265401319456) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 8191147092427720228900) (lf 1106053)) (node (lf 3557072901) (lf 981870486714122268) (lf 3557072901) (lf 3557072901)) (node (lf 12101460473106039078920) (lf 105561572573248) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 24696963120) (lf 6051198665889813790732) (lf 24696963120) (lf 24696963120))) (node (node (lf 918820095354028164) (lf 100059182432267) (lf 7969876242132420296752) (lf 918820095354028164)) (node (lf 11745452199) (lf 981890277923356712) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 1035940071327137868) (lf 5436465225) (lf 5436465225)) (node (lf 2105533) (lf 8191029990041315360788) (lf 2105533) (lf 2105533))) (node (node (lf 5838921751) (lf 102263037575179) (lf 1044953874765119568) (lf 5838921751)) (node (lf 136352328261814) (lf 1035933474257109044) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 101166210785318) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457321) (lf 6493992586751244533782) (lf 3457321) (lf 3457321))) (node (node (lf 720662262378037388) (lf 125351037239307) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197695665) (lf 918834387998048310) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 747687700647411720) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 1044953871141240858) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 1044949473765752868) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 981870487116922908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140427) (lf 981890280339488832) (lf 51132727140427) (lf 51132727140427)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 9328918580) (lf 972885284000301124) (lf 1433759)) (node (lf 11879694480) (lf 1026932871938015272) (lf 11879694480) (lf 11879694480)) (node (lf 6107619411) (lf 8456503382) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 5972860937) (lf 5771952135) (lf 5972860937) (lf 5972860937)) (node (lf 855787295844221082) (lf 1117004865827602484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909938767) (lf 747674506507681800) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522869) (lf 7969759134248457289750) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 126452293746699) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8486529194683838267446) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 972868784883023880) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473761) (lf 1044931881311010848) (lf 3473761) (lf 3473761)))) (node (node (node (lf 73735) (lf 1035913683047514123) (lf 127555698212902) (lf 73735)) (node (lf 1333091880732491784) (lf 4832264232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130306155323589) (lf 112158642372680) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 1044926382410612748) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 918834384642424843) (lf 1071978769453793374) (lf 14026940557)) (node (lf 1387172460461703188) (lf 136347495694376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232775721031) (lf 1117012562812010586) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 981896874993221643) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 8456503348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555800657) (lf 891794094777597960) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375425) (lf 7305766419586253045782) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 837755296490618908) (lf 6510092321) (lf 6510092321)) (node (lf 15369543875) (lf 102263037689914) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 111063023042568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375473) (lf 7969885240535582031904) (lf 3375473) (lf 3375473)))) (node (node (node (lf 352267) (lf 112155286634507) (lf 7969786166841337839658) (lf 352267)) (node (lf 164929965686796) (lf 1026920777309929512) (lf 164929965686796) (lf 164929965686796)) (node (lf 7449731147) (lf 1035953265466703944) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 7674728317161321299980) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161207443) (lf 102263910105146) (lf 1044949475913236548) (lf 14161207443)) (node (lf 135802102669463) (lf 100064014286900) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 792710508485935116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 1071984264596013076) (lf 3326235) (lf 3326235))) (node (node (lf 51129505521685) (lf 126452897726550) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 8486367065097252634678) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892579) (lf 972859988789870600) (lf 1892579) (lf 1892579)) (node (lf 3408201) (lf 8781623039076013375510) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 113263053914246) (lf 1035930175722487866) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857723052202) (lf 936857579513495560) (lf 130857723052202) (lf 130857723052202)) (node (lf 3473785) (lf 7010510435711887654948) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 9060024331) (lf 936849888569327652) (lf 1597573)) (node (lf 125355399856260) (lf 1116978477548503068) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500821782538) (lf 8412634137495366893632) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 1044943977012838448) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 5436448785) (lf 9150611993433217990732) (lf 5436448785) (lf 5436448785)) (node (lf 14093884496544902529118) (lf 6493974571253223391252) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86871553228934) (lf 105562176667712) (lf 1071984269159415896) (lf 86871553228934)) (node (lf 1531963) (lf 5771952180) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 114361558327376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7969732112650693017622) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413179532) (lf 136347495694347) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545776) (lf 1035927976699150390) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1044961022799544484) (lf 855774093314916360) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490135) (lf 828752502127362080) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 85770967253020) (lf 828755801064947750) (lf 1409392645)) (node (lf 127005875364007) (lf 1026906483659112476) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 7969669056758351577100) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 126450682724363) (lf 936857586492899398) (lf 1187857)) (node (lf 1466419) (lf 119852807929896) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1117019159478976598) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 1261056276323024904) (lf 9060483144) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12953559227) (lf 125351037157428) (lf 12953559227) (lf 12953559227)) (node (lf 14967062734) (lf 855760899175186440) (lf 14967062734) (lf 14967062734)) (node (lf 3522871) (lf 7674638250666331865110) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 837755296490520604) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1035927978309894198) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 909820588183601160) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 936849888300892192) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 9060122664) (lf 7674728331454972461094) (lf 1237127)) (node (lf 12550791339) (lf 6442876968) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 126450683002952) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845490254913676) (lf 981884780365135883) (lf 1044943977952362558) (lf 936845490254913676)) (node (lf 30239992635415) (lf 125352782102568) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1117019159478976608) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 1044939577087213588) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 112159514951756) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 1117019159478976564) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 693636807732150280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 7969876227838769135638) (lf 3506497) (lf 3506497))) (node (node (lf 864779649745649808) (lf 85767678754844) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543813) (lf 9150503897146556252218) (lf 15369543813) (lf 15369543813)) (node (lf 15638249700) (lf 15570763784) (lf 15638249700) (lf 15638249700)) (node (lf 3482023) (lf 1044946174962384928) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400971) (lf 119852807553035) (lf 999900283755282474) (lf 1400971)) (node (lf 4228259887) (lf 864793387331960872) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 126452293746760) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315186392) (lf 1044949472155140108) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1220629) (lf 102260353220619) (lf 1044946177512521798) (lf 1220629)) (node (lf 105015642742935) (lf 981886979388424244) (lf 105015642742935) (lf 105015642742935)) (node (lf 2031833) (lf 936830094205911060) (lf 2031833) (lf 2031833)) (node (lf 3490077) (lf 6051252714582900473878) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875817996) (lf 8456421387) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691421873) (lf 981884780365283382) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 101165404733448) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 1044923084815204378) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 8412553052910864777244) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 9150611983537613340730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941709) (lf 127556905418760) (lf 1941709) (lf 1941709)) (node (lf 3219847) (lf 1044926384021225508) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p38000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d543c35227890a118a386c015244e1c32946c07d03864a12945c1b901794a260fa8220a50f029405485488db312342eb409f8db2027a942c0dd0d9f120c05e46b1802a1ac43675283852a0aea940c0770dc149fe3b586c4a4fb015c03c86b724b549ee3f187630ec20dea93cc6ef0ed949de03085c107f949d61d784208e0b1c1404f51d985064762939c76d0eff1ffc3bf527180fe0a3c05e526f81b20782936c061052202f2935c40f094d498e0d6807524c549a6054926781760ada932c4910a91498e073926185c21b8292fc0a90575496e2358057075e496a92ec05724b710241f846d7813e1b5c364806e8dbb1b7404f46b18fda1ac292cc0a524af02dc15b525587aa1682369c6d3013d494e34e83730a0a30da928c2250461492e925809ea49f19f418b47e7900a1f9c3174a69869629a2926c04d02151c163828234a4971b643a8c7d10ea11ace00a809f0d661ab238fc7af0e3d492607592448243017c0905247817612c2922c05f038e047a91fc1ad00ea48fa920c05f01d649023b3c7ed0ecd490e02f92418372047a3bac7550ee948fe1ab81490ea61ebc37a523d809248ee0fb821a8dab1b5404f47838642027c3c18148a2bb027c253915d0da548e6914837aa46f148425b852f0a1548d62978cdc856702dc1595233a432094c38b87f6a43318fc90c5231854e0dea917c34b06e91d0e40287428e3b1f4438e47978f2e1d5436843f780c612041db83f6a45b0a4415d522b8c8e14c439f52298fe61d6a913c7af0d6948961488240a447199c910c6930fe22014401521f87b2168290ec7330e2f1f7c38b521b80be03ac09044b38966158290cc6470ccd485e40987a5900a1e9290ac5d90b39484e30185cea4230abc1ba47f38fea1fca36dc6db013d483e3cf87bb103146e632182c305ad1d068dc87408d47194429a86a2a41b0b0c16a520b83820dba904c2c7069e0c928f3c0d323cd203e408880f2385481e31f82c3064a1d0440887ef0ccd481624280bca3af029405591d6a3fb190c16191fca40707bc2d48236a4031fb438451ff838a0bc409146c98fda1b22091c05f02451b8602c809f0dc204628fec2d5234e0c928fdc8110e8147e606d81e6a3ef02e41b751f38c860b548e086668d9b1ffc36651eb8d861a8a8f4d1370f7d1c6e3ff871a8e0b47ac38446b980b647ca35bc775013e1ae436e46ab8e0a1c3435586b70d8a1dcc8f451f58dae027a8f4d1e900dd1dbe3f6876ea3e707bc11851f1875e13841fa51ef810247b623f80bc8dc31b848f5c7ed0dad47a600283f0a3cf01ec0c791d6a3cb1f4437951e3842a32c28eed1dd0e0947863fe87048ddf1ffc377476b8ffa1daa3c1c6ef0d671ffc36a46af82961bbc37986af0d661b543c1809f000e106a8efc38906d5059e03e81668e170dbc14983a685670294159411d81d60472371c6e30fa21c2a8eec7fd0d89476e35b870c844b1c3404f86b70db5087610e801d044947660f7822ea3af011c04751d5814a474e053836ea3a3018414e81f504851f7630b86bd8d7a1f7289cd1390cc9473e03183b707f544ee00f803304351b0e40786c310032004349416b80fa05aa1b4c64722750d9e1b480b706cd473605c836a8e7f13dc250918c8d831b0439f51a7a34e1d02100c1ff040218f28cdc3432335472e29481d10ac147260458466a38f192433251c5828a05f28e1c647235547063f8872f900a1cba35dc7f30d761d6c1ba51bf8976133a8d6c1c9235e0daa2b1c6930ac646b440151bd8cba1a941888682a37707ec01a51b98d861d5a8dbc1f70092087a8dac6530d4546ce0eb8376a3631d5c39cc8110e7146be05d8546a35b20143d951ab8d121a8a398c73106ee1aec3ad51a9901e469e408872ca34b0b5c8b7c69322de1cc2376c11705cd1afe35f86eca34701b42798d768f4720443d151a18d761cf4173479990221e628cfc6fb233b1fd4398519b83ba022c0cd51998cb213bc8cbc11709cd465614c8262a32718041ec845ea32317fc214845ea31f1a2434f8615101e20443eb518d8cca462e2af84b38fe61fd43da44a9895202a425951898ca60d34172518783f207dc19d518583ee098a8acc3bf22b1460e085802f0441460605480b903c145fe2038dfca2fb018c1fb517b8ee245e63e886e287f30fe48bbc5b30b7a18f28bac0af016a00d28b9c6410b1645c634987c322df1fd440341fb83f207ec31e516d80c6121c1fb4ee9892202f274bcef51d2e136c774516b837a15028b4c65b0d0907a6298856283c707a405281e2a2cf120c25851658726458e06c82b8a2c303648afc395057545763fe8790a2b70a5430851598102121c218515581020ee48aa454380c60edc1fc453f8a8602e429f5157837a120c2a25155889a11fc218515389020fda8a8c69306ea200c4028758a29f0d0c34d514d8a121a4c3d188111001452e0fe8262a29318fc3338587228f1fc43e0c8050f8145163458523228709bc8a0c6930e4e1f7c404513f8a42142a89ec0f101f6066289dc6670d4244e63f791379022203a334c63f0c9613d4334513581f60592899c63f09ee19aa898c63f0c9a19a2897c4bd097e00d2896c2ab0c3544ae0fe8297049144a6290868b0a5e12dc28444438a4e110a893d12716fa13dc5cd512789da13c45c05125855609ba332c63f0cc9448e24d84a11931) (ReplayFast.packedGroup 6 0x199a9bec5710be54d5603a807726a94dae15f936aa6f70d1c19b53798852145a9bbc7b30abd4dd60ad8518a6e714c4286537180ea01e425a84bb0a1e262a9b7c7f90cc94db63238664a6d70b5c45f5369879616129b3c10909a54d962ba857300694d262949348a6c712ec28b536182b64d7e25d8518a6bb48a41bb535b80e601dc1a1892726b30aac13953578d2618743325355917e4d4e1618328a69701e4039934aa6a3149c2ff8962a69f09d41088888a69b4884332534b893a111a9a4c07500e607540bf5345a46e4d143d35347839a0e829a2c7f30cc9482e14c833124154d0e02d87730ede476c8fa800b04614d0603d80d301794cfe00d821aa67b466c1a180bd00f6066a3f2c5ad0f9a1f9299dc04b01214ce61908358a66f0134110527f87e249fc03746cf837a036c367517b80b21384401917b02314cd62bb85f2a66709fc1b986db0e120d5a998c1bf01e6058a289c51322694cbe14982b6a65b03b40db818302c54b662fe92d882cf058c0b380fb0a2d4cae15b80bb09594ca6362806ea64f06e41c481e6a64b071408f532381ba0ada94bc57f252d4c862418546a63f14042a4531d8976147298dc3c3078218f23c1c077050a1e0a8eed1dd04610e6e02584d487270e6c1c9869aa63312041ff5317a3ba08ba98ac0dd05754c4e23786d2a623017c0e280bca61f1f54986c02f02154c2e1c7869aa6130b7409153078bfe17e2982c5ff229d4c0e2b8859aa5eb0dac1b6834125e94c0629087e8a5ff0a5415b528b80be4a2a97ec0b703bd4bee06e84aca5f30e241499162a5ef0c840d68148a5eb0b2419d52f387064bc614982baa5df0d7c05e52ed852607249424ee983923ba2975c61125d315dc2fc52e787560fba972c11f25c700c48be52e189224ad296fc30305f618f296ec48d07fd3ba61508ee8a5b712341fe52d98ae217e296bc5770ba54b561db92d3891a45f2968c2c306454b3e21f8086a59b0f840198220a5970b54397875906e94b262cb92c78cfa178a962c51d0a914b0e05380a506d54b062d285e0870f0e1c34d52bf876e45f295ec03307c14aee36986dd0d8a1dd40378005800a0fba95cc4e102314ade0b6810aa56b0a8430852b3863e0d92958c69b0c020872957c1fb04454ab6364806ea557123c2a152a987560fc2953c38506254a9622d8092a5471d8434952a18376077a94fc2a106d549f602480d30326023a93ac5ff0d3518be3cf862ea4d7071409152638b2e087292ec0d708b2024a1dec3bd077618f2928c049241311740495207835e1b4a901c2a106d947f640387b90abd47c63c68806a3d703ac08f430d8cfa1782182c3050c6a0c32357c0790d5d46d602d92508e0b016c382517f8d1247aa89fc64d240d0fe603183f8902311cc93e46ab80ba1aaa406c0cb24d5202e03c927490130a24931480580ba480a401c47523e10da634483688fff01348c147fd88da49723fac68d23f91f7e34692088fab013410d47d38d1246d23e8c41322fd01be02b806e8a231a2c288450d8d161432284c68b0a1116263208588829301d40a4422f80b608ba0a5c0750295053e03a814e87e301741f8441d80f210721f7c05d07dd0fd602e83f487e701741f9414d80ea0532119c05b046508de02d82368463016c118423580b608d208cc0590231106e03c841a883f01e420f408780e6021a221c49d08850b6632182d885af190c16b42db8c860b6a16ac64305a9096e03b825a884301e421046678c7e199a34fc6890d3d0c8e34683228a1f1a2c287450b8d16142a3e5c68b227d0ca63468328864f1a3419343258d1a0c92335c63f0cd51a8634486a08b1719042c545858c8216122c3c6410b0d1f0e3fa87ca8f3b1fd43ce473d8fea1cf238ac7f50e291bae3fa86ea8f771fd43e14789900a200a3bec8050f111c8e40287228df3201437c46d38ffa1b4a354c7fd0d511d8e3fe877c8ec31d8c3b0474b8ec61d2a39bc7630e6d1cae3b1872a8e331d8c38c47018ec61c023dcc7bb0f711ea63dd87a88f3f1eec3cf478d8f761e323bdc7bb0ef51bfe3dd86fe8f9b1f7c3e6478b8fbe1e2a3bcc7df0ef11f163ef87c48d6b204435a47c990221f223aac7550fa91da63aa87688f5f1ebc3e947ad8fa21eb2356c7ff0d591d963ff87648d272034349480790161a4a401c8030d251fae40486928fd3201c349462f8fd618ba3f2c7e90c5d1ad63f2862e802b1ad400a46ad8d5a0052354c6a900294a7619081ad050a0d5a8ecc05b23b149de2409276a44b0184912520d8c86483291bc68b246d1a8e34486a2a32b01fc8ca518580fe46128a9c06322a54a6e06d916688630204218409780f6025a049c07b01250906030824084930184124424580c20912121c0610485091e030824684c701fc131514b80fe452a092c05f0249024603d8090811f01ec047409580f6025208fc05f023d44d603e913482cb01f40b2416380fa058a0b4c07d02d10fee03183fa87fb018c1fe516d877e45b2895c06122554a66300869a823b017c08e52978afa00d294ac7330e4f1f7c393529387321a6c948c601043d492e0dc81228de701d437945378a7214dc9258358a51f06f40f043ff80c60ffa379c14f0de6096a3f6c67d09fd1d4e0de85468e3b46042a346f38e3a1bca3a7c0db09591c263d78752874b1c243f6874e873b0e9434b839c8f0f)) (q (ReplayFast.packedGroup 6 0x3d4246dc1451f1922be05780a109612266056802b048120de45788e70d1a01ec03e85211a1220dc1a1819b11b60734297889909de190c726d39f0ac134260a288e70a42140434680af015601f42a088db246e14bc3d48d09100d390689b86a09b3f18442fd49019d423a6c0b88e1e91c30b5c45dc7370ff61992457d3f711c1229e3e28732913b0b0408182d690fb0b0416b48698c7e0d3c1b4485184d20994732484da2de4832421d2eb0bed20ee3f8872f241920ce726826720150b9e1738318905f18fc91142e7a7ea02b4040801900fe00ac12082e706863e041ca8385105e20cc44e8863043620ec10892d9117520ee03f884290670d0c352807b00fa4fdc34d819d01fe0b0432182d70e6e4674419868b10761a4a421ce4110860c847fb8d9f049e402a421d0031e2a0b847f8483b8a4614842ff895e9067190c48289850d1a1fa429385ff12b120be468889911ce190c161882f05ae1cdc34693f71f062382417c07b00fa03fc0ce42e7a7ea0b9c417883302062262419d3f70206227443188b5028a20cc08b88ae906701f46af806d114d20be41b8843105d0b9e014801902164fd403f807d10d220dc41d8833058e0b5c396873910920b1c1734843a7ee213405780ab108621242a0885100da045c2978d7890d321a40148019021602b4015824127ea01ec03e887d10da240408b8e891a8e3a1412783951d1921f643480290032042c056802b048202849fa80ab00f601fc03e8e8b022e078474f8e9d10f93a7e0e8897490d300a400c810b27ea01ec03f807d11a222644348e8b05860b5c39a86bf0dfe3a7c29488e69d3f3a7c75181d111cd3a8e0a0806d11a93a7e274812f237e05f40a288e09d173a2c74283851d210b9e32c81171d160b9a74ece9d1a923a1c170824f1d460e0c74f4e859d0a38440b88e869d173a2c1908e848ddb196437653f7810201f498e4f838a421a4a7c0c07b00fa066a720c07b00fe01f47208f8104ce3e0a9fac0ab005204929f9c5b10c794fc63f593ef8d7a18523eec7dd0fd54fb63f587c50b094fae00c802b04414fa63f586bd0c3146868d08814a7cb4f9417353e78e6e4f629f2c6c10ff54f8e2588462a7c302b405082b6a7bf1af43f553dd8c7e19943f893db8f821e243128586a7b31fec33353d78d6e0fba9eac29703fa090a9e9c04b01254f4632187888407080c102863ca79f1e943d98560a79b01dc13d86daa79707d412144af8a8e029425753c988e60ebc1fa927308411aa602d81ed0d514f1e23b83af0b520fd29e2c5a907e5157614481b523e9154e2a9855d1c054f0e02382bc9f9f3f3c2a8855d1fa13f3e87c85551f9d4f0632786a0a77f03640dd80bca77b0e5415a53bb81b24ee60de80bca76f123c1fe53b5851e0ada9d9c48109594ec61479184901f203c3f751478b16451c33353af855645429d6c61727571af43fb53a99c5604c470853a7a42e142a9d2c5fb0bfe10c29d1c0db01a638a29d0c50508353d7e209840f1ebd4e7e3dc8806a73b01fc14c80bca73717fc2fa5399853a09029b5c05126b7165c110535180a200d29a3c579136f197c31e49b1837e03cc0924949890e25224d4c1c106620a641b2499b866246524c5c34704b20cd215ec0d501250ad615e80a7056925e68ce875a924f0d6c1648334921b0a4c1b748e9868e4d1a45fc56b0b0d22263dc881890af1a9434d432781da058a0bfc8bf064e215c4db807500e62224274899b12f214d40e891cb02fe1be43d948bfa6d60c9e1938888888b18dc2cd4327864e262c22289b1136e01d403c84e9117e249c1a186a51336148429893730f4e1ea43d2879d10321ecc2b081cd12f212dc3519199068e23a418883a0917f266c4db84e900ea01e4290853126e60ca63d287b303ae1582193c44513620ca445f869b13361a944938889064e24340ad867b00ea12ec28c851d0912151c0eb81bd1ef50c9e4db807500ee0d2c193874b10361a8c4bc48bf917e17f44d4534f8976133245fc641136e1a249a7872b0d264d444cd432980ea01dc1a088bf121a0b0c19487470e4e4d6a9cbc4910c214e5606b84ae92930efc1ff4889929203fc0398077111222fc9c987330e4e083c13a5393841e0b6a9c3c62b0b114d3e0398077269d4e1632187ea92c71134254494992c625229aac7eb0d7a186a888c0d701253a06160873705a9258e8df898b136e01e403984d5099e4e1c4bc87a50a721ecc279899b0a7e14842af91111d02126422a89629cff14c42908560888b11143f89384888b11144d487a50efa1f049aa89b70c8e198c03c807313364e1c26984cf079613a422185850cca258c2b487f70bfe1af44a485db0942185430185f308aa113473f5387936e01d403c84b509764e1c4c553918a721442222c44513354e3e25d84d2a71b0d2c193538b80e601dc9ac53898c7e4e0e34487e8888b4e143f887a50efa4d54222537182b60672222c07900e64e0c9b884d307960f644a48963093211129c1c5210a4e262c4b184bb07b2134a9aad35527064dae42b852913354d569c4898b097603fc4db8647117e4d54486834102b6146429689790cd21fc43f7872f226e4dac9bd91aaa71303fc4db807500f222fc9c287f10e5e1e9416b862d270f144429c8978a70b19a44bc5355a6aa1d148ce91b8a70726dc9c0c6470c7e1a24911537f8fe6) (q (ReplayFast.packedGroup 6 0x20fca194f2d816237a405a85471e59266602f8d7a927b0d04a1a4933881e3d6a432c05f28a920fe02f947910ca19f43388061107e0c2c15f863b060a0d6c1a38de9016a02c42a38933127e24e445188f3129e190c32886a310261d0c19281430a3224f44a1c52122fd24cea2184091bb920fea3c88650cfa37a4a0f883f0812103c031805f1e9242c409484cb1da520fea3c88650cfa1a946f4893f11a624e408b942b1332250c41f83430d364a4424e8932a523228c02f929104323c6241fc93f0162028c02f81e1107e0744782542b80c2017c792541f90ca507c469942b1271507ea3c88650cfa37a4250941ea857045ca3c867d00be35aaa0fc8e312e2017c08b8d6a821f044c08786b2a83b102420790b09333507ca39888090cb21944a3c65d062221b2432d4791bd2017c4a3942b285a10246bd886500be50b42048d7b080237d40308dbb0cea005c0128999283a08846d584cb049635746e78127072a364a4ccd42d00c210244cc8dbaa85b018c6fe806300be01b4a168f689e5b018c796910aa85737a4a2d94431e5b1024706494791a6017ca1580611e5a228c02f8017004a21cc11589470cb650744a18221042a3c82a3cc05f28ba51e4a3d91bd11a6516c49c81171ee551ee05880a303ce51e4a2e943328b63f9aa3cd45d1bd2516c0318e070812441aa3bc06300be10247b29475825a3f5aa39c4a110e54b2e16092caa83f1764a0f899989422662821c4db1e253fe67fc8251208551c60318061080e104c6d9546f89761502a0fc5d9283d51b6125824d1b9951ae45f9469914e0b52a33c3ab079d51961a3830ea8c73c7c6d3812d1f41518612781371d613ea66b4812b1aa13ca6794812d1f515176a09897109f224e2a09c4ef09e624fa4ccc8e3045626626f4d45b282637a4a2f8d7980c6017c7038d7909b637ea6f4d41328ba25c4a3094631c0e37a448f80b10146075c0f38d909bd3017c6bc831111b204bc6f483851b21518e43c806d1271518602f806120da36e40988f2aa8bb504ca2d945ca8bf017c03180b5014612c488a8f6f2206102c26d8938a8bb017c031806121a243348618f5120aa136ca2e865b0cba25dc46c822b10f1517686880632186017c7a884db01661a0c352891f262a21e4157908aa8b702d40588546a8b3376c0978d6aa82702d4058854728255156a2994551aa6017ca2bc1271ad5515602f8d8928a7514c09681331d1d514e75081291e09514611b86e30231511e6ba81271ab150960948f4ca82702c4051805f282619f433a944703ce0c44a088f6f284a2192a23d4130cfa511ca088e02a88f5124a23544f825a3f0aa26c0b10146512e0f3834303c151260968feca88f017c7bc4de980be35e41708de8a88b37747a881291db1510e03190c2a883181434f543fa5221a6aa1ec34d0fa650ee1ba94398ec2206aa1bc24b1b9d4a4600b8025252150d60ad8198a82b50548cc5433927e075c48c5431825a04cc749542fa33a1ed2a16c31110c950ae08b8938a84b005c012942504425074702806100da234c4a3822b20d550a605980a30575509e19f83a2a84b0184702906b049a40daa11c06300be3d246ea812d1f79219643c811710c95086127824d2011507e469822b128d50760318061283715bc2e95419849e4212a0bc017004a0882a0ac7990f61504e8669411816a028c258540f8bde17c42e6540d84fa46d2355c6ab0461502e0df811ea55b0a2c1184795894e4ab43ca5409803e009c0168033225e1342a03c48f07fd50162e093caa807093c7d65401817202a40f353ff8c1a15dc2e653fd877210c29fdc20104814fe61a0869aa7eb14140a752e98356039c08c522380b206cc36d51f1870a0e4419a51dd81a6061404743c7878e18f2805c0a301420ee402780349fef0a0c11b4ff181ee04927c1c1b102313ce61ef804d0b413a8e08f830e924f0cfc4934e9f80c2090c01580bc9d3b1fc43e085849d3719742ef867e9d1b18ac16c4e8b879a1612742c6230ccd39963ec861a9a37066c0cc804701253426214846488971fac3c5844a9a0f1a5421184629a07041c0cf496f8a4e47c42214913869a0dda487c04b012d2416040807f25d12136321884c91ef36bc8258405209923463dd87da9133196c436c6a50d0120de3f4919d05a91bce41b889912260b9c468864d27ea21b41a3866711ee193431f807f00fa1fc43f787390f121a2c3138d1b1a06341c172828303de06ac07386f290db20dc17388d127ea02b4050802b120a21b247bc8f7120d24268ee806e920b0aa412082b71e764104170908091ef14849fb8904913320dc46882e70d4a22644b7868111ee243c040807f25b2242405680a1003200ac43682b7043e0aa4108822b1fe523de48380af015a028400c802b0bb221b447b82b70962242410f82a90422128480949758f32139a4b7c0af015a020403f86310cb6367a46dc26b1cb12126108858a906f0b9c4ba8837068602bc055807b00fe01f49fb819b0a8239c47c6907f0642099c8558389211520de4ba883705ce4fdc42480af015601f44b7854111b525d69fb883712e9260624d861492eb25bc4ba8531130120de41b89958a5a26544d3c08100fa146a41bc83705ce4fd405780ad01560dbc2a3807f00fa3e348558321022e3ce24cac9a7130a14d44ca49a78a5e14e44d348e7822e) (ReplayFast.packedGroup 6 0x40a4a2f81e7073250fa413c0632865154ea088ee2821f00442028409016a028c02f810f095a3d72087c06d29360b7a008c3b3016a028c816810f099600442a9840909563bca2a9c4cb1ab900461d985530cfa043c26582df205a11e427480b50146018402f805512a610242568e931d86340467f81b309c2209c4bd866b00d61fdc00893ee92a70ecc08784cb205a0b7c02f8d4709c2254c05a80a3095a126c6ac410f8766132c087422d825a3852087d40d205a0b7c02f810f09c25044749410fa81a0b7c81684790aa6018402f8fb9286a50447498ec303663adc714845508ba3bb41d7930b1d9e01e413e824f019201548fa80670ede043c1fa800f045a1b8275bd4111d6e516c767530ba8520e5e1cb930a9d6f005c012826b26b63adaa1ac0b5014650d27dcc0b501463ee2a06c3d9205a10242a98d5d258e0eca816c553076640b403187ed1dd540be0f6822ea05b132c1d94f2d8c0a16aa6abc605069a4f023bdc34102c910563bd841492e31cdc16d4553a8220ecc03184cb1aa63b4c2048ed48aa315446ea84112161154620584031ba50f9e325866487670b7c030805f004a154ca08902f1aae0ecc1f38479292e51746e68e011aee36dc068827d080213846f8882728e6488c6d391db03da092c11782e11bce02c40518f2d12e10f9e031805f1bee37e46b8855129290ece031805f07ce40b41d984131ec6426426c94828767018c1d8805f004a440484d8f65081e43aca3983b3290e51d21f3c06100be009423c9455080a102c20490f320d23db4850947303661384064824f2066209c03381ed281a0f9c087549f8cce470416b5483849e21e26abc0631aae520c77384131dc9520e20584091ddd355e03194831aad0e3e1c79428a937138443c4553816a028c2a984b1205f018c817949b0816527620490caa9374304a4cc413217d525ea2a8e09080e38122a9c55305bd524e8778411221151de202840b21f5154e8af8552a8ab102ca494553a822154ca2a945d12e3017c6c78e011aee15542708970a8ab017c204840b28a9154ea0880630aa65174a3b91008aa714b4031805f1b1637e42a98d71292b13644b854938812445a8afc0b30146457aa48c1ef23693dd60968f74a91f086416d948d914e162aa45c5ff09591ae614186b8a913018c02f812d1eb55156a2a8fe0a8df203c90c545f8046005c0c8810aa05f018c6ea8ddb080e37624cecdfd080637d245dc24b281921d633e85fd0bc515960ad82c9066d0b8e45d91b885bf21d416f80b501620b8c204854728bd0b8e05a80b1133a151c70342df90ea0b7c05a80b100c62674883946f09990b7e2b282df00c600941718493099640b44ce902ea90f02c4051806303c2063c1358e7885c7159416f80b5014612c417154718c460b5a4cec5650d6e51c44ce54858e5e21f2171c06300c200948318df709960b8aa38c4f112e140be6fc82e3876251cc17183b2a05b018c030906528e2418a1d9d02f082640b21d8d1050826442216fc2df00c6355c2b283b285bf02d405182df081250d416f85652822101420483b11dc50ece036888087630ec4a018eb68763018476182e3849a220216fc6b728ba13fc6ad41f183e607c435a40118b520a2c8fa876f07ea00441d983b10dc20b8c16f86650d6a1fbaa41cd5b080e35627dcc4b11ab1159635b8fb90ac95206399871704a9159635b84a10aca02d405184b109fe3802a3fc56f0b3950dea1b8dba8ef71dec3fc54798bc617842b785a0a8b702cc05182b6821f09f402a86db23b6043c1174e778162028c7e6918b03c20e540c7909504d639da2b2c56510eb1adc27f45658942516c20588750cd61fe43dc94790ac951f63bf8706a8f715ac2c25479816a028c02f84b128ab04b47b64875a8b6102c202945510ea128435b80b50146018401284b120d243cca399033049a222aa39c597266d516e35b8fb9094202d4051806328e55156a2a945aa8e712c4880545b8d6e3ee403186b709fe4422a2ac6b7080a102ca2a84ff21f551562058875094202d405184cb0962445a43ac4a1016a028c43a943589623bca2eac72f05b517462ea86310ba121d625080b50146018c43a84b11dc921d625084050816504477188750d6e178a8c5c0b10146079a43ac0611d861adc1ec85971d6e093444588750cd6149c8c55433a82250aa7a3cf47025a3eeaa15d0bf2847101485a54038b2e505a783c5930d353a96031805f1e0e04a475253c5865e0b4a948c6470d3d3f1e21485f29f7313dc275897a9e5b0e140f34de98696470a48cc7f111e71cbc16a48e3842a4832439c2190b1520fe05880a303ce2192412c07300f2209469e84551bad1ade05880a31bd251e441f88730cfa1adc0f388e3081210046e984cb10c9238e33e942291a750746ea48a38942238a35bd47910e619c433e883f0162028c030805f03ce219407f86b7060a0c2c1a382c911e62464a1988a310471cc48dc46b7816220fc05181e728f221cc33e8de900c6018402f8055104650cc4698fbd1f4e3624782846d05c2032c08981171f72480c7e3828b0d6e4f12439c0b1107e028c0f380611e5a4a44a15812d025224644518873041e0b6c397875928060deaa15cf2d016220fc05181e7286602d4058805f0a8e3c32a0fc013000649fa948c0b1107e028c0f380b52522151c6c852919e5a)))) (q (q (ReplayFast.packedGroup 6 0x21842fe85ff1eba22e4454872504221eec2c583cd11493d7603980770bfa22e410882709eaf084445f4f3f8522091a799c21104aa22fc3e08712844300bc00d82209e3b0bac12241e5872a079278dc1f504893bf631c85d29ddb15c42fe859c9dc34e942fa4eb78c364eac3354e9d81921aaa73bc0d701291aaea0f86aa9ceb07bc7fb4e3d8caa192c3288cea8fa3197c2b785cc87630ec470287d11c110ec6a2a83b09c77234430b4dd183da0a241174d738b2e35be0fb821e864f070c1934d5f8a4a47126a2c63d077a350e2bd80349a6f191c69b441b875a10d420d4d4186de0db419f833a9a7f16e4a034d3380a2087a680cff9049e3402698c489135314542a249998bfe15f421385f292b7256c107821113c9256e4e68219137522060e2836c904f181435088150e7a1f0c172862b0b59209631886370402125e148824285bf012c04740b38c9215ac74e866680d702c4051818303c101162d492ac804f04d46b0401180be2094022806b004e005c059801105be3584a088eb72316209c1ca89991ad2500c6b1869b04d6164c7708d3085bf017c05a80a3004e005c20482df0956209c7848f7107c23adc78342df816a028c258840905be017c4138f0908ba3adc34d42df816a028c258840900be209c7b88e3d2806516c78e826b1e7d00460088133104a017ca088d7528b635a425082a9110102ce412806b016a028c05983cb080a12c416f40b3a89a017c412806b002202d4051895b1ac235bc0598d750956125c219844d1a6235cc01f8473075e030c1c7c6cb0ec61072059c82500be01846b2804500d600442368999019e500c6b1804303da0e3c6b4827d04d602cc698495ba89a017c07f84092822256a059c0b30146017c02a80171cea024c0478d5f08aa064c0728d731ac20ebc0d186b2816702cc02f802500ee01d46b389a91abd256ea188f08904f017c16f840508123d72412c0110252256c412804500d613fc33e9411104d256e00881270022256c69980110252011469f895b2822500c6d28027002e3adca26869b28b6164c6e5826b07c211746a14d33816a028c0948d8d092e516c6998d8709560f646e84d3f92b6004409494111c0934de89c869e92b70044093895a917707b445d495b80d611b42048825008a256c69b87ed1b2534de0518027002e462ca268eb71a6e0f8434d85930126351269bc385072a018400b80250d36117422986011a6e351469d8d3f1a824a4c33e85db01a209f40d882e100f234d42d2824b0e09256e0358825008a256c0138017004a38ec8c5944d1d6e0e5434d8eed07c24a4c96384091ced3bb620485930b3239de6e7826b1b5538ee2048d930cfa38ec24991931dd9256e412806b008a102473b895b07b23bf4a268d930cfa3bb277ec69b0cf63adc776c4090bc6364a75bc399231538ee00b802707c2364c2cb945b1c76360a73bc027002e114c2fe83e09c7709ac6c34dd1a82e09ac6c14d3da73e159a4adc49b0942256a4d4c32b04c5228e16e89a89117093c4454825802204a4008812b104921963dc875e907f03fc26a48258022049c6c780611b6e011407f80b10146504470081e7070a379c170806100be133c45186b18c6618ec1874045802201ac02f80451ad61024a089424808b0044094804500d6374c20094111bb1011600880ff107e018400881291b5e50446ec8e3b1b3a07b46ef8045004e005c35883e10b263742358c011025210cc41280e301fe219403580b1014601540f0816d1ba211742298d3d1bae031404383af0d6138ee00881292806377a6e8c061002204a46d780ff10ca017ca268dd10d3501160308011025236bc07f88650162028c02f803f008a010c69e8dd31b3a49f424b92510d3637640f38dd1871a0c146e882e1114533fe22684ac821f48a4335406b821e004402f806300d624ce0948f48892f005c92e406b926600440878e7722be018c02f8eb7280604a40358f3d1e363bb47ab826b1c7633fc24b818501ca3bf224bc05f00c60184793827d28223d8c02a8cff030a3ccc77e91e500ea06b424b809e9e67017c03180b3004a05b40c28efd035a4bdc0a48f331eb70c7c1314eed870a462a770c45d07c13ade094806300be3da2499c10f0022504409489329d4b0aac1bd493380c6017c4998f629d27064c34d4e778022043c73b80ff1d4939de0088133021d1e7e32584e50f3e4dba73ac0a3002e06340474d01849a403a061c175018533fe0518017011d030e061808692a718cc26748758b360ece31b84d2821f018c0088dd500c6017c6b880b1014651746fc84ff0cfa049c6c5942d03cd004605a80a30962043c0088063076637546e984011bb10ece008810f0766018c6fe88279bea100470243b38fda0eca16fc05f1ade10046ba410fa822209c16f840f021e00441d98063217e3b9488288750cfa51e243ac0250fa9209e41382df081e004405a80a300c6522ca15482785be103c0878063104e5044882482790ea0eca16fc10f00220ecc16f806300be42c47708f5b0366504487480cb08de43bc33e94891f96254c031806120ba516c849824f04fa209c960823092a7018c030905d004a07b43ea9026904f018c030905d04fa015490091f500e6479c73a45538ade166a087c10f0812101400883b300be209c2a98953025a1fb47b049538162028ca088e771f9a) (q (ReplayFast.packedGroup 6 0x56764ab8720a34b190c8d2559b894244b2accc199033a034c0f353578ff64d5aacbc5270a422e32acac4652b27035c2585591893a149c8fe558f8c8e2382ac6c52f26ee44a2ac5c2a9159d1a162ec8684ab1307741d155878c0a463aac2c5351845560e15f82d4ab0318cc262867eaaff50ec350557d841e0b527b1c5391ec53af675e82d4aaf714e49485579a75a4862abbc6050c2955d611e95738ba6173cab8c48f22f955be30093f8aadb14d42768d36aad72e942918b8eaad307ec10d54b3896e52caab3c4f72721559610794d8aac71e243ac837a888f12740428446aac300d41678d44aabf040c16d555d8a6a472aaa8c2190c8e5542aadc1d11c9955663d3879d2331555e3ce87a6aaab050ca6a5553855608649655403a806187431388e0aaa34864aa7d1490fe218ac47954698c4651a2aa6c047011d552e07f84e9287f50fc335417d83a205f2aa4c6430df61c048ce86930c4e0b5aaa3c4b70a11529e29894a6991f149c2908c8ea8e7040c0e79472aa8b5514291852119315516664852719253a368ce8e8caa87197c2bd863caa83333c2908cdaaa7f011c06a808eaa7b12dc65f553b8a7214c465a4a43aa7633242928a42aa7714842948a3aaa732cc42918b46828301b40a055298c6e18cca945537811a54d61ed8466aa6754cc4f18525168d54ce290852913c1500e31f9402983b54cc60e8523185d54ce2908527183554c664a8523198954be29089c8aa5b19243258cc0aa5703fca5b4a09940e14845045529847a175aa93c63f269912ce2598664aa4b12ec26691bf2a470ee4a90c04f07c1547e1078ad8a80753343f48623280554768b685d0aa37083c56955198422297aa8bcb550a5227a2a8ac2c906c20cd2a89d5131456149c52155138a5614a464c5511819a22eaa86d50d0a4e14a4513550f8a56272aa86cc950a5628faa85d50b166214ac4f1550b8a4e14a44ee5509966614ac4f25507897654160289503809a134a9bdd1c302864dea740c6431d0154061a69150a9ff0a9c8a854fd8592197431e54fba33a536235dc6bb0ccd53e6164833ca9ef0d3496554f18e6e53c2a7ac7bb0eb553ce29c8cb0a9e3188c16a4ebd857e0cd275acead1d7a16a475a54ef81a6023a41bc643106d53b629a869ea9d719741888306a9d30fac27894e90cc91f263e487eea9d31fdc3e685aaa9cf15ac3249148a9cb09dc0bc837aa9c7229c16d54e18592537e32f830aa9bb020c13b51318432246648c9130a9b70864a6cc2c105a90f1e1e283c692e325c434954d7867e215a224c08508913a067408692a9ab0cfc164835b066d534e8a08274a9a30b04a685473869a51caa68c20905a9533e26181610a315336321934ca9970b249a354c98a6a3932a63c0bb06d953160db81bb0671530e164836306695306323864f19c952fe19a81c102c945c68b8858692330b0448c54bd88fe12c2a5dc65b0bad52e60a28a1aa96f50fc33254b5810244bc26684cf0772041c01a51c1a38219aaa59c5390a1152c6328853922fd52be444855ea95b074450554ab89f613f463754a981720db2a53c53519514d9e1ed9366a94b03b408554a38c7e19045ad54a18022253a4a5c0111295526ea3c85a2a27f192c89f486590ca0dea9bbc7a526ed525e017816aa47348e433254958c5a0b52a49c653069a1a82a45c153033552268dc91c12431521ea20940ba8162052a41d1a90d4151de0df80f302c951d606d84b0a8e71cc443e53b38d124ecaa38c7890fd21fc48ce94710ccd517e2ec856f2899154e2ec8552a8b719f46c4545589421852a20c64f2881513632d85cca347045c8d1410f821e0deaa1fc5d50fe150d629c8cb2a8671e8c3d8542d836e0e8aa15c0b703cd469e9a991a72419203e4078664a84b1994a0fc64b1689505e8be85d6a8230fac773540d80a2119aa05c7f32431500e8ce82d6a78318149e053f5836e02f29dfc3dd08cd4ece3c487f124314e961a587f4a73f0abc9aa53918d12191c9a65221a44219aa9bec6470c9a2bda89fc4ed26991e5606587948f0706b43c14f2d8d1a44fa428c64f1e5920ce42888328abb016c2ae44af890612ba8bdc1b322f54ce614293389023032c40841e581b20792993c0d9264d4dcea3b9492a6df06bc9fa52cf818a4b3a9adc0dd27654c2e14993bea58f12dc9c84f1d8a424dca405c4731015201614388049007017440143698c7e0da20f4c52103d107fe0ff8f1c9ae701446b9441b88d6106a698c1c31a61030e01f80c2a5830a548b052ad81e6502a952c34d0fa5480e0e49202a527035c952527d8bfa4df2412c5b51049144e0e18512a2970a5c8a549578a42149c4ab52518a562572914c5a90d5547160ad851aa2bf01d403b9352a273124414d80bca05b12742af4ff98d261cac9c549af8d121faa390c72111511e3e344868b13251c863908ff926961e2c3c7872b0c861fac34485fd00e601dc4d78729843209d2390cff900f201cc03b85fd132e086413a87250e421ca48ce87a30f1a11241e5902d09a603fc16d502d80ea01e425a84bb0a1e260a814c1f504813fe62fe8ff8a04f45041394ff99ff217fc4b04ff980ee01cc10c82750e4a4674395864305aa189c3494ff785920c1a7e6c2150b0d3f2e0e682a3074d3ee626686330d0522a645482a910c13d8e328869e9ebb1334319867e9153) (ReplayFast.packedGroup 6 0x44fab67c4bb097e05aa9f2d3e500695b36053942aad9706dc0b556c9859a05aab5bd6b71891520e01a81572b4d515e29a91fca8a70d2ca41920c9aa7514c6c494571aa55b0616196c0ad8f0fac66156c587b2119a84cc20f21315636290958cad871a2c3468bf2a92f06ec96181e6a0eb01f403f833aa0e70d1c90850038d2e067a46dd07311b6400272dd49704c520ce41990751cb609ac801507782d6066a754c0811d5134c62a28d31200b072419b4e67a00a41dc733826920294016802826504d6397a802ce5104ce4012b60c34b064959c60ac9670ad7f0a3c14a85f4ac070294b01569b8ae21674b4d96bd80a2166a967c041259d582631c81f92c114cfe017933e9d530ee401a4d5bad7a3aa46ad812d1d295af6b5d8d7702663c2ab5dc1270252363a1e2c3c508614c961859325060d32b6a9d8cad0a6a3322398c73105a90f2631d8639079159866ed9089049e414a71ece3d2cc15ae614e824282a305440cc81b901f95ade603834917815ad61a58376a13348444bc920ca12b372c84a840521315ace0aa8518a7cb041c0ab95ac9eb3191c9f2936c9dbb3d6476e56b18c6655cab57c65f2d3b5a2431e4b6d96da5a72b56c34b16c95aae5fc853517cd5a8653e8a8f06922a82a10c20f234d29a6b508a6914d5447e88f8d9d28423fd2ad1c4fb2b455aa61078252ad4f083c90656a586165a8e07b863cad3715c42fc923b0b395a2616596a2a4bb012c92e511fad365a22871d11f21c61a7488e56a3859a00d2a24c48309553de670694491ef15a861a6834f14fd5a7e14f8242acfb59f4acc544f9bba513c7a8569d97960d3c5bc569b84a2092c6d749a393462644297897cad33377c8469697849e415ab4acfc51bbe04b47a95693a25e00d408384cead2314b4948568d8c760c1a7acd68d1eb15a3e1a58322ad1b04a46f3568b8a6a14c455f5689a08250846e24b6d869a0d2c5b656878e7a2052b42c65d2cfd5a0e07780f10c795a0607a863caca7191cb29567f859a0c1ab3ec1bd033159ee16182c116d159e60f38196907720ec90c51a9a352524ab3bc2af287959d61a593c0ace7126c9aa567189861462a0fc6672432507a2eac5d50fb159be18e95c0aa5b199c90c952ca5970d24965540b894212746265291a8164a42977c35d25dd59b6227869aacd7523416a561f8c764d9c0ad961eacd3178c869566782b61472b32d0892196184c86a5663897a0f4c26656618c9e32fab2fc0a7014a0db2b2ec21916bd587e31d93f72c3e14721e4c3c92b4151963289464a32f14e48cb565b8cbe173ab2cc34d06e9465e25b9196acaf0844892565580da369aa4ac737292957d6afa8800aca719443298ba0aca31dfc3c9564f84322caa9d3c6510a7212dc9d3869e8d870d3436193c0ac9b0f34424513f8c7e44faa34d4690b0d350e2bc8d42a8cb1e6489b84b70a72139c8d5810d28c9592e0ad8336a6f714e49bd564987a6134ab23c651022e4a94907d20f09cd4dee3f887ef0f4a44dc9bd850a8f971f2c91b480f8c8e203a4bac9750fdd5916155912d0ab60deab13c7bb233a0b6c16a80ff0c56589c269534589da4d12b21c051255d59063918758ac7f0aa412b47978f2e129ab1ec7630d9558ee12c826eac730f8c2e64e419c821f5ab1bc06d04ad546610c9518ac6b321429c8c9a99972e941a68ccaac672ad42918acaac6302340cf54fb843253eab07c2192c1d1f2e0a181988c4318843e5562f893a34f2b16c2af0c2d58ae3c496298eb23a92b13c3cb0b1158963b08ea4865313bc29092370a5e0ca2b11d2a5235346a4a6c55858a625612b0bc2c12c2d588610c887304ea1cac3e3561f884a5682813c2ab204d49ee93d861aac3b0aac896961bac0a0dd2b0cc8d10c35585e8d9961592f20b5a374c72f0dd1584e11585aca63b056c98e5611a9b2083c555560f858251aaaacc4b70a5e556491b560da6360ffab05c29f27f558262cd80510435581e2508eb6ac0b1af43ae53458c964d12b01c0b90955580607b8120abe357c42af5415a82a157aaabd557225157fe30295ccabfb18fc9c855fb85560aa454b53778a424ddc28455f98552185aafbc2a91d6d1f7615587dca7d30aac9f455f58f46142aaf9c535288157c63dc87e0abdf4d5caf6c04b033957ae25b852f233157a61778334abcf56dc28e55e58c9e317aaf1c2ab0c2d547e160951f05a9577e15595deabc314e4642551183525442aefc2a9153157763c488130d3d471eabb93ab238d576e249852d0abd576614f8240abaf0b048d255d58ade167aae9c1d706f54d5e0cc819d01a6024a4dbc56f136d4d369ab873705aa189c311934caba30aac35d55cf841e2ab29dfc601011a4efaae6c2a92af1572e154826e874b0e941ab48278ca6209aae4c2c10c9a0b929f1c07b0102028405793e2804301f401095a6ab8f568419a45d1a2fa1742ae2c6a72add570e06d91c8ab7b1484ade55c1823e0c12adfc49d09422c72aded2370a5e4ddaaddc10709a55376a6e8466ab7313fc26655b78912151aadac4f909de2c7aad9d5b1169e14bc5a255b18a6a14c459d55af89f613d459e55ad8682566419b95ab83760662910c63f244156a62938521165d569e19b833900fe5682ad2c07d00fe0ce27c0c0a10156079c7c055a389ea13f462d55a1859e0b4401a502d8a4e40b2acfd2690745))) (q (ReplayFast.packedGroup 6 0x10c205ac5710be902c60968f1e80d70324037405581fe4e3a008c01109fe24fc49c86b6802f19448d086a28023015400880b50162151c00b805f1ee6381c0948ef480ab3b1449f806b09de004402a406ba942004405a80b10a8e01ac02ac05512f501ae49f806300be14d46bc8f7302523a5a02ac6b7002f46fc4b54011a94202d40588547002224fc02a896b0d6e005c455897b00d6236416280ff2386521440942c580d6236427d890a80d7191c07f806100be01ac1a3830f059223f427d82e280d713ec407401780aa25ac05a80b10a8e005c05a80b10a8e35e435b893f0146018402f806b09de41b47b9812d1fce079c1ca888b214501ae031805f1ea2434426d90c2802f008c00b92b700d6008c00b810b127e13b402f8f731af204b4328893f09da0184836805f1ee6018c88384df07ce03fc05880a31fce079c0c183711f2a06ac07382c502961bd4407870905c60a241ab42c589da194429084b280d735e432886b7127e017c46088b109da14847b9812d0965015605a80b10a8e217c02a8d790d6e12ec28c893f00be0d6403588592826060c1628f7286b335e427684bb0a32017c7b98023002e042c0c182c5825a3f9a02ac6b7097603fc455897b00d6015476282c32b1d01ae0118017256d004649f806b002213a41ac86630d6e1974162896b2dee46fc07f84ef12fa22ac354961686b30044762894a862f50e4b5a401180d6004442f80b50162151c35b82c5127e028c0f381d7063a3f0a162c93f12520b1435b401180d6004418b893f058b247c29a892e80230c5c4b5831711ce18cc29685190286004449f81d5127e14b432286650fe21d0c39783590a6a0b1442e43598c660d6444a8054802318cc18b852d127e239c32286650fe21be43a1881d00d6004447643598c6625f41a58054858b20a44484055908a4dd447e4011927e191433287fb0ec20dec15780110a6621e2008c93f0cca1fec3b0837b05620abc2a6837704fe06d43f8872f0022018c030805f00aa027c36e86db22f21d443ba91db122a46e447094b705820b141ac8dd10a6a471c7c183f31e4d245602a81b50da61b1404f9179020a06d4031806100be01bc8c58d611b16361417080e3257123b6322893f0cca1fec3b0837706f609fc0da86330a5a1fc437c8743103a1fe43dc80110c7e01542b3846f01a21b4c36282af269a5334a01804300de462c676481da6922072473c317127e268c45548c78a4e1e22414c63326ea5a9c48a46a9923e0d3446c431780d6028c05881e70cc602d402f85470d520c5ca2746a98d5202c4035866300c2008c40783472cdd1aa64be806b014602c40f3893f0c8a02d4031806100be239c32f89b5125e151c463882903ae00447868fab1fb2364491c811107da04a412780c90d5250fa473c06b014602c40f38663127e02d418b892f0a8e075c7e148dda15e16a485348cd82b6139e1a0833680d7191449f894f00d6217c466945d11ba25f44c88521096e19a49a287f10fde1fe40a1872f0f321ee48cc84e70ac223b409394d52372245246ed45d119a02d4058854710be01ac49f894f0cc6237427f897491bb198c1b886450cd2203c69b87ef051a1e644c4865f11ba465c4bb48dd80be239c46e4989901e34dc146866306e2191433082dd12ee18144c449778cd21fe43dc91cb0fde1e643f8872f0a4212dc9a2856109ce044409391b9247d25d6031806120da441c4ba89770cbe2364485880e9d8b13ec49f48cd927e253c27d88cd2941242e030805f20da0b847b948cd929e242c42f86450cca203c3f8872f1e56253c33180b50162151c42f805f119a0d3c47e88e78632239a466cec511993cae05a80b10a8e18cc4a786630046005c795490b816a02c42a38633129e198c3228023002e197c33287f10fde1cbc89b890b1e574dd408588bc9217217c762944112153b16035894f0cc618cc8dc8db981fe22f627f84ce9043051491b481d903a457c9ba8820912b0b0c192485f927224fa035c93f115602d4058806300c2017c2a388c70a6a01ac7b38dfb20ce510c0968fd910be0e54127909c80d724fc45588c70a6a02d40588547129e13b4319889526da1fe43dc893f1156231c29a806100be02d405885471e5636e4094812d1d8a3eac2b0806b0a421464458489592ea22f432f88950cc6203c18c96f892eb16a469b43e7901e0b844ba83e6adf3017c1708f50934714d4463496b927e268c29a853112d524e60088938929f24fc008894b0d6e24e649c8535129d5bde46c853511d95bd69d58666ade704a40938d92ade318e4318830a8d6b1a3416186b4a65336bc2d48dd48d5300ec3549328addf197cb698639061d5bb61d985a0927f004449f470d83da1c346e85339835a4ce290fc601243d34262ff8d08a697149c9a556c38d125b0aa51c64329454cce0d39332a8c30934a3056eb8c821e22b74c55f111246aa9edc64127b55b9e29187e8a33f467c8dc535da6ba199ab72c29527755856b0a96b4adc707542948560adc314c43e956df8096013c0cb56dd8bea452c2eb56db80f6020423256d9a6e63822b6bc9492632117ab3cc07d00f602840559678a5eb18cc31a80fc80430d0403e807f015602b497a8020ab5356a4a9c56d58ae60f5c2cd4e3d8c8e38f22e3c5c70c795b4e32f85d2a7cb56849f2569d8cbe44bcb4e56d18a4e) (q (ReplayFast.packedGroup 6 0xa4470e829f1c62016413c93cd0f5e5144305571bae3612b2a28c0bb016e1a742a38e2c801f06c402c82e1001247d43709201001e08da004c00900165142974c2370dc64ba2baece1105fe3882b51c0f52d455d6e06c97599c2a5d5e0968d2eaeab4b8471857539c4e25247125751825a5cbaba7c4e12e5d5d36b91912b2e9716ec7175749839217bc9625747a2a638a2ba2c5a50c215d0e03b828523e95d06236846b08e238947138e3127e62522b9fd31b22a54d461de9350ae7b06c470f82f31c215cee7089739a55a384ab9bc0a701521842b9ac6131c395cce9d18d2f2e4e094401d9728ae630e0c70f572f824a3842b96c6131c615cae3098e28ae53032c0375727881234bab92c2f31c3d5c8e1778e1ea92301dca485721834206a49908e2cae3f093c697571d81a20a2c127840923855c6e2268e22ad6f45b471249098002002c48453f38b7238ba879c341033d3f060d081229f5f16a41d5847b07e93a1e2db93f29be3149c2254c05a42225e4abe4bbf977e37c420490f2977f10042028e00920315547d7416f82de24025bbcb77180a0d245df4b6b96ee0d341a58b6a9c6f3f046c481311e092db65b696b696eb2dd41a78bc69acf04c409b81391d0d353e6a7812b1acd38ce719826904ca38da719ce3304ce3c5ab8ccf471ba55c5e8129057049a377ab04d60904395c561a5834d16d15c4e1a796e8ae235c440eb81d113815c4654c81cf139515162a293f701795c3e121830ead5b0d34b56570d94aa086454d570b896e1392b84c6890d1a2f5aaf2c6512bc921960eb88650ac15c1e2f78462a8bb0d2ca2e4d5f83aa357ab17c5272c5d5b6e040807f00fa0cf431d851c92bf18044af498580f601f474b495f87b25b6a4acc98512be14844ac49858a46149c4c257058a5e47f2b81c6971f015c0613482671d615bfe19f9074ac2b18d431c85cc8de70cfc3794dbd8586585269dc2c920e934d66de96ff1a6a099469d56ff84ce09a46cd4efd8c6a3bf2b7ec34f22fd367e05780ad010201fc6cf56fb815e02ac2a3527980fe01f419f83389007200c93c936e9b7b34e46cc826b1b795be6019803105a50ece1ec83b3243d268e28e89a30a2d531e35385470cba531a504ca090a52149461756f7806a0584ad356f580fe020496c56e58a521e22b46c42308bd59be15085f4a70f14b49bc48f3a70e23cab0cc51522d508ce0f6824d0465585e32693e729b1584e52f821116a1546e10c951aa3c7478c56055998c560b52ac7c15b29a94cee22c933aaa9f07dc42e535d8c9a4d721d2c28905c20e9411a54cd8cbe0c3aa50c5770be9087e130821ea91b085441d54858cae584aa34d21d2d5151763469150a38303fc8e05459860e0c2c0e296a5023d47068dc84e92381510e28e83270a2d50ee10c88e0a86f18f42eb94038402500aa09c60327e14af600e92bca8070a7417c8240a7bb011c01a8107012d4ece10a88e0a72b15bc9a4c60107b2166a909c22724254d1624d861aa66f082490f52b987b2133295bc4912dc94a16b0c858aa38b10a48e252398922122499a500583864012823cfff286e36aa7ffcfff049e093480c4fff9ffe0944823522980ae016402e8d7083b315540ec52158d32066a012c0330056009400e83412b8d483e328920f235542962ee90a4a3db013c2664f7b869e0b1c1914c478c9a199a0b7cc471ef605ba8efc6010b45472e07680f10a31471e302864f231d311e0ba816e979318ccb464b77988e2f241a78b76a38711ec91451a1872a4a0a8cac0c100dd462e24083fc9c8f4094846824b20ad188629891370f46188434f4e43a5ae18420b7ce4702de390a7bdc1731ef5429e56e821914c9419e107821116b53f66b7a861a95e308441078af09f2b3e54a2c4fab9f5604e40968f409f573f646b440b19f5604e40584fd9825e37327d5cda7025e358a7cac139025a3d3a7b3c24704860bd41004f2b805e465216cd48d05b13c9e01683e09d3b15c42fe8e9c9e1b5a0c0854ef583f64cda762c0e702953aa6307825d0be93a76b5f92849d334a1c05e4e978686066a6e8c20304c535e60e0833102cd35861d785050841351e0978d4699db14040b24ab984064652520c12d1d31284617582f5141b16d431e49b587c200c40854975803625d2192c2c70649268e0e181629323071c0914989810a2ae24bec051006a0f5c699497b9c3a25de70b82651c3525d601883e08ed3049c70f46d18ed21b424b5ca4103ae28321e4c3c90669253e2b79214929707f414b8240927356640dc8198925f003400991b492534f04157943a923f075c0e88a04922b245461e81d1142124560eb81cf1489242e14a925f22b502d62fe80b491fb11f430548ed88521472473c29f048d2386470861f28d12386aa7866691b31a542a948d18a523932460c64127ba187c30e9170916317fc42b48ab8c2a23442c24891a25e133229dc53b013d222e3e68816882b10543324879885e145a10bc2172419217e31f852b276521760288ea890b311449ca484580be569c0798034905316a4862481d84fa3a723a8c65323421f4a37cc5ff27f11b5e0db807d01b647b235bc1bb23bd1aa60c481648a67015c36b44df84020912259c5c10a850f9e0ff83ff2c1a00cc17a8244840b098c10285f287030e341c0869a86b306cc95c42c581ae11fc2288091003e) (ReplayFast.packedGroup 6 0x68c04d80f31c2601d407b80f5013a0fe470e8291043e01a46978e2f0b7a45dc71245bd9c32016c23d86d5018e1eb2034c21f0e0e026c1fc8e1d0522386402d80f31c260a3c70d81ef034601d404e97250daa16f4712804500d234ba2dec09b017600c41ff421f81e6384c04d83f91c3a0a4c710828f1c360c841488e1903de027410f43f987f2386470f82f30d6d14f62df8a0c87f35c7c01883f908e211ec71491531c490fe6bb081a301e6384c03a809d013602ec01881a122fa38942d493090e09068e04d80bb014e03cc70980f701ea00c40118029035e068c0d68e2d1c2a3884774930b053a38c46978e1d1c320fe4712971d2ed90fe61fc8e2e813700a401181a10a7a02f404d8e1527461f3c718928b2e69026e04d8e250f9e38c401885bd08e25d1a2e3c5c71c4d16f60798e130346026c7128d611c4e16f42e3c5a5129116f62e38e19013a00a401181a10a7a02f405f809b1c4a358471388fd01ee03d401894911c3617c431e8e2f0b7a0ffa04dc7cf1c6223f40148023034214f405e80bf013638842e38e1901e6384c04e85a908f64b1470a81a326dd4b1605f93a32e4e470c6974d61a76238943e78e3108ee106447e80290046068429e80bd017e026c71085c71c3203cc70980f7013a038401883ff0b4a35849628e2ca7631f3c71885c71c3216a447e80290046068429e80bd017e026c71085c71c3203cc709809d08e64dbc0d18e1527465c9c3558d2ea6df01d438282dd24d5358602d8075035e1c1404f82dd23ca0dbc18f936e91fb00a401181a10a7a02f404d8e210b8e3864b8f8e1d1c3e0bc41c1965e8f9f14f471780f701ea3a1c308453d8a7a34bc06480c71c3a1eb69de8e148a7b026c710853d1c3e0bc47e0453d88d202a404d8e210b8e386402d80f31c2601d404e86db23ea1b748ed876f0f0e074c718853d090e11fc7128e290b521eb400980452e3e3874b9882ba8f5b1ff4697453d81e6384c03a809d08d2171c70c805b0dba1e1c0e98e271c6211a403a809d00b61b743c391f50ede49f429e85051c5a12342418e251c5216a41d783f10936107229ec4690062006c210841f075a10cc1f08e2283a711a42478491091638947168d611c4d026e2e38e1900b603cc7098075013a06b404d814b03a611a4247849109161b747128e2d1c4e1e1c6b041d3813603dc07a81d31d0e38ba17bc707043f1c6c12d41d38c22026a0a5c0230052068405f92c9017a1214714409b81e6384c0d685c71c320274070802300520684718821f017e4b2405e8e290902120c7128e2d0b521a7404d87cf11f9026e9648e29090638b423f8e270a0a026c8f287ad029614f40b681d32302385210fce312d4a03cc7098075013a06b42e38e1900b65c9436d87af0062087c71682f70b520fec71242f78d3a027447e421fae4a00c496e8e251c3e26442e38e190b52016c0798e1300ea02740d686db23b603dc07a801b05ba0bdc73a82370e0a18f470d81ed2e3e385c70e8571043e4ec2b92c47b08ee5d4ab52c1a12d4a197c09156a581ee03d4795c5770c79171eb9285c68b9717142e5863c8d6f0684091409d8d6e38c404e974b013a09e43b4c02f04851ade04e8279005e09041468e212e4602722e3c02f0481170e9b78e268607170c2e3428b8a9238b204ece190506386c1448e210d6e0cc4181828b1c62068404e8e2d0def5d242618548813b38641418e1b051638c42f78e270512388435b83311c260c7c04e80e1006214149b786f70f0e10841d795711c491ade70c82891c420a0c7958e1a860738641418e1b04fa38741448e21051638c413c81a12f1a0dbc35b836b059a38541c185ed2d4a0c0c3b48e10af1b0a2c718848b1c4e123c71283af092238b41418e1b0512388404e80e1063e0cc4709850526de1bdc3c38420ae7706cc0d7973aaf17047c708578980660feabc3c2cb2a52550a974c28b09c216a497457719c425ce60d88e11035a5ce2ba2c1a1023d01ae127806aa40b0a5490253bda77a387a8b0c291056d0c368ed8e74834334bc71781a11c4a458471885b91c3e0c34bb852c9819634ba8d0c0b907f906868d08e192f0e38440e28e21051206840df8e1300ea5e0c71481b91c2a033c02d8d2f081211b48fa876f2f124b242d497451c614b2635583f1049a0eac70b8e1f1c5e4b247115745817202dcba25789af0638a4bc38e11037238540e38e2d0aaa38ac20384d718b55e1ebac97831c5211b48d08e19036e06f40dd8d2f1c2638b471080cb09c22022bc2c3bf1a7d5e0e05c80a509615e060968e10aeff17bc70d577d8bde389abbdc44d2c055d860648d2ea343468405b97611c3d5de6b918e20aeef170412151a1a34238c48b08d2ea3435ddc8d09757aeae38428d0c1f503fa029470a8e1f234225eabbbc0b72e96090abb8ce2b275204e40dc8e14a2c35dc48b08e14aee302dc0968e111c3e5dc4bb08e18aee302e4bb7812d1c22031c0d08057038a388414681bf1c2601d436d87af038e38b434e977111f95dd695f917d2ee70f0426957718b4a16a41fe8e24a2c3458470f576185e65d82bb7c47b08ee38948b68e26a2c302e405280b722c23874309976d896238a2bb5c94b00ee386abb4c2dd04815d9e0658532aecb4e8c1165763838a0492bb0c241005e0482945c0d925155d7e23583ad08394f362d282971c36))))) (q (q (q (ReplayFast.packedGroup 6 0x125c7104009829e38742df8e25029638c42d482f700d238440d984e1013a03841ab80090dc1125e0a78e1d0b7e38940a58e310b520bdc0d082dd1ac2387a17bc5bf1c4a01a470880e1051e0a4c70d8e2105c20bdc1ac4365801e388470f838322c5052e0a78e1d00d238440d985bf1c4a13840228e13013a03840d082950296068c370828b05ba0b8470a8e21071203641b2815703bd0a2e0349756829f053c69741d38b525c7c04d414faec201a470881b30b7e3894270809d049e026c2d48e311c5e053c0d1c07700f25df470d414f80d2384404e81b31c3e16fc71284e101c21b8409693a905ba0b8470a8e21070a493a04dd343125e0fd2022c5bf1c4a01a47088059013a01d40d581a31c32011470e828b2ec2169404d8e2d09c211e436e877507ea004cb8f91b4813700a40228e1d0136008c0d09761092e02f403485bf1c4a38440a7846d01f9053e0e98e210052011470e809b00460684bb08497017a01a470881ab00ea016404e80e10daa1bbc2e182dd06de0c7c271814e8b8701d40d18e1900d238440d580451c3a5d8414585a5013a5c7c38241d3808a38740d18e1900d2384417081d2808b011471880691c22008c01481a1052a052c24b975b0179125e0228e3100d238440d580750b7e389402c809d08d2122c24884850dba389c7168e290eea125a145c0451c6201a470881ab00ea16fc7128059013a3874bb087090dba1dd4145848b092212147138e2d1c52125e1d784e12e4e0fba145ce1d00d238440d18e1905160b8471082dd0136050c018801b004600a40d0849700d238440d08143008a38c470e809b05160b740d18e1905c2388470f86f71c5a5d840d5809d00ea016438486d50dde03840d0836f0bde0c7c2e146f78052008c018801b24060dbc1be95a10dee0cea384c0691c22068c70c828b05c2388416e8e1d0136011471881430b7e3894018801b004600a40d084731c4e17bc24bc36f2b423502145ce1d013616fc71280691c22008c01481a1051638740e98e212ec2011471880691c2206ac03a85bf1c4a027407086e109c210869708e2c83a7026cbb080451c62068c70c80691c2206ac03a85bf1c4a016404e80230052068424b86d5101228343bf84e11c3638b40e980bd0bde389c1d7842109c7140494344978b7e38940348e11004600a40d0828b88d211b405e80fda7465d6204dd761008a38c40d18e1900d238440d585bf1c4a027407081a101760a8414d8e211c360b84190809b141a053c23c8501051501160d18e1900d238440d585bf1c4a02742d4847b008a03f470e9761092e34bc17088fd1c4103f602280bb0b7e38940d18e1900d238440d580e103420a3c1498e1b1c4207bc19082e125d2201471687070dde4c7c0a740458b7e38940d18e190b5201a470880e1004600a40d080fd008a02fc964976106ae02f47148e1d05c2120c23f8e211c3e38b471383832566200a022c5bf1c4a11ec0d18e190b5201a470881ab00ea016404e86db0dba476c3ba849709c63874b8f80450026045c1fa44e380d238440d18e19092e387c1708e2101fa06846b044978b7e389423d80691c2206ac04e807500b21b743ba86db23b6068c70c85a903e31c1411b801307e201b469740fd8b7e389423d81a31c3216a403481431c2206ac03a8059013a03846788cf305ba0b3407e84b506ae1b6c36e86e10e0a476c3ba84e32e3e08dc00981ed03e20fc4388963686af16fc71280691c2203840118029034202fc96480bd1c52120c23f8e2d22f6389a0d1c02f06ae068cbb084971c39068e0a183570e1200bc3d68297053a0a4470d8e211c3a068c50647ad86ae1da2384c5bf1c4a01a40118029005e0684234847b08f238c4716829f049202f416680fd09864a1a1abc02f06ae0a74b91824086af01a40a192f5005e0d5c96497611c5238749128291262a0b341848d2f072a031c70a43579c5e16d4018801b004600a401783571c3a5a74912435780d238447108e2f0b7638c42da87ad00b216fc712847b0356027403a86db0e121f3c0178a0d1c363d6c0348e1100ea06ac070809d00b21b6c38486d50dde4ccc1ab81491c2a0dc40b681e2941b01a470880750356038404e80590db61c2436a86ef25ee0c8494e816d26660dc40f18e148f9f0a5c70d945126711eb62df8e251c6211ec0348e11035601d402c809d01c200c401782dd043e3874bb0824112961b5405d8e1b0dde0c840a785011dc11ade07c80fb0b9516fe0348e11006216fc0d992d31c5916fe0348e110b7e1f3c70c8e1f05c2388469787ad0d6e169416e809d034223f45068e1d1ac30e0c1b64a0d806255c471880310c265d1a47ec2930532387470d9761049e52423e7c6b70b8238ba3d6c03108d245f237ace21273a386a371c0691c22008c01481a125da0374710926d05c2386235bc03107f516fe01883fb25c6123471680691c2211a40d984811c524b2404e84871c4e01e402c86db23b616946978e2f0b82386473a8233097e386c70b8d7309a512ce2598e2e87f30fe403745bd849e01ac1fcc003045d0bde3718e74843f0a44017976883470b74122409b8dea1c24378920103de0b8411782a7253901a604d80691c620a7c70c81a30536386c14a8e1d2e3e476416e86b68347026c0348e31053e38640798e130542388414d8e1b064207bc04e82f680d3) (ReplayFast.packedGroup 6 0x69415a42298522170474f41a58132120404d8e310342018c9388e1b050e4d6c219828b03de0adc14983011c42113c22b8e271c4611dc1d6841d0f021e14900871f0f5e39d412d834f0c1502661458e2524ce026404d8e31056a12b40d2843308f634bc180844f08ae389c7118405083a49cc1f841a5875e0eacb8d8e268133499c712828b034238a41ab8e270132386c03f927124da38641b2805f1c2234bc0d2881105120c320d2c1a5036208a204cce25051634bc71483571c4e496c3b991db07de026470c82831cea0d6440882dd1f82384204cc25906ae499c71781a1104a02642fd43ef86ae389c7128e2907de48b470c43ef851634bc141881125e25dc21abce251c5211b469792c924ce015c00481a1010249b470c835706ca386c15d9283052638c471097712e864804402838985ba0b84b974365834250a49384357a4ce0684040926d1c32389414583571c620a5405e805f1c225dfc1acc46d1a5e4b2402b8e1f07063884bb882e12e86480473a435788da34bc96480570012068470f83950706385471081a7276a386cba19201100a0b74ba8430dae623882180c3971c3d0bde2049728845308a47104299aea23852145d1611c32169471792ff056e38c414785a91c4a177c4a492d8846f180c93e42358402090a114c3891c2908969da8e1c843f11b420092a883e3389470c827d00ba4b2423480090342184c718848b0922389c7168079075e5c9cb9d86db0da647d48ed86c50ede0fbcba782dd0449068e0fa81fd12ed053e0d981b52eb9052e71797892eed046606c8e151c3e0bccbc040e19c560a04bb0840b01c23864b8f91c281c33c6c17993a8813b15c42d0409b9a5e01a470a8009034204b4bc54099853e16ec74f406981b612142584045876e34fa011c2952645004e0049744801f05ac709400d81ba4812004c0691c2216fc71280451c26002423c847308da38b47138e290a2a455cbac400980d23844011802903420024716800f013238c424880bd01fa00341458e14801b16fc712814b1c325c9c0148023013238c40048e2d256e387404d8d2f103a16940348e11013a0164009800f001a068c95d81b125c2388204dc0991c62052c70c80091c5a008c014828b1c2a4adc697824f1c3902660348e112eb2003c0048e2d0132387400980691c22052c70c800d013a16fc71285a906c902662df8e25029638642d480091c5a003c006801300d2384404e802300525c7c04d81a51c2a1b3c697971d1c51003e009814b1c3216fc71280691c2202740a7809903e238c42d4800f1c420a4c14c8e1d1c365c7c30986b91c521c3c3ba93c71f5e389c8aa8e22813302ec009814b1c32002471685bf1c4a01a470880e101324b24bb08e291c3a1b8c14a828f023238c470d86e50b520c320f8c013029638640348e11013a0384150829b1c42386c0d882e12501053e009814b1c32002471680451c2601a4708809d01c214547138079029e07c471882a11c4206c493041f1808a384c0048e2d0a2a389c2808013029638642df8e250b524f220a7c0bb0026002471680691c22038404c92c92ec238a470e86e302321b7c3bf814e8027052c70c80091c5a16fc71281a100264b24bb0800d1c52387405d86e3052a0a3c2a08e311c3616a473a947d029d004e2df8e2500d238440a58e19001238b40118029002606940d88e151c420bdc6978e3103e21b3c714971d1c3a4eec1c4940083e302ec3a940138296386470f80131c4216fc71280091c5a07c410f971f1c3a0e0c15a421f829638640228e13013a00bca48899b1c3507c62d285a92ea9004e2df8e2500d238440a58e1900b2027417080131c62068c8fa86d50d9248040f883eb07da087c112c3f91a5d087e0a58e1900d2384402c80e104521ab40328d2e83e301a4708809d00b247d4900876f029638642df81f11c49004e10f814b1c32002471680451c2616fc71280691c22016404e80230b5208948fa87050ede4804b8f82371c3a004c94683f12e4e38a2112c0091c5a011470980230052068403c8e270912145474c421f801238b40228e13034202ec10f80791352389a10fc21f1c3a052c70c80691c22016404e91f524020894718829b1c365c7c8ec42258b7e389404e85a92e3e08d210fc14b1c3216fc71280691c22016404e8295051e38c470d85a900ee089473a414b801238b40a582971c3601dc04e82911c3a5d840348e1100b20a7471081b10dba1e1c0a780bb034215220a7c0451c2616fc71285010a2a202c713414b829e052c2df8e2500d23844070802f1a5e10243b485a507e61dc48bc824105ba3e0cbbc414f8296002471680451c2616fc71280691c22027401781151a5e04b470a814f1c4e087c40842f789221d4a0a7c4892c31052e0048e2d00d2384401180291c521b3cbac400d804600a40d080bf259202f42418e28801300bc0048e1902960a74bb480091c32052c14e80691c2206cc2df8e2509c2011470980fb01f20274070802f06b21b9c3ba814f0dc201dc03c800d1c36389c1fa85a5049217c4180863c829f00bc17b414b801238640178e210296053cbb08e1d05220bde1ab821f8b4a090a0a7ce210b7e389407080691c22052c0d984e1013a1b840d18e310d3a25fa0a5c0091c32087c70e976105ba01a470881b3005e09149e68240801301a4708800905c2)) (q (ReplayFast.packedGroup 6 0x9f4ba68e188003003c00080032e824e8a001c0132eb23842000c0031c3200040098e111a5e04b470f8e1505de4a9a001c0131c22000c70b81ed00c6001436291e1045e387c000800f017e34bc02b812d022638543698385001500160018e171a5e00ec03180131c22003c054812d1c2a4e8c0a382f700be388a001c0630026384400780a31a5e00240968e152746026436281471c46000c387920123b61dd4002807700f2386caa78e26800b34bc00780131c2204b470a93a3028e388c05f805723ea488c04d8e2d25aa3894204800505ed000e031800f00263844697812d1c2a4e8c04c86c5028e388c02880030002387c1c293a9045e0b749278e2e800734bc0a38e23001e028c050800903d6000c01a82f7076e389204cc0011a5e004c7088e1f025a38541c28063001e02fc02b91e100161b4c08981ab23b2384c70d83312585002e03b80750016386c70988a3045d018e0098e11001e34bc12780de80bf4afc7124001802638440078d2f01be0004697805f04a2093c08c8e1703ea386202fc00f017e34bc02b80131c2238840d8806323ea480436986c5000202a407e8e230132386417087050b7a03842d2806705ee017a04cc0010026384471081b11a5e015c00780bf00c61b4c36280fd1c46029c00481a12ea2385481480991c2d018e0008e210026384400780a70146002403b80790016386c71380631c2e07dc42e8e23023203f436291e1029640a470c414b85c208ba08cc00f014e34bc12782411c3103f60078d2f001206840a393a30531018e00080131c223884697825100c63864170886680c75dac000ce210002018c70c4099801e02a404c4063802638440078d2f00c6037e70e80d90459018e03180771c36004c708800f1a5e5d9471781a327a9018e0098e110362003c05f80a71a5e015c36991f50d8a1dbc070806301be3874711814704a238bc70b9405279638942d2821e81c3004c70880fd001d037e0098e11036234bc02b800f017e1b4c36280a901460284004849300c6387406f8e1f05d60bd40358e1701335ccc2598e2480d707d49a84063801e0464697405f8a863892000c2dd0026384471081b1001e02fc0548d2f025a38549d180d91c3a093c02f8e23257e389420482250002002c98b806a80bf00f40a3840f0a661b1400591e1045d003e070800f1c52017c71280630132004c70881b1035606cc7108e131c5a01f4774972c81c3003c714814b00be389404c80e11c3209f4697824f2ec2053c711803d081e14cc48480790b8d053e02f8e25076e017c712917d001e38a402f8e250132123cb964147807a103cb94400f80be38940f8814f1c4e017c71284810342018c0e981a5273a386c0708e1903de052c04c827d1a5e093c00486b90e0e1c6c3bf825b063e12b4219841f0a02051c00741d3829e389c03c805f1c4a12040a580630132038470c827d1a5e093cbb081a1045252440e986f48453017c71281f18b4a462a0e9c14b0132038470c827d1a5e093cbb0800903420e2438241a59c4206d40d38e2d253638520a7c05f2d6d052ebb78e3100be38949f993b682270b7400481a102265cba04dc00903420454bc5405f80be38a404d800903425c8470a811f1c2206cc94d8e2c813700240d0811f00be38a40a5809b1c61052e04c80e11c32384402f8e2904fa5d8423d81d309c2069202fc3e30132038470c827d1a5e093cbb081a12e3a07c4204846d1c621aac2d2814b1c3601fc14d80bd00be38440a7881f044b015c8fa8533257648040018117045d053e0d882251c41052e0708e191a5e0264127827d08da5d8420486ab0b4a5c7471883e303e200240a58e210542053c1128e11262201f470981af248a38b2112c1b30841053e0708e1903de01dc2368d2f0812026413e824f2ec2015c00481a123ea4aec900822f022e5e2a0a5c0e11c3207bc03b846d1a5e026413e824f2ec2015c00481a12e7247d49008389045d038604c814b053e38c4b958e2f01c249dc71240e182960a5c0708099054625ec0fa936a81c3053c0a582971c3602640708f1b04ca385a070cd2f1c46101401e814f02960a7c718847b052e386c03b829d1c4209e404c822504a2385c70f87ed01c10896bb08d2f2e7a14ca0a7c14b053e38c423d82971c3601dc14e8e2104f202ec04c97611a5e16942da823b044a389c67f8e23007a0eac202814f24fd089620c85fa829f169423d97611a5e015c00481a104a2385c9b58e23080a0fc43b7811f23ea06c4708414b80c206840a58e2923de389c112814f1c4908960a58e2900c2068424080bd005a38bc2e09318829f052c714814f034b459c716414f829638a404c80090342026c718814f075e11cc140976100f234bc02b86dd0f0e12a4219841c829f053c0d9972e829738bc04c814b034716ecb96414b8132068c12140999c3a38bc04c81a51c320a442e0814a834b06947148e1d0132018c0d08229044a11c42358e311c4e0a5404080bc844b0a1c11482251c360a0c03b8d2f1c3e069471492c91c3a0264031828b00ae06848fa92011cea0b741498e31052a4a0c05e82e7070649e2149ce1d0516089470d8283034a38a49648d2f00ae0a1c03b91f5240239d436d871f0dba1d540f782b70526182c12d834f1c410a1e70f8e1d25e65dc2114d2671c39069670e81a11c5e026424082291c32) (q (ReplayFast.packedGroup 6 0x3aa62bd8ea890b300dc8ca402d88fe2162010c02d004102460c780908b7b060c2de4f2f8bfa4c0a78ac0d7267534c62448d309df70d04a414ee98c864d32223c529088d3aee32594e89d3f196ca0b4e9989825ac2734c651232d396e09596ba804300640104e3b8596550a71bc3b72ee538ce240874e98b33164636853518c938c68b683f708c538be19f95a69c5b18fc3218b4c9bef01348dd4def8216013c9a74ded80960ee422a83e0977f0cc405280a71cb50e2e0e0939c86ff0dfc1c5869a85170a2c5df840b080e100c6f7428b851637b4208840d1bed37b687484131bd90a2e14590ea91a7234c85f4e2b8c6218e42c44e298212041c6a1429d853a091a713c5352dd106360c684629c4b0abc4324e2391125b8a710c2af2ac5387e192814326bd387630293f09c3718fcb724e198a6a5bf270bc1171a7d3856302881e9c27196ca2f941b28fe0a7c8144e118c260dea6dcd167090635ce05285469ac33f9433e8fbe9a8306f438e4d3f869e0b1c00b4d2f9eae53d49184cff847a081a679c2c70dd933c61558cab8ca20d2c9178a0da87246aa4d4cff1023a133a4bdd3ad0ccd25de2b7921e927f45f42f183b0925f18141b441158c8e199c3fd87612cb1044608a81110d650a2e1459100921312eca8392ae91fb17644a348ab843251aa451c0850a56450413b4473855211ca445c34102b64d5a433c56b2882222c42848258bf217cc14d8610903f390430a406b8c0a01aa40ec1910722078a36ac6d51c6638d2405c0d903cd2026b7c931a900b08ac08b82e89007045c09d47cf8a6a46623d7c261040d1eb6294955a8f0f0854a718fcc8f0b0c24185829d04691dee7d38f25025a36ba3b9c3670ee51dd62c985de8ee7045c7a247718a5a4d7a3b4d1b105c91d56326882e8e3708ac820409d8bfa0272388c2150e111b0e34486c28da3186c35e8732879f01041e786d1010d1c2632187eb0d261f1439b87088e1f08643e0872f0e1356642c34707823218dc476454f869657f49b6880f0ff6153c3b096b48e0b4ecc54046f786961a8a37ac19f032e0d04b6741279d763e8c0938f208dcf072424885468dcb0b0cb3546e38a4213acb8246df897610a4a2184d28227180404e8d090092044a36ec5bb11cd05a60b181690386145a36ac0831c663c541358f2e8d9f020c13388da8d734c6c8be46ab814e4bf2354c051247519a61a4834f182d188623f84308c1711d49d045f18336011c0cc45c7809a01240ce45c38fd218942c245bf81da05922dec0ed036e0592048c0d3008e024209dc10302761ba443e4589a6360fea2b0c2ab04ed15062b094330a11142e2908531279e142a299c5210a6218843d8856089c72bdc5ab8b452ab22d3a259ccad19c512b624d927a894b17fc7e344978066098c14d8998870708541c182da88f715fc08c447788ee11ec6c3824d1f4911ee128824b1b0911de7ce8d83049e3e62239c6051c763d5a210d3650b3d107e24e861487f3190c8a843f59b26155470643f387b6134a1f7c62522910e2629586928707229c2c443658a561fa21acc2a92d510d5eb0d8616861b1dec19a43018062007c08542f5810212249dc4013802639a472982651cc10b8e34a8699073d0ab67a68ed50252376214cccab0a6a331a14bc2c92d910a4e319863b06110a46b4f85f485172efc2078df88507197411dd2ad061101ae2b588aa80c30184035422f891a053a116cf951c6d07be042852b29a5074e11784f503a618fc9c881d30b4a18cc31a864503de08b4117823b03460a0c1458cc522622d1a145c65b0c66087a141c1d326da1fdc35e85a50c6618d432281ef045a08bc11d81a3068241d432d8c8d05063314adc8c6507be0a2c083815726ad0a2e49f95b907be0f5c01a849b04c21854143c60301690a0e898953884770d0425b85392b464db44078d370fe21fdc3f7823b068e0d541a987a50d7a1e64291833709ca050c02e847b258e01e41d7841d0f021e1c3b786dd07e21294156861a847712dc9bd422f967a07bc322822f0582527a117c65b0c6636e2116c65b0c8a18cc1168be3167a13fc26795a301fe0b8a116c1ef0cbe196c319822d022e13d433487f10f8256e41e5822f17ea162c11686330cb6197c0f7811709ea56e41178bf515120854580422f87b22f6c27f8bcf099e12a490d849b1ed908b60f7822503a508a68b7956483470d040d14225869e0b1c08b84f51eb107be32f81ef175e50ec577421f89fe4ae20f7c65f1702449c0e992190fee1af43f887230c8a18c431a863303de3a1c53a82a91d6e02d424d8259171e4cdc13741efa24e07bc07f8aef296e07c61048eec83df2e0426983d9171e126c30d82a914e906962ff863311da4de40aa81a483a72d5c32f8bb50c8a32dc27a86650fe21cbca8f41ab84a2105a0d1d3750346599a0d2d2390a8d068e80295b68343180c20c927c829f07242a3414b9a120f4c0a3c0350afe098408cc429260d044e04780d72321028e05195c301b6217423140fd81ae023a070c08d07b6119206fc6390c620c1a04dc46f036a1b4a04cc0ed0d51018e77d81711c71017e1a183a28027004c83c82692031004e1358267200d003e06793128017184424585f8801301ec1a0808d2905001621180038bfe4cd2000c0131c2234bc1168001001e036470e827f1c4209ec70d82811c62) (ReplayFast.packedGroup 6 0x148462654b5a8762c8aa48d52526c5520e2908708a8ff2c8c2908b20a8fb2c8c2938b1ca8e331c42908c68a8d7012c1f052e197a231e460892e1170524e69568938a8a35be435c519f8c6e18ec8cf5433ad9e066297ac1c12b55025606a80948023004497a52b380224aca84ec011213944e60089138a4e30044938528d80224a326fbc0111bed38be0088e2e9c530044714438b80220e2a210c01108410bd600882f49a8700446a14009802200228f7c01123dd4d46008935090bb004442e400d80220032a14c0112d5d505e00896f6a6cb00449b245458022151274ec0111d394f7600893dc92fb00444be489180222242a02c0112b8d0f2600883c88daf004436b52b780224ada77dc0111df54f9600893e4a5df004497753f580225a4a9f9c0112d114f3e008961ea79b0044ad053c9802255829e3c011296935160088d44a73b00449ce534180224d0299ec011267902f600880bc806b004401a512f802244ba9dec1d524614eee0e7837aa77345b42eb4823839e040c41153b18e7233ca970c3490c9a34a435d51c58aee5b72878c34311613e3e39387c5224a161c12c85690be934a61578aaa8e3b43f487885051f1d1bee1e983db028d1a3e344868b18da5c2438e84bb0d1e17f42b889511a0a1bec687c3d902253416008834102b64c7421795a692a30f7c79c84d28d1f1a243458c6d09762544b848c7b0df610a49bc88ed263a050c0b08a210296020c3478d0f252e011c1f9414b8022052c1ed8d088df70044344868b18da1c744a8970918ae31d4254849d0df634141a0815b263a592c216842f2b421d4c2f84d058d12315c3458c6d097628840428cfb012f025c48788c1808e134a37dc4a90d12315c63a849d0d1631b425d9709299e145c9af8d051a511a3e344868b18da12ec3478625118213a48df84cd01fe0f2c0c086fb0b0923063448c810d1e593c4604d79812e243c024809c9a1f23b42149307094a097c97684910cb6184238ec6890d1631b4b848d7909761c748e2833111d91c763448d79039231d462b84a9093a1a2463a868b18da5c242a3842d263a288438e81d11a1d47162ff8429023217dc2bb92e09af31a2463a868b18da5c246bc8c5709521274694935f26c6533c682c15f0d12318c8b6811f1a4213846824d79a6f2471431b8d78a75b0d040ad8338a7571f64af14d79885204646bc851a90f30044946887900694dc61a09370828f00441f088ed02c2051a9d4c63d252f004494b51e19d4a5814af151c3a3c2470a9d1c259050d4e86b65819ea29b1a2c8a65391836e060c0ef537b847a596a9bac665275626029b7d6a3023d4dae202905ea6b703fca4f534d8e5e22729a1d0c120a616a486a506da072381c126906ca67736246ee85551bb1372e6da8da50496372a99cc31907393afe11588269d633afc6a8824d1d614cce3268fd88df71eec37d4f039aca092c6b1447788ee3eac09c812f0162092c6b24d879b0e3c0c0988fb4a64709347914e679a6a399c09886d49f5b3e8c6c9824d1f5915961a08564a62f0d1c46653158a0210c2989c093032d4c4608b8f0aa6171f0439795991f994c2634596e6a2f70b048bd530389c23d0297fc65b0d054bf6252863726f14bde1288db6a5eb18ec94692f384c20cea978c04f2bd944d625d9134a5db18f41998dd0a5d318e431a863b0ba6582cb0a52e38bc6174a964c5f30bf20a6c6e84d1d9a3a4d52962d0090cfa405243ac60107b221d295dd16d24f94aceb4184c91bed4aa62b9913b07ae1682953c57503ea167294ed51b2c25291651b8a2f0a722912938c07d27e94426ad99271168d39ce73981751f89392e1328e4a8a2b43ec8848401222d0a5e28a8297061a05aa7f8c64b1fe1397603b807300f2397284ed12f09a51d3626d84d921391bbe0d6933906421d34377814ca51b130c2608034a51343543099088a50f0aac54f5283a11a184c86c51318ae244c44125281a26a18f293fc5272a1d49de344868d180d35ce0548d729fd7373c3098e04867b04c47f5430d861a0cf289cc07f2271481e03a9206a4e72e045d883eb173549c65ab8539167949b6a798cdca4cf14c42978c62a4c34644aed9378a49f0cfc19a5239a48a0c3a740c6891d0148b610c821114cd48ae628852b143520a686c882920ad488eb808000a43b0ad4843520580a24a22901c07704f647d28fcc0dd09614786ad184ef18e5476690e8256a387568c63084f9196946ee31a86390b9d46d623182df08bd46c62b58e8aa33f1ae42eb5199a57218dc90f51978bc23bb23b4c76906ed357e0818d5ea32b1a2c3468afe9abf467c6af46e983a2040c8dc86e9028313e40a0517b8c9a527a8bcc49d0c3545be50c852518c9458631f9470a2af5ab45eb4f2780323c9a3f3c5690fcd454608189f89d23122c2184d559aaa04c474851418052042a898c60f2669449e10a86e4a20322fc5af4dbd820636f2500cbf90a522802755ceab2de63c3a875c6390f0942be85490810c2642ba6dec1cf1b7943a6b4f830ea0f32d444f281d51629388e71192a4850b0a24142903ea0eb03d4bb144e5896e14e42725007869e1f4a7f8c64d0c8e2e8a7e3c5210e7d3f06290922a9f5f594c32c8bc09f4b32b466b4f9d8942126c6464f998ca253b27cac3432b113a6631b8e989f0710d4baf4f5b891a1d4a7acc1b923f1)))) (q (q (ReplayFast.packedGroup 6 0x57c430d5747847a5162ba2cddb080a4302ba1d18128e95d063898256a8b7364ca2d8d8eae630f7c084938ea86b257c1ec94348f931f243335709ae125cb629385230a5628dab84d73114465c242928c8cadd35cb429596e8ae7b27ac2928b4e928748c4153820f12852896292852314495cee4e5852515955ce627f91beab2f27d42928ba488970f2c225556bab2e55aa2e1c6670fe21fcc3e085c2ae6b0824b0b57338a4e20bab76c6992dd925669fb8958947f33142928a3eae635cc427b84f119095cc662584ed189d5cbe33185e0ae5b277429189e0a8f31a9c9fc47df8fbe276a8efc60128f2477ab95c21529b15ca6036963eae4f082407f83b2ae4b1284afb57238ab648c2b90c5dd21a55c7e1d9921f2e3b04240839364ae370ecc90f8109020e257c9b257098a524882b82c2112e194f3e9e788ccac97592c5ab570189423252b7cc4051bbd1aae3559340ad4b075c7f45313824626c490d80a503724c4a4f1c1cf13c50546090812301ea0542511d6a5144552b6b7c81cf295a30e2b7ec3c109991ad632186b4adb7198c1924faf8c963eba272c65109c90fbe30e83ee83b3033c0ec537b8af64dea83ac2fb20e9592625e964882230164088428386220a0a2e1c6410b851b8e34586e28147022c051470d80b61c322a0c5210a810f26ad283c8aacf18fcab34e138bb2384a367c2a30d9d003e0d4800e82974fdc0a554c78392531aa0bd6db282d4f7603d93dc83b306a40ec43a583620e92422d5a510892136346884cad3717f4b4d4e9dadea3a72a02d5a528095be650581d7147d278e0eb89e2adef126c89656e98a4a2cbab73c4ff0515467e319919eadbb45b422f5531991e54c2b69c4c90c795b2e0468052ad93022c0cf56bb8a4214a451c56b7869e33cab5ac34f15f958e63019638ad6332842958a4aac0b0294b0256af8242486c25f84cead5b048c93581b9074111163008444ad4b148451255bb939a14ac55b54a78a4a575a936c63b0c6a4fec8dd4b77a94e49b20afc15f16ee146c31d900496ef057c28e4b6b96d62ddaa1ac6372b764d9214cc2990a6250d2b51c2d102c924664f789192a1527be4f785290a562e3a93fd27f156a14a44e244f589ea2f8a471c33f11c527be4f7852713e95a7e638852718a55a761078aa48e0b198c38255dbabb646fab49cbf50a4e2f72b44c34d155d59ae53e891914cd586e5898527161916462c8961aaccf03dc184565b809201340cf5659816e4dbaa0dc56f28360edcab9457587ae59621c3c6310c7218dc3c280eb023e02dc0e2857486fb0df41c356598ade0f7ca95564f87b212a2b25cb0106962c4a148d3d5052115d62ba824301bd587e0e7896aac37131431e561983824a7a222c3d9088a4ae2b0ac52f19c152c61a594b0ac2735cc8da5611ad4e2b32b05c293046949b69368cc4ac0b076c1a181550be2024c74b55ed886200cc1314205840a17daaedc4bb2885572610c8a5cab8f012c0cf55c3897618f2ad9cb390a4e2d5aad3d1ed006954ae897942886c30d841b180bcaa23151c0e1851ca97318dc71484cea96b3d340968dd8a3db47b4267518d8c8e1484298918ca91b13d427d8cb6a8ff14e46f4547d8d1a5baa9aec2092a5528365068376a5c315dcb414979a41a25e491751cba55a0c3a8a8c23d2da53cb62bb94289c3f041c01a4bd781d60c2a3efc52916451c1638287df064a387c5eb93810a5252d270fd3812aa251f4a69947e97af55444ed494382f209da47ac31921a5238e97794048fbf2e0cad387f10e5e58445924751913a286a382cbd718f519a662c85038a6214e462d42c7822e0b1c1a787050dd90c961928c79170e32045948bd50a0631ac334872d11c519a61a7913723f619a43e94017822e005a382c73b0ea21d0c334c52d1c3d140e5ea82c7069e140c63046078a62250a281c1170a721d42192c3250c0e19a438282c70a0619345108b2b0206527a382c60717122b9c4f68103291119a663d8b83164a0d3c796946f02861dc4a5c460796ca2bec32682c122a2527a192c3250c0e19a43828bd70a070d3cad3946f0fe214b43a187df0286140a382d48d171119a61a18c7b17062c941a792191e5a5224a3787f9028603fc29687b903324d7c0e68c67239639fc637460797a21c1457d43258cd24b84ad387f10e86181c47a832502862f5ca37852d0a074d7ca3783252702140caa88b2097af50ec59548f5971255445734607ab4e1fbc39c91370cd223d45b28afb17ae2f0c1b4864d11c25724a3793c126ba1aec3039510a91b2b9ca468a6cab5715dc2528c50a97352e463355a78cce48643268b88ab430aacb2c55998c1a183c05e4669a2ae2dbc8ab86691785562630693ff090e4cd28abd15706925ab45c453b9a7724cd2ab0c9752139238e4718aac900707442778802942f148450b555b839e3882aa7d12f099d472e63c84fb18dd37be8e58deeaa8715a42c25539a6de0c12a92c9ed0a522e02a8fc9ed0a4a2dfa50cca190a5614a46274a199432149c509550f815202e40ef54f580960af27d0d1bf099e12fc9d04eff8162360c7d081311dfd53ce10782111649360e0588d82a65f4cbc1d054ed8c263782736c56b0f0d39aea768e6d087210d47354e6da16610fc73654ed9cde432421d90b4a7434e840ce54e98432295aa71c4ff09a9534e214931ca96f) (q (ReplayFast.packedGroup 6 0x198c35393f910d10046008864d0cce02741e581ab2be24e047274d1f87be0f5c9fa80350996055caf74011812a02741e581ab002221a632686670fe21d0c68f88691c9f2b644f78abc9a3f2a244f78a8280230d0c04e96f502b652a497893cd0022068a68ecb392dee2caa4fac5712f4921a643493a31ef506aebd581aa8ef312848c641abab5e193433384a91dda5d844fa87f70ef202741e589ef03562c724fad7bd164527be3fb86bd0fe21df4bd341ab8942105c75b8251049e3fea04ac1ab1a3a0a8c31f809509ee1a3c50c89ef20c24d524f7c4f714321d563478754812b12a4bb981ab1a3a025415189ef2f562e3c4fa8b81041e126c0428e4e93df5ecc5778d1f266506ae0d589ef2ee506ae0d597729a3b5dcc68e86630552083c18c900893df19ac3f8872f13dd3476254863f2a1606acbd98d1f0552347268fc49b2b7e2c8a688d2210632347a4f7c20f2aca27bc77441ab8cd6542c3fb877909525ebc91097bd013a0f2c30e95bf1fb206ac68857bd96625eee24d95f6aee749fc33183192f765dcc347875514d95eee254927f24425ebcbbb8d1eaf7340846ed825121115ede2658d52af6b4e04910868d151d5ece59884f716395ec62508c9b98ea126c64d57af8d1e286491057ad838602f2bd2c2cf2f495eae1079616af5310a425288252e6e12148da572fae5e3bb2bd3c4430342107a224c52b08915e9677697610f5d57a69ea95e8938314ac4e0555d89de5572943c2a9250d5e8e31e8207225d5daebb58deaaf4327440428aba9b6734046d9824b1b914ee62bb93b8af3f108c05e564184de5904908426dac8209b2138c2a904e15e761ea91deaf37171c9ab56339e7e017a317c6590c5d57c6af89632af33096420c92d889eb13ec27a5797a2da4712bbcc6370be518be31795eaa1a70c6c86957018bfa0914bb092a6ad773e8c790812d1b5557c62908527156525ee154897a947f5aec51f5095a12a5de4af856c7ad8e3202b7cca490a52336a869c4ff21a542ee86296f92175511e24d9700a86329342958ca285ef50c4a23403b80760bda757d2231d5d4da62b49368aed35da419b57958c3e45c2b8ac49110492dd630295e286930d24b8a8b749997332c61756f38d121a2c66b52ab814e5cdc10242b98aee4e6c8a585ce81bb037415c436d866a0db40e0c33503820cea82fc949255617ca715ce2b20bd34d6acc85f28dab1b540948d349f93011c07e4a4194825bcc6ae4edf9bd63f240998ede8bcb15fc2f242b9ad7e0ae2bc9c3eb09e64302bb7c9b113224d7ab09d3212c25367e6cf84d2a97b52f423245e5a52e179403f9398a51b269c9468518abbb4d5c9d08093014a05aaa54c15b098210bc28e5175817652a22f6d4010ea5125e2be84972bcd0d265fd8c3d06922ed22f2d2970bda1794056917499c31a24aee42998532338228ac5152ede43dc20390eeaedf10342019104a8db17fc983946d0be5448e891976e9b3f18dc6cf912eaf2314a464651718c8245c2bc6c0312f195e3e2dd85f4a46b48d4668578d885e268a243c4870bf538563278e14a2eb15f49cc91750c21579e2139306a24315f42fd4fa5abce146214cc29919aa14bc6604ce185323382656d121096732b42598fa50a5e330abc5c52f19155e2694b800aaf0317fc005577f80da2acabbec5ff27c64a5abacd26923f10b867a690a905c24142830d75916f536d66da9060a0ef1164bc19076adb3021413b4f29a8c609347944eab8a0a37fa520ceab026629024cec99d2db15db6bb68d7aa80f2524a03927caef3103c20490929a9b352c1258d4ca1f743ecbbc8411081a3812bbccdf5082643dabbbc4a109362ad27b0cfd31bea04b47b0577389fa13e456b4f5f9eda3d7c6bb43878ade0e1abb1d76315515dc604584b0a1f743ec88b840f1c115dbe62a849d18e55bceb798d7aaedb3dc42078f60aed735ec1708dbaaed34ab4182549d8bfe1192a4cd4992939417e8b6905eaecb45b49db927ca1a7470c86957638a6a2ababb0c94b0dba02d2bacc49d17015d2ebac8daea3875d2c8e1575d899a257c89752ff8d4a4bfaba5d5a32e9557867ce84a12bc15d1682981311e4915462a897449b6336cc2018db0aeb745b4469505fa76e17ea6dad75b1b6a104482f575b882610346d8549da18252746ed5759a09a1024828400b801617d2babd16d0b7249f2a36c29b04c54e662fa85f701024a5a97bc577297645b42fd4f759fd23dd47045045a44a4e641d14ffd9ffa51b46d3824f20293ff682292f71ff95d5681c90a304a2381a830d0611b6d5d4e80e8409203d4186830840f20d15d462cb88d2a0c7418c6da84071b65418e205841320c541968328db6ae9f421484184051b894dae8558f5105c2415262cd36b18b1474e8e9839ca0cb41842029064ae9b029cba651d3a3ee5e0c8e984b0ae9b02dc0f05257a4ae0782933d31b22ea1ae262cd74d1b6919a63348c5924ce31d2ba6cdb1080236ca9b5d36b081e102482e536ba6d6418aaf8cdc7080237229b9c4a12be126769b9899ca65703749954feb9fd6383aa11d0cf1bbe103c85d541d9976333c29c8ce891a7234ca0e94231bb15d2e27c84f319695266a4c8dd9080e3752a4cc40b2931431e27090c6ae93377c867840921895d16ba290b6a83b50742008dd2a3ef02ec8fb436f8392053c05d836eabe3) (ReplayFast.packedGroup 6 0x214c4f28b1b0cce1fdc35e87f10f8217fcaf189c1225a180c2148493094a4da422f49e58c9a199c3fd87610fde44dc9c085252b422c4421484bb26c61c7c296857728822c5a429c9d92b4227aa304d43b04b619049be8af713aa199c34487ef0fe61fa489b852510a615dc30449dd84c250124e0c66728761fc4b9e89c08df712ec37d9190938350ecb75868b169d15f6a1d857d13812606a9989809383096c3208b5713d655ac29487f12dca170c34583cb169e34248c88fc9271d2606320878927b608648ca485fab2e14a442f4855ae7614a4a97457d8afa215242fc52113e521569c095512a6515f612d857d0aee1d522bec25b085217fc90c87ef226e1fc43e086472f5218dc2b4857d0afe4de429691ab068e16141e586df293a134c19f8047282d214e576875589761c7e25293790c065a4235dc60304b24e6a304caed15e6510425d938684b7160412d449f8a6a28b224ac6890d162b4212dc25b041a0824470425b84b62ba4326820d0412451c1e5820d04120fbcb74950723064e3a12dc20d04122384106820907de14ac4f5820d041248643f887c10b160f3447089da841b1d5400889c12d6227040088755012a083460f8b33144e48643fd87610fe21c8c4a195ba841b1d5400889c12d62217c0088755138254242958a310c96199c3fd87610fee1af43f8872310a621544c0831f055644b4af18ea50d76110424f84950c12069c13b93590db6083438f825a938300443aa938113822d740818f5693834e0452547af859e1eba42fc09500221d54505885f188526063f791370fe21d0c4f28a3113fe5b04a3f8de902861dc451c483f84b2595a3aac755107e260459c483f8eaa025441f89c1287648643fd8761039e48c452c49c1a8762c3241fd43b13b91d563aa883f05922704a1d852b13d65ba490c87f10f8227d40598585226215a432f95c293eb0f344ed49c1a87646c241fc83f15f24ecc4e089f513d6084429583ee95f350ec41f89c114ce27d6323834b2ba127064eb885f161120fe04a883f2766276457c852b0d1a20bc3258b0e907f025453f868d1382170c91083cb09d2295441f8f568eab1d549d98b7113ea2ba432686670ff61d8459c834d24214736280915896e327d43aa809516e2193458693e72e5527d64fa852b0eaa47349d989d513d648641a687fb0ec248428e6c755012a27d49d9852b13b127d64fa87558eaa50ec52c47558022473447087550a56256a3aad3810b860f343aa8a7ca39b46c429589baa363170c1e693811655170e31f85c30c3e18749f651618592570a8a4c60327713aee3028ebaa2632cd429589e69eaf458430e8627293d26d626791ed136a13323d7c57f0f5d3a2e25d978c94475cb45114e6987b25d726f7c5fd1bdd27be2bd89ee944b14845124e278afa579a70cc6511c31269e1b8961e90f3269c43c4def817644c2650c6511c4d2af66f791be94c7122c9b149f584220fba451c2a9114526069d98abc8f9f44fc5a244fda00a151a1bfd16d266902561bf943b01290fbe1f79795105d025604a837f0f9e1f143fb8b2b09fa50923e7ca672cfe2ce204ac37f2aa2025220ad2190f9e1fc204ac37f0022025490c87f70e2e105452c82110552095c0368b1c882b48643f887c10c8e26043318a5723620f3474584fd14c615a432f85e309364dd4b1c8414930348643f887c10c8e08447ab964d229215a43318b270bc6197c15495cd242648ca3e7c6892dd50dfe008837f0f9e2b7a311c62313021f623e7cca10f9e31ea4c0c72f2af91f3e27e97ba86ff025400892190fe21cbc39186470d1247343e7820f2d4e20bc1bf96928f9f2ccc4fa8b5086ff249c12c95ca844b18144c04095802218fc1bf822526661a2490c80950fe10896008837f044a18a4ab5943b0fee2ce435e96f68c5350ec5ab422580220dfc32392190fde1e64aa88211229218a41128b3115d21f3c59642258c8e0dfc90c87f12aa21fbc3cc86892e661a2457796052b5e2cf41128e69160257745a35605aa165baaaeec4bb2c0a056c7d2437f86fe4734999437fabba48643f8872f06fe48643f8872f0c8e1a24b99929d16a253645d756f7855245e2453c8a710e559feb268b2aabbb2d74bd58bbaaad7199ca1d937ca8670aa413b4095aaa2025452f533395be50ec53351cd95a62e464fa8ab686ff2cccab28b9080235cbc1bf80110cc60c7432f856f2dea02742ba82cb2e8d44ce9fb84bb285143ae16491cb066d41869b783089ff702ec8e64f7b9a0236cc6d14d1fa866134a67fc6372e3a134a5dac63721d52d9e26791ed294927be1658cfe918f59fc922830486ff568c04e83d72dea00441ef93f30ae217f4463972f0cbe54acb69802f19fe08f41308b6713de0dfc1cb830696cf0d0caee49efae5e004404e857107ae5bd41ef93f32a56231c67f82612d8650a4262823d2e123ff4bda48c7813a0f5cb7a801107be4fcc25d89b72e5d21a60e3935e847308e40054095918e2962008c0950022027443483cb0c7e347c7bd8b670fe227bc346948901fe2ed4ab58788976b198cb9c4b978a4e4d525b3cb6916ca2d9c89949ef976a27bc5cb4f7ba43219ac727cbb509ee2e2268fd37d1a3e199a5b3cb6713de2da268fcae913de2bba4fac527270121a604e96f5068227d468f41ab84c24f92008c011013a0f2c2fe81ab012a))) (q (ReplayFast.packedGroup 6 0x3c22ae0d2fd07f52f5e180810b27e62f5aacbc4a90a7e0ab4a2286692b2e5ec2addcf47025a10147a44e578212395aadcc4850c2156862fe947ea1bf18cc86f46d989221b6223cd04d08f241527f7c5d90d013ede7f28fef0c263eda73cc3eb010a39e2a60d4c119d13b8666d8ce519d23b8465d559789365782ab5d3d52d720cd299cd3390741127e298849eaad30f7404e554386025022a97c689227d54260db880aa88f511c24e8c50a983530466d5503acce18f2a60d4c1193e32ec672849d29bb14d4ac35095adba4252a64d2db12920fec1e08516a97b25248c591cf08bd527e30085712f515276104809ca91355dc2a69440a8ff15c400549a38852268aa3dc4eb0932416aa37c4192a8d515625d9454a8db4424a20545787b2477aa2ad5072ad150962b884a4a82f18149efd3df2bf1222629a8888a81b1a243458cae9113157c4449440a7db1a243458cd0a7cf163467f41f583ea0a429e3c1cf145d3a2e25d85fd0ae2570c745895127e508ee164823b066d34ce2bb914b2f1d088e1118d332a054e1e3218a6087ab0f541ee93f29a3f197c68f537d95ae2b944e8955d158d4cf656b852913a14ce6937839ea2ff470c81d48e98a6a194434494c911d245fa992c2112b91474699291d127960c2405b811ea66752f425452238cba582c1824ec78002488c1358ec6890f15dcacc80bd090e175a97ec3011c6d4bd6017801b006254aa978d1eb12710a0e164835b05065352971c3012c914ad634a8699074d38f671e91aaa443036ca255213820e4ea28f4c10925e2134a8d8c53f096612a48919191a38613fc88a5183ad0a57028a3d2ad1f4944c62ff9131038544e666f8527194544c647681590bc9438e32e90df8c6e18eca2c4869a55a21a473d50d38c823b8283bd36727c94186b3193f507b6042426a4e419c82578a82dc68928ad3fc624994dc9c3b1a2470e42059a120814bb891909dc319543028ee081fb012407e4e31a2da38c42324fc9a3d251ea7abc42925913b8629a8ce0995b14fc65641c3a6f2129408c88ed1ae6070c89c4ea9ad8e33aa511d72d14453a363448d1504322d8a73dc4bb1f49395e1ed96ca9c9f17fc9bc842906f9367e45b8521116934d6164835b124e53540a981572b824f5432f857720c10cb610c832c9447288c5129790865b19041964d1fa9be03ac9924d058b025c12679d59927352efe3dc955c95d302bc8be49f586b63fda49fc3410bfe54dc4ee88bd8bfe0f4c213845e83570d0401093cd03560db2385c08d281918a6bad845e8a23132c0cf44f582ae0cea271c637252e0564476437dae2a17ca1aec02d0cc616042f190d2865b1fa47469170840b17fc05d8423040a09762ff8423090a117a0a5c70b074100b612d802d14160d0c2c092750732198c27f95a32cd100b612d8343141606944c28663029600b44ee81d3897a0f4cadc41a5821258c2016c25b14160d0c33185810bfe125c57487f70d7a00b40cf81a50aee09746f696db000617e4ab8914b03a618cc97141d38aee17fc0018603259251540e9425d805a198ca7141a584b60d0c505802d0332067c57487f10f8217fc33185810cc206941e58ded2a864b2441280b92d9d069612d8343141600b40cc81432c622ba43f887a50bfe367c68f84d3271e15fc05c84b5104a10641ae870f2212521c2888b4a805b282c24b85ff04b626143318581020e042494b825d005a132426596db065a10a40d292c8865b4a5c1a19077065a02e449f432d8bfe0d0c0b5819b233637b469a402d9416125c12d89850212041c01a85ff04ba3aa494b921b02960cb425d853f005a072c0c4978308cd00b61a185ff130a5b3c0cd919b267a00b4b46432d8cc656e212eca0b092e096c4c28109020e00d494b80ff02963fc4331858104ba12ec263853f06fa13d4264832d016e02e430884e289eb13d4a4495ae89c71774871432d9416096c1a180ff020e04244c29297092e00d412e85ff0296198cb67819b233600b422f8423017a5afc99c425d8cc6198457487f10bfe3fc4964820308524e641be86030c524a420a5c25b130a282c2c08347065a09740a5835f0aee28c457480a923362efc3f881431c4e3b84301836906bb1c3c271425d865a0d1c7f8825b130a282c1a1866323ee47541b7835d01fe38a412e8ae90fe20df4a3786298e1e44221bed6c313ea18a4417917b0a422d3a1aec19925ea5b3c45e432d84b6261450583430cc619841be85ff06ba0cb4b1881992416055cbc4432d820e042494b978104c20cb457cd12f27510df63318661068e096c50583430b0247dc1b785ff092e0df495a8ae925fa2be4679920b157206642639721125e5232679c5ff0bee3b8431b857f26ce13fc9e34b7188c2063c2694af98fde1ce43f8870f15e62d046798b0495d3486433586670c9a393a525c9992736098401a4a31ab3217fc9cd85f304be5e7a12ec5ff0852129412e95991049097621481550a3500b62ff802d260e51b42f9825d090a56643084a27868e27fa505c58113c927764ee8efa93ff056c682810925e24e3a168c9b1024a0b4427349f5a8762bda4f2c21d01291bee21495da829712ec9fb937911da1bec0b0916701ae052a4e0ce570b5239ea429d0df0b52416a304c6410432450a2bed64909764e3c1f9814684b7096c2be86092876193433387fb0ec2) (q (ReplayFast.packedGroup 6 0xcfc1ad94d518c631f42bb865f05924a0419f835b29aa318c186857705925bfc1ac85ff000628c47ca808b001a118a1acc28318fa46c2186c927067e17ac34d89270bde17ac20c8c7d0aee197ca6a814304c20b24b7f835b050618f41e384b501f600d4647947702ca1ac405c8227078a0c3451d87f10fee1e9438b83590a1e4e046824359aa660d6442a4d0595a20d645a74a3ba4325234335430d8966290c1868b551992190c8a6430d94760c3402489772946453251dcb4d1476040caa4817c861b143468280ff061a0f6c274846709264dda682c7ab0e021e9c8ce817d13d24e4c4e84c8fa9aa0b242bb865f0c7a03ec49382612dfe0f1c01a82831a6a04241cc90030096538a63ec5770cbe4582631d259285931868338adc98bf198cbce8010981718fc605430d861a133a0e4c1c927391a1632d868498bb18049b292551df5316e4a580b498171a4ca78882e979b1a0c32d85de96fb14d43504b1f8cb63fba3e9c0170d410b9632982e52d0e1f4a552d1b328721a8a37bc56f0bb2196cab9902901760a7c8be945e862f0c5c37b498b8c0a31f2350c6a1163d24a619f8c4a91470aa411594692ac91a863508c0b1316317449488a30d4a28562fe914e9147318c63088a318be48643f791370fee1af49c0948918b524a650a88a318be318c30286430d1e2a949ef852918b51a8663188a318be18144518c5f0d420d1c4948aa48d435a748d48b7d0d422f3416486430d1e0aacaf191e10fba1f64391912504ee09640bc833506822852625c2c92bd243aa350c8a32bca0b0c1a58c4b28a61a84409881b0e861d84b478265245d312e451860518bd262e63188a318be11cc55248a3954a2c7c4518c5d1a0a180c38787d92bf124de38793aa914734143018b1f114617645528c610c4725ec31195f89147318c5528937163e190c68286030d1e0aa410795cd18c223f46058979179a0b249ca8c4b114628541a08c8f12774ebc4c59142926f3414301893b126e1a3c5be8aa505522c7c321820f2aca1ccc39687370e4e1af489b827718c6194c350869f0d2618641a981b508de11042a680c522b934166828c61163e3e84a1d8c5c9f432c7c2fe80b504b23e8432f93b9154a089c10782a92b965aa438a87249f432c7c5be8fa10fe21cbcab28aa49f4334146308c4716f934165528b1f0b1631746eb82591a09375e10a95cb0e4a46743dd957d0c563f32682caa5163e162c62e85770d1e4e6c6258711191f149c62d45cd92964ee22c5d2bb28bd0db615585cc861b12fc31b84d507b6292a103c6410c862c920d5c1ab06da12fc25d820709aa490c33e94012b9245ac46986692889081e15a836d2c3e581425e830d225e0f8410e95c9035612f431d86372802081c2dd81fd2735081e74f82070bfe5c1a1b6c4bd280245f2186d61f098a01441ed83cb09760734186836d0b164c8c256458b8b1617361548a9a8b171904682858b0f761732549c4f32ca9173615495fb26122a4a256cd9b201e102c80a436d9d4a1d643ad87c10e2a0db432085850b16189499287890a4608644248a5886db0aac2568b33156e083cb1b430d8d1e0c346088c5118ce2c9475285230c864a8a186c641246a162c3e387bb0ec23a946049309181906aeb0f9605097a12fc25d863b0c6e18cca0081e322d60c3433f84d50d2a1a5c7d0819d02a6050c0f380a701b60db430181ab086217e413093510d72579c334903d253a48d46478c7b18ce4e9c62e41ab8c6619fc34a84bd0c6e54dc8309573047a06aa1b6c6330cfe1a5425d8637289a17d499a8dd722b10c363199401097a12fc25d863b0c6e1314ab986b90b9a0c34a0095732486078ca3a8467086217e41b6834122950db6233869b0cf6565a186c29f0c6618ec0f184bf09761a5434c8681033a4e840db85e9061a0bbc1b6561fac0a1764b0584c51e5d582e25e86330c6e1764ab984bf0c7619fc26a869500c2253ab02c0ab0142079aa8ecc81182a0d2c5ea54618626197418e502f8a6a32aa6b8c74d213513666fc84d91ae1217631e81fb01f2217213ec27d049640baa28c69508cd50ae94e81d726473414b86820f1629017e352805e9877256c4d3c1d1253925ae4b589a703a230ea98cce2909a548d610894e8a08701ec0408462a00b4d9c7964dd7a0c207f4a8e4d7f9bae37742828d7e9ab71a2c8a14b779ab62ddc65e4fc9825e04c46c9499da1f64c644ce4f439f92510279ec5ff2f51152680285488d774f7c35d91429e6f0abc4bc4defa5b237bc8c249718c86083c4b84f09849a3752744c2091099396ea28917c9b67190c4b8441b88d6594420d42918b724eda11cd3d504720a42102c11329a608126b4d20d1acf0824406d21f002117464a585d088d711ac21a880c9ab72ddc91a4d01a1461d363a68f4309ae3cf226dcd691a02356c1258db309b635926adcda309b6358a680cd0104a2093c8214d49a8025cdca1586109a8f04dca3081311d11009e6ad8d671a8e396c0134d479ace351c6a44d699e12136c78b93231ad111de23b8ffc94d329a4b504ecbac02133a6e0cecb1b8204a479b525f85520aac54a4edd854e59026b6c0bb24bd355676e8d55026e04ac6b65509833e54240ce55e787624974ae4819eabc3202c05b9162abbb0f1c21855db94ea045c56055c9a80251d2784cdb3201d3a9e7538d8d0252) (ReplayFast.packedGroup 6 0x3e9a570cdaf01b629367d38a27814a27fe09989b38ef647ac760487989963b0208ecfa71b5e1dec099811d1d8120fe95395d88ab71c8c41f85f4894b180c2c5418d885217fc252837d104a146c242818d24e9130e2618eec8ab3195c1a686052afd155e0ee9270898710a46f7410f8986156c2ab810e89873adc2ac927a87bb19f484d415982b2130c4764113a99e044c2b8811904c20f7443c49a3855653da44ac21d056a406240dc20f054e1f643ed87e30e5e1c543b087f585b6095c09992308e0f1d643ec96448c13196c33f450f8846489c93e444389425632191c443149a143c2928cd309760c8c62282ab16be1824672965d2c4e1c943ad94e48c13110c526850f0a4a334ca4f94308c0f4a5c727450f95c20c8c6228443149a0a9c9dd8b5f0c861d64397957d0c4e1e22221cb5f0c0e300c2218cd30e0e0d04513850e8887337c3048ca3093a1c1c1918c450556110c67286410fe918263038c030e0e0c8c62282ab08863394320834129a6334c5af965d0d1618241fc869304b20d1c39b8ebc8feb1a2c9aa44438646337c3038c03068231142fe857105561c1c3fa92d9016a1064301881b1946127430c87d90fc61cbc3be876108860dd41e583470b420cd4104958316bd206e3038c0306465712383c70719bd1fd612c8b5f0c860c8c622860718060aac66f83411036328c24e87f50eba1fac1ba868b068e27fc669481b96be190c1918c450c0e300c155857129a6487c66982091ab51fd635e912c8a1f190c1918c450a1e4eba303c60719d51f2e8dc97272419181e3038b5e8ee312ec4d146078c0e0c8c1558c448c0f0c8c622834b06ea1d8440d8643064631141a5868d06ea25e43ac872f0e8646e444a80ff02861a4c1048323188a0d2c303965d07663392303cca30a46334c3b88e3c88f7194c1a78606864711ec5268323177a1f2c651808516be1e8c57047cb88f6293466f8323177a1f2c672850f16be190429487e9233a22723e5cceb07b211ec5268cdf0a521a242b8809d04122b8415486bb0c862d7a3d1d565041e1ccc39394328a1f1a24675447b96be190c23d913906462ef467586890fd24674ab28ae088f711ec5af864319be0c8c5de8ceb0d12143c3f48c030f3a534c66995eb197d143e70c8cbe88f7337c290850e8647337c23d800d18060c8c5af82c30d1a4694383c5212272143e66984bb26ce44c223dc32306860034601868d01fe2d7c3218cdf08f6334c65f84ef0a5e14844038e4d0f5207343e5447b81fe5ce2191c323001a300c5af82c3286229343468c7c864700346018b5f0586143c6728a4d2cba483439691fb08f609648a591a70646050c0a2834719a610a4476851b0c6618ec261923888f717fc0068c030f46334c23d8707023210a40a193310c7218c42fb87f5068e43a23d1c00d18062934292884c8a1f00345708a4d180626cc5af820f2d4e1cb48fd850f04b24f548d392d1028605146698113085223b41ea851b0c66130c1a392388a1f2b845af96a70e5a1e8c2b892d9023210646698525028a54f42874cad841e572a63ec1032349318e344950093eb435c8638f54917f5a24536460ba0d242841278e00853f16ec14f93ca89b7136c7fe443b8a6a52bc7cc43ad875a10ec305963d010d219e16e8117117e19f449488672496486c6fc8fd702663b9a494d1cf07f6462c01881211ebd22fe45f91cf07f6462c01881212ed922fe433924b24363f6c77581331bf9219e7b4867d1ec91b561558b128acf0744294856689671b547638eae892b007498643598a0214fa186cca32882329214cc5ff236903ee0ee80bc801b03ec0068283232e249c130800d01f615c42fe82990c660d6214cc33f059255ac1ad892913e903ee07d833f001a0d6c14185dd043a02541869025189618cc31886451c9e199c29f87f1207a1f0414c88bf16ed0c3607d821d012a17fc141800d0bba0cfc4938261059255ac12f96ff29aa0d6c93a830d060a0c3c3588397073218c432286670fe612540768a40892b393c94e821d0bba18fc259895b0a52411c24a87e889674d9c52595b9127d0c3695694d482cb419c85340fb867e249c13082c9001a55ac1ad828301f624a4319863102ca1a6c1cb8399061a563c29f84b310ce465c62ed65b043528c6ab48c5c90cf177410e90a520de40f412590a6861b219c2ee821d061a5ea429f84b31fda30ec81e4867a32e0d664a8821a861b544c2ee821d29463b8474687e90f121eec3d9937d20ce1c44880416586b6003419f892704c20b24ab580fb125218cca6a82830d2a17f42f485eb0bfe318c18681650a2e3504acf8546861b0a0cac78165843a1774a60853f096632b4837903d2cba48b42d4886681f70d6c19f82c92ed1003632f8577001a0c3463e892704c20b24b7f94d506b60cfc31e80fb06b2087404a85ff24ea08ec1cc8a3102ca0294bc191b4946317fc8979631011a132423243598cbe0d6c19f927d2d3616ec875400d850631f418685770cbe249c13082c92dfe535400686950c7a0d645188c8f821244ba518c4c901f605948eb846523610d66a6a82c90cbe00341868695266a0a0c63e96f3124e09641ad835928ee290c18785bb2d36528c3c486930f661cac9be90672b950d66a6a82c90aee197c31e830d0d2a4cd449382612dfe0cfc0a9959903ba067c044912e801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee238846f20b24adc82a400f9b5e0734099877b1d8203ac01f800f0242047c68f91a0801f00fc0e6813920a6003c82a81331d821dec07580c7209a02fc7c280c30076132c9af904b11ee00f41d5810b0602011c72a8171075a0f3c21f904f08661884828403b838a139c07584cb209623dc09082dd17920c1cb598645209a0eac01e816d038a412405c80b71f0a11e482a81a9018e015c0378e5500b20eb41e7803b209e10ccaf6406f82da071482480b7209a06a406380570d42137401d8263075600f40e29049017201d40d480c700ae07dc08e83f101d21b1c0379259223d03a60fb8ff503d600cc1d5904900ea073468b8d190eca1ab4a3383d101d210cc2c1843127861f948279041073a494a08ec76d0ede1d948fa946704fe10cc9e19040818707344ff40bf839a4ab43bd403f839a04e4829800f20aa04cc760877b018e18d431c803f1caa00dc06182dd05f60b2416584cb209604740a6904d08f2596469a90550352031c0b8904920aa015c05f8263007740fc142803a829b4ab47c28171075a337a08ec4cb209600dc47b840f22da41448a992ad209e0c047c2816d0759030e0e681331d82486c3bd40bf84f60166824807300ae001c973876f23ea09fc15b9040807f073409c9053001e04cc760877b018e015c1b9921b037e3e1403a81c5209202dc023807b20aa06a407582dd05920b2c9f9810b075205b494684cb04c640fc142832100762f84282904f077e413423c88f727ad00ee19080750a6e0c8403a814d0dde479429d400781420294003863503f23e9c01d8e551b5e00fc0b68133023a3b040238bd6807f00ec0ec8e54807700ec82a81f91f4e2b84828855508de32fc05f8281094e1e4c366803f010e00dc6d7403f807e3b040fc8fa7018602940b6817100b10a065709051087e0a04825403f95c2414401d905503f23e9c2aa846f197e02fc01f81750d8a412c1408797010d0a060618ae120a202a4219843927fa413a0fcc1f91d8236bc0038129036a3c920fcc00705020a940fc821a854b029405380a92682395406c81b320810a0606c9041014a029c05493411caa01340d9c26b1fe9030e01d850126be06cc0b68007014a03e40b182c901863954069811c8187030c00381b302da03e40528163066611aa0d9cae120a200ec82a846f000e32fc05f81d91caa0a047d380d91b5e41040d981b51e4a0a9476285bf1f090a9602b80730de24794364809f054a21620dac0f5248506ce01d9055000e06bc0d981b51f0a3c9482482fb13611b1621f8797259d0dce3bd80f5023d07665709051007641542378007017e03540698daf20823e9c02b86c520ea41241b9827f03b2356c38146c581a61dea20ec41d2e8916fe00386390c6a18ec053826725da40fa20ec12910f101662df8f84800f001c01dc0a900761d4c7d3403b839a003e7d38bbd1b5d001e0548007001e413482b829107fa467c8bb400fa0aa003c82780a5014e02a457090510aaa3e9c9a08e5501b241041338058801f2b8482885551f4e036482080a5014e02a49a08e551b5e11bc1d78ae120a210e465f841d0f021b241548858800f2b84828905508de32fc0038e5505023e9c06c8daf208200dc01d904f0872003c1528794807703648208c45007511ae133903e850336bc0e68a2684f7132c825403ba0b200ec061d04101b22d7a022c50127f900ee570861320a1001e003904d20aa2b8482880d52082011401d861320b100ee8278daf15c2414482a80c30076412a061c46b0f261dfc7c1403ba09e034c7d381a901aa41046d78ae120a200ec81f827b0186204201dc04b209e03546d78ae120a20a0401d8d6f0b2e5a6a01dcdaf223e00ec7fa428195c24144362876b0186496a02cc61300b101160698fa703520354820805d15c241442378cbf017e011425386130866415c82c85ef207e480c3c8876f05011e4606a90410756412c0258ca285032b8482880d52082184c82c8daf0ffa030e2d29736808b034c02e8ae120a211bc05f879119ca03540614007a0aa001c0228dae81874104140827b00b3300c82c4045808a413c02c904101b22932022cae120a211bc0528ceb0f261dfc36680452082035406c8e551f4e10e406189b2808b0a040224d05ad2e2162022d05720b22b8482880451f06412a675ccbf15c2414405f84a7087210d472a904b01aa41041408d04800f2b848289055000e395406a80d31b5e4104675861300b2416482b904f008a11ac8254ceb9b5e015c570905108de02fc3c88ce5a40e34d43bd405995c2414430990592f0a415a003cae120a241542378cbf017e02a403980071e4a01640d986d30f22129c21f8ce4800f2b84828905508de02fc05480a70142001c7d3928b1b5e410402b8ceb1ab7481c69ad2ad1f09341682c804520ad33ae01b8cbf15c2414405f86c50f2201bc25386132d2e10fc82c80452095003e6d7803700ae41040398ae120a211bc65f80bf014e10e4253879504ce1e4488f903f240e026c8c28f8506624122003c07315c2414482a846f19d61d8c007800722da413c21c841c99d732fc5709051017e1e44253843919bf45b48274cbf997e02a466f8ce5a57e412a66fcae120a2334e2078dae997f2b84ba54ca3877217bc1f0903f0b2e09947fa4c4584ce300e2f7903e977b1dec09992491d812d7e0528daf13fe) (ReplayFast.packedGroup 6 0x2fe414a866b0fe21c8c3f9806317f20b842b7880d041204ec32f8a89052a0b5415f95c317d618fc9848bdb0c020f641548ff11d6d04ee0318bf9052a0b845b4864d0cca1fc4397815502762fda0aac15500c70c9c5e38a89179e0b84036836717d60d4c5808bcf151201b45f18bf700c60fac1888dd525b62fec29c8ddc86cf0c9c5e38b01179e2a240368be306ce2fdca64806307d60c446ea4367979e2a2403682e106a715bc2ec934917b612a424d8e04864f0c9c5e78a8900da0abc1a983559b8a19f46e7435386e20ad2193c2e115122f3c14a806d064e17647044327979e2a240368be3055e0dc45fb83eb1b9a35b41fe8df8852b0a545e741559602055454442e196022fd45e782190e1e1c4cb948a88852b13cc5f14267842a0a9c3879740827715bc09d880c82ab2fe4133802d02aa2fd2133cbf916d208ac2d283152c2e001c10a970117e905565fc8b690b4a5cd4b97406397ee2da45f1806307d613cc433406384ce018a09dc20929b22c02031cbe316d2045c09d89911e8a0d240aa89fd1a82040c782839d08d60c9ca9f806282ab04ec29f8b6917c6045c4c88f4517f60d541a98349052a0d0c1d081db0ea639ec990848d091205547a68f491e9611bc2d288111ad50a56352834882772f8c5b4811717f604ec34b86a5178e0d24a398f4502a227f209dcbe316d2045c09d86830c660a5490d84ce852b3d3c2798bce82772f8c5b481172cf619642748bcf052a27f444e810302761cb439a846b039a1ce435f921b09960c04174813d1e8e56ec113840f22a60b8214acbfb17c60a545f5853921563d441a4834302a10a56434935f26c63d147a8916d06921a744fa834309160e7c1d082950aad099eb3d8b6917c6045c1a3926b0dda1cec397889d13fa0dbc7a88bfb23aa47dc1b385390d4a0d0c5f584bb26be5acc1c5890d02963cc479d818504ce38e2237c6a516d22f8c5fb8117120e11ac08189fd068605441cf83a108de4adc7aa860517f511be7a28f5117f61a7429c8f5517d6298c8ad446b96d22f8c08b8e8f132226c476c935f17f614e45f544698c0a55e20aac34302aa060c0a5443f93823a0a062c0c50d8910e60c286aa883b3f6c7e984051b25106e10c884c87e3555caf543ed8552031a1e8c4d51e7200f21e7c2af28b906360c68f3c875f129421d43ad8bb218221d5cd0909764e3c0d988ec8753003401643a3a49649ac1d1438f8c6618ec25f91d086e70bb4090436d98d6140c6404321809a4c3a17dd6bd0b390ade2b985a0854b091c9ea94f8852f0d7ca13428f86462b1c1f58aac850b0d84a7c428195e2294410c8a7684f748b456f820f16b909e6977924e84c7598cad34229a43658042694151a43658040a841f9a6920f644af8cfe83d7096405a41e795d62bdc29c8aec83b3066c2f89292836b12ec0ac875526ce4a5a0d9c04701da062408541af8456001a0d6c56f0b364afc70941718c921f242d6414d87da15b42d5411d9bc2093c84740f3a6523782074c6890e210396104894e8197104420992848193190c11440c78c86083c9ef93a3228502fe1a6957e813747ac08f80f709a101be15a821d010e02fc04d943b00de030e15582a914a9026e99182ab013503061088a5a817f0db404dc2b5063a178c8464087856a0874943816500df0c74804405d9e3236740968f9e80b301ec03f93e10025015e34c8695265e4ad2020d06b223616a4882403f8df212a201dd5110a7d00e60799242806f14048aa400f8c761ae2003c00f1f4e001c01c9051006e5e0c0f040378072414401d8e551b5e00dc060800702da12c42548469090211fc219904d209e021c1d7838e807b042c07884cc807736bc01c9051007a1144827845b0866003c7d3803b030a3e140c78ec101ca05b40948f251eb2016402b838107264154824904108ea141413f80c90d5d00f601c84a920a100ee0078fa7000e07846d7800f1f4e06e47928129007d00e601c803b001e3e9c01e80411b5d00f601e904d001e3e9c0dc8f25037a415427084932e961a82020d1e729de3b0400d8129023e3c9201cc03d209a11b402e803b0926003c7d3800702da063c0c28ec11f0a03946d7974b025200e479281b903ce0164020812321be134a02bc1b900ad01660078fa7037206bc82a8057a48a03dc8a3853e808336bc065807500820e041c9904920821e0c13f903f2ece5a6488f8597236d0106003804b241100f601d800f1f4e00f401fd1e71d8100f66d7803d2096003c7d381291e4a06e49568f850246437c207916d25ca1a84827848d20aa147c2828c6d0a6a106a01ec03b001e3e9c8f38ec102523c940dc803e807700f4792803b209610746d7403d807a003c7d392411d8236bc09b905309fe06e40919327230500fe82b83b7036a0fec09190df22ed00f672a90410366395401d904b20820144133923b207d00ee6698e55087e0f2c249800f1f4e00f401d80ad25f200fc8b1403b801e3e9c97c9049007636bc02b80c500e6001c020816d259e1b2c3b182b724b209e414786d3013606c40d690551f063c947c2904f01e60a5c4d84041801e3e9c0039256807f412403e807f010249e47c2903f08c20c8447d403d9caa410401f87672082395401e803f887e1e04309826720b240fc2f7975f209d00f68208daf087e01043648d0528ce4134309829120b1)) (q (ReplayFast.packedGroup 6 0x149c70e441f8c861a3c29593810f122e1c3ec85d9170a181420f8b80894f29b421284a709c617645c286050c861a3ca9293de89c7129c5c385e1243215bc3f98d670c861a3c1ec838b2a3e1fa2253c60114da235410782a907b24f9c2d0933f094e43c45c386471fb255e441d84930c062d949df8a4a894f29b41078b6f056a3cdc2358b65170e55bc2ec86770cf22e04b8084a72cc111ae323847e850f2e241438b870c8e199c3f887f30e5e11ac0088b7b04121374aaf89ec89bb08249068b650c860d0498482db05aa2dfc07f82bf02b64dc491e833a88d707e44f6810305b608249ca972e850f29b4347828708d6137487889ed020625c226ed0f12a4911ae536828708d62e245b78313055e2c7c5c2860521b2242c846446b8c861a3c3528b6f1702075c91887590f1207e4a92428797122dec536820f0552190c3478b81093a149c4d791430d7a09641438618884b137463d86a10ca2109463c86670fde1fe489b87b918de31ec29a84ed2ada57cc81686032b5631da212c6a109ba12ec2358b83084a30441038c7b128a1a3c4a391bd18de13a42ef85351c76564462882230f5a286c72b84e303851376633853f09ba31e463d864708d62e0c33387ef226e1fcc2128c11040e1a84abd86030c0a31dc006865f2612314400185ff2f2d13762358b83084a304463d831118de14c4555821d29e6408a163c2c70d4111ae2358c7b16fa31ba235c425182211ac16e870518f2081c34784dd17a20cfc28f8737116248ac349451f8ea22c9226ecb2508d6286c63d9007269a204a235cc6f18f611ac5e8834f164a0b043e98c7a88d7109460882dd0e0a31e435286f918a2511c293846b094f13bc350446b840e1a3c8fe4425964a109463d8b83069a0b046028aaa884b31bc10383710d1e129c1648425100e11ac3d484dd03aa286c2b284e718ce050c91b86a089bb081c34787890eb248c45554425859231bc4a285210a52149c6338a1b18a215940ad936109764c741a086f9298e4d9c212833b04064f92253cc6f18f62f44155846fa05e1a82235c3470d1e2c9469483f8878b0b04a4992a51d02462423e81a9117507d60948f708197195c30284dc80c301845a980cb0ae22d4452f847316ad032e0658b1300c22d4c36a8b570c9e181472085592bc647841a3964b15de1f5c4f191370aca51b2065ca5f16460aa40308b5308de2d540fa80cb253a17f4776809d20be0f14188867d15de5d84115806d1b5a36dcbac9062878b07d4065929d1dda17f403083c504725d821e2c00703ea032c94e85fd00c2027482f8b5308d63c220fac06116a611bc5aa821d227617f4a0381f5078a5d64253800704562bbcba88946894f0f14bac8061043a44eca038b5308de2d541888aef0456129c2cb8c58878b0aa40308b5308de2d541e2831115de08ac0368dac878b018410e913b280e0aa45a9846f16aa0f1438d8aee878b251c2cb974e81970184154846f16aa147c80c83c50bbe032cbb0451f80c211bc5aa97590a7614dc28f89468a6f5d640308f3f0a6d14ee0308b5308de2d541888aef1e7e08ac0368d968a6f0184b8b851f8bbe17f42d0905f2ea636721e2c2a900c22d4c2378b551fe608ac57780cb86224022030cb230a76018428f857716a21b54589846f16aa297c15a929d043a0f149629009019619e412b85370e261a642ad453b80c2147c5898b570aee11bc5aa865b0c061b54af187d70fc644dc3b0949315de48bc03182c92b860ad494e821d0a7e442480b43c58daa0ad494e821d203101862378b550bb2196c45b85fd2b1215dc17d8eed1e5e5a6c99f96092752018474c83d90789147e2378b550a760c4428f453b88de2d5452f86a5163e4a7410e8b2300da367229bca5f16a24a7412b87130f82593493a8b308a3f11bc5aa8a5f0d4a196c59e851f0cfe176494e821d15262c8a28fcaef167a045c52f846f16aa0aa433e81ad253a0874790901924b2048a0d6c67d0cb617f4ac481ac8a07196c2ec941b0b3d13761a68e40894f01b46dd447f8cce1fc43fb87230d7a11e689293a32bc511be2378b530c922d5c302897b14bd11d623a846f88f22d442378aef005a19345898b57069a5742237c4790cc62d44237806e88f32d5c23c864708fe197c2fe809d0412297c154923312f61296113914888ff2bbc23c8b570c8e02741048a5f188e0aa44bd87f10c061c8cb1d80b488f311e41ec8b3088f32d5c323843308f202d43018b232b5e4dd223cc6a9002111d65a9951929cd11be5aa858108de11d45a9865f0aee2d5c4848755012911d65a88b55253a539a0c4c4bb271e342436f818911d911be5aa83a908de2d4c5ab9109290d11be5a388b70cbe15dc5ab921927021fbcad49533226e125c802863b167a55ec301939b229656bca32446b87d62cf20bcc0bb086105de321880682eb05dc10c82ab04ee190c0bc82db02ea05ecb1541798e6e1cbc349875902f23a920bbc2190c861c943958727233a1d7416d82d51d4a189c0bb869287174d3caa5938e86df0aa41558aa086cf29041788ede86a709844f743279ada4bea16cc2a9041e4764abe4295842a0b620aac7870c4a1c4209dced50cfa3bba031c2e100c62fe409d820928ae004209dc06317f22f3c544829502762fdc15486490cca1fdc38b96368277018c5fc82950cd61fc43978b0100c6) (q (ReplayFast.packedGroup 6 0x13bc7a7921b1dad1d9e22b84a88ecb46f45d187670b020a1c27986f7237a2e8c2c0828707d64bfc3b24767a37a2eec37b91bd0dde39b453e4765aeca43022eac5d52bf11d8e3528fb88eab41946d884110816417237bc6a50d0618cc37b84cc852b0b0414a46f78dee1a9434392ff237a473c2ef85970eaa2ec456a876518e11d56352868725fe177c3ba85810d4a4bfc8e786f70c861bbc3418633237a1d8c347828706520b0415491a5094e1d523b1c6a50d0e165c37b86430d0618cc97f91bd0ece13ac3b18ae3041e40823b3cb9f158a1d96160820f05b2407420590208ec71a2425084eb0a6a564482d87558a52453c95c8a288ea31a945e686868e7f0aa4b6c4703a37a5aba37bc6f725fe2d840308703166a149c59384a909d6126438dcd2320b51c0e03086f725fe2d848de8af30d4a1a0c31992b9164e2d64275864121e2279c29488e91c320cfc58246f7a5fe2d02378c4b70d891bbe352868301fe254a374c4ef19411b7e97e917c8da719049c34573a372018a2b1c52f1479112e2b191fd039a13a40cf84d50106112a283d55907e2141c2b946cd8da6351c366812b1e051b667a081291b991b4e7588d4d04a2093c75646cd9a8e3ea2365c0af1a861b62364c25120391b1eb888fb689db0aa4194433d84562e3a172cd95067a3c42162c06d1595092e1609623069a50f412582e485332e045c784a909362e0453a806d173613cc70041ad843a36720b9d20d00c5051629a8689028a05cc277959082e707440b98145086612bc24e816d1a8234320b9c1450866127429a84a91a4d051616281ad0bfe14a418f85350ca20a640b98577000a196c0a2864109da3382351c71106510516162829902e6196c0d680050aee17fc0a28529063e109425084eb087613b63018999273617cc74f917d1a66503a0b9c6cd02e6051429486890f4a5bac4108ccc853306b40b6842909c63cf431b93791ae6459c14c44e38aee0f12162c1ad02e6051436583230aee0f1436686cb0a521a243d296eb1042333a0b9c1450a52434c3168424828b06b4271834b069e1804365852902da14d40a284a10c5a13ac21d855f0c061ecc39787430f4a208427686a30ae250942fa927d0b1614fc12c8ba916964d4c18891b902e643341628e708d470c8c300831f284a49f45d5916d0aaf197c8e244ed8c0613b4a128c3489db180ca12858b186505160d684e306960d3c365816d063e14d43288557102657cc34f8603028a13b42c58c12828b180c3008571284a17d493e825922da1a8c0a288210f561d2c9a98b2928be2c9a351cb7f18d623f46344557835a1cbc3e587a5104206b429a86512aba1ec489b869f0c06509459044e38d921a8a0d6c55709c606b22abc5290aae138c363455782da14a434486d3163a155c36ac71108491b4e29485350d121284275855f0f665bac59986e9156d1b1e60f8c090c8212841d7c4eb20b506b6369852902da1b1c0d68c09094213ac1d741ad8d8e196c2ec86a511fa22640d6867e8da71b4c36589690a5205b418f85350d8e315489184eb1942157c1a787b3172a1e9432f88211d16324a369c6cb0a521a2464f96eb0d9b1eccaae46cb8a5254ba363c6cb0d8e314caf986c9977e2062363c6cb0a521b1c18f85350ca21a2439f84a10c5a13ac65089650646157c1a787b317265bac32e8e8b19391b1e3658a230d921b1a365ca290c5a284a364c535028a20849d387a50c0a1ecc62984a109d6157a363cc910c5a3132362c4ef282910e621c81852a1d130e32784a12b0d06362b884c30bb20632357c64d26fd1ab615791788d574674a68403d807a1352354c571101919968ce87f31d0a0b5229bc537129d140e2b785028caf466400846558a4e1c42324c7c1042a23ca317c04f0602042ca90858d2d050f1625d81c285631a243c488130eb21fa439e834d18c60ddc15883c48c5b128432894dc8c4b15c49a4461983ae0c5a304d42f241910e60db8438829b19540a64279adfe09e2287c5fd0a1d179636e883e8b7f03e49e245ad8c622ed21b9c0f506e516ae06d94488b0715ec8a840058c1a00122b9c68b0c5d15b62bb85e48ab7040c294817c8ab318b4b2343298ab2156c5488343012a0ca44588aa286532abc2ac855b15220d0c04a86a50d422aa42778a5706522a04321852711d238641888a6c8ab72aa41948a810d42075c18b8aae8653295c1948a6d05821a843218559012a1a3c55484ef155e5d8c00b88bf15221a9437c959115450ca6350809505062a441948347155e2a945544329812a0a0c54882c90ab215942738aa702861a841948aa88ab315643218a568ab32aa42ab8a911386075455786a12ec61944294868f0d26158c67087611c21155e52b8aaf1386025455486a1020655742ab87b314da1cbc14191b91501155e4018aa88a7702d41c5c259224902561c58aad012a082400894e90849025652b8aad012a2a44470842508d62aba04ac38b155a0254104853b1502295c41d8aae8a772ab41c58a57012a0824006961714d90e2e52b8aad287610945548aaf270214841ec8aa723be08241c54537a2761bda28fc2ab182913b66398c8117aa287c60a84e383aa0c5a26ec3410669129e24e8b96883f0d0c42b42879712109414384a716f6107c4f684e3170e004490c87f10fe61cbc26e44e38c8617645c28b81093a) (ReplayFast.packedGroup 6 0x6bc03084ef00be0e54884975484a303040d781f300c213bc02f91bd04a2486c24a87d52332159c1ca974d04823ff22b3c4ef1dfe256c57881d12621094606081af03e60184277805f237a159c013966309aa0e548c0917d07b24424680821d1c0e094481c45678242048c017933f016e4424120906c8a0f252c73343b592b62bc4401951a83e743c40f98495076a39a40269198876b43c40f98495237a486cb31805f0ffe0e6c1078efe8737017c06081af237a0e54ba69181048245f426d4281a2da454c2304231814e491a0f9c4cf237a06bcb0088b10722009a082c1171e5235da02fc0c10d0e041406086a5237a07cc765805f14a2040c2b383ad14f20ca436c941080bf46f40d780c100be04140f98ecb0d4a045c74a8103004e0e541c88f41046238fc1cd94ee846302141358a5925623c7a0f9c6a5237a06bc06081052436017c24a83010faa07cc11881171e3e0a044d38f0a85030e548f38e3f04d63d02118c1af237a017c35280c1020a486c24a83010faa07cc14094630722479c728808524ea29ba0f9c0ff075a466419483fb27ba07cc5378e7914f107ce08b8645131238fa082c05f01821a948de89bd022e041407f921b092a1f5478f895b075a273c3228328820b06bc02f89bb0c8646f44de82c1018246fc4e486e9020a04044e581170cb220b441595eb0a0e0fc43d083b50d821bb4174828903e600548ed82310b4a169c43383288dd326f408b96af1d29017e060805f0d0f13cc194410d9af604e4787405f8d4a28548de96af21e2017c0868ab714b2087410c8f1e80bf46f4b57810d0dee124c10e8f1f00be0d1c060929d0a4e1ba413d405f821a1a1c02f86f721e24caa37bc21d1e3e3db424e929c821b08748de80c1022e0434343828128c51a1e0d790f1018246f41ca81dd2496073410e86871e3e3d041358e3f031e4f4c26a4687843a1b4c08b95db14de0a04689962e8acf087474a8eb9022e0a021e8c3430d4a4a62060c3d121e2030419483d10d4a453c2b385fd1585159e0608ab1237a29c452d83cd114e536a1e8c5670d0e4ae41ec86010c6e0f42343c0c10d4a159c1d68ac514b646f453889c7020621f439983290d7a2ac41128ac88acf030452d89c702062b0ca4780c114b646f4538810307964d3c55f868b294d079e27c84a10acd04ae4a591f081831a8403680c10dee079c34386a50cb619fc2ec91bd043a08546d38d4b1d9604ac6b146f781821a1c352865b0cfe1a842ec91bd0dee2e720f3c6870eda079c027810b0cb64b823b6c1e70d0e1a9432d867f0bb21ffc18086a10ede01b43b6476f841e03023b6cda71b42100c2068da322a63692060c6870d4a196c33f86a10bb2079c0d791bd167e01b43b6921b0ffe03046c182a9072a366a3b6c76d0d4206bc03691bd1d96009c1ca82a91aa11db68de81af0d0e1a9432d867f0bb203fc765876d043a0a523b6c1e701fe46f44a58ecb01fe06bc8df91bd15d6009c1c283911aaa2d141a78afd249e0ce4a6296a2816302c43b68db7025e35923b6c2510eda3ff41ca8f288edb04c409c8f01072a3c8a3b5c39124e90a56013839505291d960988f13049e3c5a0ffd12b03fe0a7492747518b2a177a36cc3fb239e5022343c6a10ea2079c8de806d0d0e1d9411580ff237a1dac89582451e363cfc01781210eda1b646e082651b4d1db607f812b1a9e3ea41328d628ed736dc09a812b1b0a492c6b2476595d6040c4f84755ae9a009a343c687035e1a8403691bd0ea22bac1158f33167e0aa4b8085fd072e36b2343c6a100da1a1a3a8c6a1168246f43a846cd8b32087214ac6cd1ff9079e0f386a5237a1a8414a867f0cb61d5214ad0f105291d8e10780c1167d0a560f391bd0ec6176425486a1068646f40a8806d0eca01846588c85079a126c7008d7502560a545cd476589f2128470047638d421d565a08751973e1bde03686ef85820b621d8c3b1239e43ea0f3c6ef06861a942d286330cfe177c94c86a1237a079c036820f0dee08aca4095648def190c5c58b9b05520b6429386272ce51bbe26786a103ce01b407f8687841e0b6c39987172c7d136614e963289871a24a0b441fab4a0b9a0f3c1e7168a1a9433f8635237a2bac11585a50c0a3afc1a3834f15fa493c27388cd2256054c8389265221241ba0f3c1af237a2bac11585a503ce44ac0ff829d168a493cb5a882683cf46f4575822b0b4a177c350841f0b261d548c58db4835f130c37b91bd035e2bdc3028a5103ce510440b86bd2bf1079e26191bd15d61bdc57383eb14a24bfc0f394c92ede01b426c41afa37a1a9497f86830c6a1bbc37b84c30d0e19145a28a5b1d7e06bc1a3834f2256493c57e4645822e1912343cb2b06523afc0d78347069e44ac9278afa8c8b0fac27989291eca486c77344c38d0e1a9497f8763239e130c16087650dee1bbc341864510fa1ccc39686bd0e7255dc2499499100a0ca2343d2ff0ec6473c37b87650c0a1a84a4c84930d0e4fbc399468789861bbc43e44c38ea2160435287630eca1bdc3418633237a130c143862d175e4ae414c44c38d4a0f2c37b8687237a1a845cd84a1098601ac2968531173a2e642c9914f15791d963b287630dee1bbc97f91bd239e1dac3b69793196d1db68de86ef0eca1d8c3b584a109f2432c76b97830ece486c116922110ad1dae3508c75022e)))) (q (q (ReplayFast.packedGroup 6 0xa0c19f86a507de2394434869b12e6045c21f83d1109d10fe03a807702b64c742f58ef887df063419f86a510d21a6c14187210a4e17fc1f7418d80be13a4352818d00c6226c48b86430d1223fc29a87ad10720d0c34d87210a4e43c447c415d897643c42ff84290ee24de4476815d2c25063603a8077031a01841ae91a6831b1a940c688c9115222b48a7814510610636352915f05861d143a3919d0f761e2c8dc934b01fe4e3c1e5957d065221dc43d887321e2063427188930c5a0514523441582fe105403980771cc217bc21f441580f201cc73e405580aa216c461888d00ea01cc03b820f0f4623acac791a712210156461899f0a5226e4344807500e6190c34988070e021cac3c6818100aa0f2c03c807300ee1ca44d5844907b2259a1f7c07900ee235c4aa89350952128408b8f6b0bd63cd21e8c7210bfe49421aec20f11050846331806e831314d43238fc681670f4420a835d04221364006943b08ea02cc1e583ef0a4206245a740b386ba50ec46580b30b862d842908b4f09764d9c71d906109d219ac3f887c10b0a15a424b913289b350ec20a8061163656bc0eb866b2c4a1fea108c415042250ec4f543d187a250eca0f43d18fee1af43f883d1082a50ecad98b3928fa45e458482ab07522c6a20ac4151416105490c87f10f82136425d83a903124da438f44d9882a00b4aa884d924321fc4006898089b3191c344882f09b21054016955108ea003490c87ef226e1fdc35e85211b3e125c2ff94891696197c80284b52b6213ec59d92910f3e180c1f191c489b34fdc0da441589b2144caa8854b082a01844508521036a2c422a5d5510a26191c344961b105d144e32386670ff61d843fb86bd0d1220bcaa8964500c1136626c86470d120844aa89219105e1fbc89b89d900c2275c2a7854b1bd1141e1e5818889b3191c344821109b2554490c87f70ff61af43b089d900c2591441744d9aaa2018427d802109a2198cafe95a90bfe51e2268c341097611dea54815b034647a49e643d1a87601821dac58100dd0846a1d83d104220ed42e183cb08ed0fbe9c083ef169e1a2c3e7447784120ed40b6820d00c20fbc52e868b227e296a1f7c4bb269e13a433587f90f7249821e8d43b07de0ed6294806087373b3479d81291b89006600c914080cf3f2c253406580ce019419442f78ae601820a3c04f2a42051c2149442853301fc04080ad015e210a14ac3b72a4109464c58c8083e70bdc75341af8bea3a442fc410d85aa0182085d69928460ca2082c0351f02042a060c06113c607444ec40b19eea3f240864091aca63ebc661405f83e60e6c05884d5018202440d78395076a46f41a181510a0e46f40d7805f073602c41a18151076a03049a7853f0b4e083c1ca829920da1d946d440c1852a1a941cd80b1269e0ed48de81af01820d0c0a881f300be041425484770a7e3bfc10a83d1084a094414544778a7e12a403091092b6a56fc88a410587360d0c14a86a5076a46f4060815100be1364082429581620ed404e40b187361a9405882950b26453a14ad1bd01620a5436e86a503e6252c1cd8343257a091412090450b6a02ec3a9949127fa17ea14ac1af076a0e6c8de80c1068605440f9805f0d4a11dc1d684d1072a136c1db9521052913461cd84770d4a0eb41da91bd01820d0c0a8805f020b041477f447781620e6c3528775229d0416578929d09de0412058c1f30d4a19fc32d80b1086312a41d840b1a37a06bc02f81f307360ed4352867f0cb63bb41a18151257a10941229047072a3bfc7d6821501622c9c1158ae6876b0e6c1a186a5043a0ed426685990d350ed610e839b0d4a18cc33f8595229d0a660f984a9073646f4060834302a2017c33484f32346182c250829887370e6c1da926307360ed435295810642133a1dac6a51eba0e6c0d78673076a163c2189683249910c61da839b0b1e165435281f3237a550c1d68513157a1344b008027230210c441243b587361ffc26a439b88ee135423b809d073603048de921b00be144c55e85671dfe0ed410a80ff03e6288c9f68b7720da13bcaeb829887a30eb45bb842509e641b21dac05f01821a948de83d1075a0ed21cdc495060246f490d839a8acf03048de8061221213bc7b9811713aa07442d38fe68ac7291429a856288ef46f435281f308ee159c32c8ecb0c8919660f981af08ee0c04a9085fd072d191602f8295035d159e79f9225075a4af223bc1af03e61a948de870308ee159c3398645075a18bc95e8755048119168de84df048e13243aa45678d4a46f433f95810cb6091424a84ce84a3094432d85c10cfd11de381805f018246f423b924b23024afc26d45138a2612ec29f45138a2603048de899103e6017c35284cd23da133c085853f0a3a122499f8567136a4afc26d83ad2e01159e92c8fa48a27144c5b343e7a5de0cda1e8c4d9092a0912128c24701760f9a0f9c1af237a09444c886a503e61dac01341f384a214fc0f9860107a2535c37d41f38d4a07cc37c864483e7087406091bd04a226440f9806100be0c0424a839b0acd19160f98061237a09444c8821d018207cc277805f237a191477f8af104f6084408b8d3f160519160d7805f237a0e548f385071ff9094612890f11579094606081f300c213bc12883d1043a46f41a1815100be169c77f8af1022e44247b945a78182) (q (ReplayFast.packedGroup 6 0x14ea1f7c5270fd21aac0c643dda9420c8a1e8d2990bbd0d7632184a106b90f1e107873e86bb0aa49aa435b963e1a544a7430983a2073c61742ef87ba427a13acdf90cfa37f2138c06d082e19243bb425584b232b20d6cc6d04e206b466b866b0fe20954668870f169d095612a8ad1035a335c138866b0fe21cbcab28b4e84ab06b466b82552e5e2d3c5d681ad19ae09c433587f10e5e08249068bf3001a2b440d68cd704e219ac3fb8717041201b413a825684ab2eb45a78ad100da197c0d68cd704e219ac3fb87170fe21cbc177820904ae483412a8bf3044e0abc61b835b067e43aa177c56f035a203466b41ad835a2b44036830905de23f41e38b4e835b2b440368cd106ba3344568806d169e08540d68b4f15a201b418883c78dde2eb21aecc3704ce2d3a184cad100da0bbc5a7830905062fcc1aac2c305b10c2666a8ad111462eb2177cc3715a20abc0368271056a0a5e1aa8dcc84eb0abc61b4273802255a4a1a880c84e313cc657415f83aa057a134c8db0d9e09a4804426d9b7637f42d48e0e821b0184b3d810c84bb120cbd641c38686054c14b819903361be49e141a583a2342c468418d893a02741e5896f03424fc2070c5ff0852056425d80e12efa070a0c0d4fb0fd105fe15f84dc82bf5b94b1441378aee0462097c2a90d75044e59b808513d10226172812f027235f203cc38503c501ce27086a080ab1a6422e85108003000402a87f100e501de024870b034a036c99940758bfe108c12e85f280ab1c8c9c5800100aa01ce33380010c8e192c4bf405580aa01e403a8001005a1fc43a1872300e601dc8af827304ea0aa41048089026e05fc214888510d65cbc19f94d302be00142a3811282ff1c8c03b807304ea0824000802d0efa00444b0934b132d04de00086a9130d022600087f10c7e1a2c3c48521132e15c4406800080eb000401687f1117221842b887230002359c03a407980aa1fc4391807300ee01e4044886080f31fc4006874322be1c8c435820f00eb01cc03b827080ab227c039807700aa1fc439184d904e9015600086670c962482000c055000201e403a8103113d01d603c8055124a000403a80730a52060437e872700aa01e4437807300ee0226154827280f30004039807705564d64393875d277501c63a0922e8003000402a883d109e01cc03b884126b21cac3f1959a800300044618001133e01c44c685210d16015449586431ff101c6000807500ee230c0388911234e083c44640718002230c3218055125601c4475899f29a615944b389b9068e149c34494ff111901c600088c300020154495807300ee0fbc0c687328003015400083f100e226944728061069a0b04602888280e30fc4271800100e21e3c03c407191be22cc03882c1180a21fa03cc07300ee148403c80891192190c81340798a4201d403c88ef0892225a044c34d00ea01e478e92172dc101c646f834d13250006136800104c20b2432e807101124f940188af881130224000865d04da0d040bf819d026e0cc4a7e823b0aee312a0bfc26d01120004164865d09c60fc41a08077011a012c02484d5013a56b49568331061219ec34d87210d2257c44ab8983253a25741579144826f09b404480010cba0d040cf819d03560cc411d80998cba312a044c26d00020984164865d00e2323c0849212800309b4164865d09c60d0403980770676530c19a835d05de0bc400080990b7a397471a8e45025e397c33d867d0df257748ac93ff08290006136834105920cd4271835d00e201cc03b8089227608742fe8571016a4b640d7848b0df20d8433d808b1cbe34e409b8000811309b41a082c9066a138c1ae82ef0676055c32e807101124a5cbd1408984da0d04164833509c60d7417882ef2986545419d807300ee02240008e35025234e2044c65d00e201e403b8185011a012c044809d017a121c0bf83c71d923ec40998dbe878f456424583c712ae1c8434d867b004d0f1e03b929d1b323e6c0998eb486bb0b241a0833b0cba01e4039807720f639641e38d31030a41fc1e8900106ba02340258621013a11d4a8c899686bb01dc800807920f601cc72c844308ea0d7403043d180ee01e483d80731cb201242218475134a0f444c144e384da01c426843f184da2494271892329a62474293889f0c8624c41f8934a89c7138c49245138a421a2c0bb44e3913e1484345807500f224c4224c1770f523c72136c4e300ea01dc1368449271a0d2c3a1875906ea0a9c8d98882889301d403b844884db018c0398077113621ac0eb82a7041e09b491844e391e201d403b889f234e1366107886e88eb240483e444991925084449444388a2444221fc34b00c50fc63c589ae87a314e44b9418d8e4e4d6202ac055031a0f444dc8055031a0f44461898d00ea01e478e87a70f5646743a5915f1222003447583efaaca22321e8c3d107de1484390807900ea0fc48948f1d12fd0fc603a87ab0e021d2c2ad915f0d4a0fc447f93f9108d0fc6352807907e210fc46793f9106910fe3528283229e20e21f7c05f09d201e4456844311490f464b688b30d4a01d41e8890322be1d2437f855b10960d0c45889570e42453a1e8c8b30d4a0a0c46f88031096453c37c959c831b01544cf898312e601d403c8061031a0a0c031915f0e921ea496389a4831b2394441806100e61e8a02ac055031a) (ReplayFast.packedGroup 6 0x10dc21e8e49202237b480641eb865207ac128c5fd084907ae2ff81eb0c86021c34782a91bae096438787130fb25aa411387112bf2180c128847325ee5a7a128c68f18ae129c63a41eb810e1a6445885fd0552081c58e868f026f129c03040d1810a1e8a063d5bf00c1021e04380c70e0a28ec3fb86bd084a04dc1d483290bc64ecc59580d1164e197c4f2817fabf2180c15c413780de031e0438a3b0fee1af43f887230d52082419480c5abf24e8cae54095841e0952043c0871651000632186c30001021e0438c55026e3054321868f012a073475287590f12149c6394095818a03fc09b851f012a031c50f8137182a190c34781eb0d2621349d791430e6e2f541a3825902fe0b520f5c08718aa031c50f8137182a148c635893d17aa25e464040c5826e147c0438c55018e287c34795cf1b660b6c29187330e5e31ac393875904de07aca8e8259068e4eb204ac20f0129021e0628137010d03160638a1f04a22f54a698137018e287c1288bd50c02320460a894d03f20f649f385a106da0824b118b870bc20c74062425184a23202192c5e103f1094609b8c1506961922063c0c7026e305418f951d104505663218158818f2f541928b87059204dc60a868f02ea109419480c70a4a206c63595e3097626dc12840c7826e3054155868f018d0c9609b8c1528e6320209bcb2907de2f5419281370836109209bc571064a0fbc5ea8b29026e3a2490f413787de2f5409b8a1f1652315419496a7252a0f1a192c137143e14942958c6b18aa343c09b8a1f0a4a31ac25d852b18aa2ca41f78bd50586109419288ab0646197c2bb85ff1ead0fbe09b8a1f07de14a463943ef96521a3c9c2872707de192c5c343ef9652249c12c8cad06510566744818c826f0564212813717aa31cc59486430d1e00345c383ef18aa149c0c043ef826e2f540068b8702b210946398b2929a631ac13ec64329b6467413e4159826e2f546398b290c861a3c0068b8705820fbc62a94d318d6148413e91a5233a191209bc329165231cc4a696a70ace1ccc29085270e4e31ac62a84bb195a05649b38259026e181a325c0c90129192684c80948c8b5c9ca6c46278e5e5cac19445618bfa15c4331972f0bc2158203fc07f01024c1a311c2cf25e5188634595f48bdf13fc25491232386432a134c8db04d2392c73145eb9de607d60fa8e048b87444c88e85051f2d158e94e8172893f11ac2f0447d8cc623d21dac85321cd0dde1898b1e86eb158c522849f14690a1e440884482e705cc03041a9850e2b9a066d493254a11f41a682c10ec21cdc360837506ee53648c480cd03520ed21b4c369168116f638787070b090da62de8cb906d230a466086890e1e16143ac87d92c8a32ca2decac51682083c3508369185211a6153806d04ae1c4c38c87230fc611e2033c0672c5d0da656286a100da0da416c8b4086d32d041b482c105862e7c1418be486d32d041b48cb908d20c8c1b48cb9005a28ec3f8872f0b790da61918369168116f6906800d17c911a610a8ac486f70b043269617041200449ad83b286d301dcb97427d8d164c020b8c6790cf63822068c6050ad60b7451d8171290e11a4a7383690fee09f43e686bd24022144abb846d01a20dea2d3c34113b9161610c87088ae715bc62d85ce8acf083c42642b787ae0ada2b0c2fb247515761a0815b0b8e222a235c0c30ade01dc40640c38ade203451d87f70d7a15742b0860107b20ad40618b2b16360dbc2b3912c81870f641048601018611ac15a861b1616159e24990948ac315742b7880d041228ec3fb86bd0ac211ac5878b0b161a13c424d95f714a9158668e8b1a8abb56bc030856f101a197c51d87f10c7e515400691950f12148452e97251641156e51d87f10c7e1e249c0868b0359152e29c925e89c31804b6240778412199439287db08f2082412a913b0bfa0824158854b24760144a8388552be201dc1a1834109c1152e10486650fb602d4301861525b2156c249854a8ab710a42a7d7770651152e05a85710bfa198c0d7854b07b24d242dc96e70651152e2b885fd035e14ee33185118ae2138e2f0934889c32a8441d8a7e84ab188c33286030e4a0952158cc0b0c3a189c8f9400180020ac2088c00102211376000870c88eb000435943b5800222ea1bdc0010ab9027e000809e853f000436d401580020052087c0010dc10316062810f165107ae1ba8c14821f197c0068329056a13b4107900908ea176460a810f0c0607ac10791251dba1c941a3871509b9043e1ab908f068e0a7c7fb40c5801a0b241da8425136e0314595837b13b64e042958525163a343c59040c5876a1094006868f065211d415a84ed09c2305c311820f18164024332810f0b2e1c943ad87db210615844a1912d08e20312270d2190fe21fdc391871709c20d1c1b4860304ab095405a44e18cbe13767fb82272d510dee1a08d3b16562c2c90c864705561fecabc87610c060dec1ba80b508fe07341a38261041244f45188010876b198c00683b489b3085419444878c82556a23ac2b509da4232224c3db225d110e95f80b9023d105e7d58d86882b105465d85710556190c3f587270d421f74b398603191202d412c93372249105632186930ec23a940e687eb0e4e0aac0ba8219146621346d9827717ce03fc04190f287e3149c24e93e90fd6063430187270412))) (q (ReplayFast.packedGroup 6 0x79e0598b48828b11ac8cb4141827a14fc039831102820dd44e4806d1bb9050609e828300e605140a08acb00c6074603683548283040c0e881e70f661ed439786eb237205045434145827a0a0c4f08aff00c22cec0a281ac82bb05740d641a981fe21d20aecb4d1c5a04f45219383233a2b3cb53800d17e104f609e815d169a2eac1608acf00e6060603682d882f7079c039415d82ba06b403986470d1205ec1bd885f174a13dca93417b80c254ccab3415d84b62e9c5a48a39020645ea09fc62d035904f609f813d035904fe0398b3b1732329c516889d03a2040c39a86bf02822afa09ec07300be13a40ae813d13c22bb40e8955d022e1ed4375813f00da297209ec15d0d1204f408189f31c2e27ec19f89c9019222c4511413d80e6017c274817b13e6045c43e87350d7e04f403689c882f71a24294955d27a21eca0aec07300be13a40308a37174a040c44e81170e6a1afc162813c826f01b4b458aca823315fc0178261059e188c08c94be821b15dc00289990ba24e6a072c94b294102fe2068072810f1314796407381ca01cc0868b0b0d42075c05f8317010e2bea05fc0731655021e0398087026e4fe408687df01ca56d419486a1161614d471240878d42039403980bf021a2c2c043865d0d2e2cac328853503ae0c5c57d815d0cf608ec1a38a0c82bb02fc03980e516561a840868b0b03ae0c5c57d82c92b6a14d434b8329055e05747da85ed214505766b695e109fa3f9a086c0bf00e6039409b80870d4a0a0c0f58b2a80e701cc08680bf010e0604609828317a60b0c35086a501ca04dc8a78a1d02060b5c63f8bbf0e6904360c0810d084a06a4072868f02ba092c0ae83290302039408684250d1e1c4432a852918120384501415d810e0ca40c0810d084a02fc09b868f0d4a0a0c8a78711143205740bd424ba9063032086c087017e197409b88fd129e17642b7855312360144b6a93f328524acc08641818496039419482af03021d64ae9418180e606045e980e50c861a3cb728789143a5a7ca6994708497039432180bf026e021c34783290496253c2ec856f0aa601449ca96d5055e44ccae987590f12149ca5b424b83520ca4072868f084a081e157930b0e221d643ec97230c3506a609b80870412253c12841818652060410480e500e604dc0438215055e10944a7846f18fd0606194920d0e5e1d6407282af2ba5039604380bf00c225040398c710cba04dc34780e5084a154c4a7856f07b20f7c1eb8209189e44cc9f98c650a4621346d9806301fe53f4086c5912c1503961948087017e01840728c0f00e631c432e8137042a0abc98587130fb2094c252962c81cb021c05f8061128201cc63881370d1e1a9414183290e2215dc8a792f502f61dc450c40bf810e081c09b80bf0a6e109205fc087017e0ca407282150b021a9409b86a10302453c0d48c7517020434170872d069e4ec20d4c1a9171227b45b286092ab906a64018117144234fc4fc4181810e02fc09b94d681cb02fc04381371656018457386a11c2e535c57d40bf840e02fc60780e5030210945018529182e1a8429a864116de194c043865b026e338430185cd2941060609b80870a6e081a072c0bf1236303c10380870cb604dc58580e5084a154c4a785d90ade0bec1eb81f904123024293884d17864f94953941a81cb02fc585864316de303c60b80e517860b1c23d8c0c81cb02fc5858b6f1236303c2688c0d0a42190c3478180817f02fc5958b89058231d434780e51442092c0d494d9106e1cbc2908759035a46cc1a393cf22ad06a605f8b2b0352094626c8424849702fc5958c75035210943478c570a4e1a8a0d4c0bf17120b0463a8207026e021c347894f0bb215bc10488370a4e4d2462b40e58c861a3c0af40bf8352021c05f80610582081c09b86a104a21cbc12594d901ca1092128c34d0e761bb2125c1a9017e189c03040bf8352081c1948653069a021c32d868f2cee0abc90880bf0eb21d7430186bd049610942ec857284975bac2a6861a83532e0434781a90b7a2b9a103c07318e22e1463f81370d42092c1038e1704a1092e0398c7f18e21a8429a8087170a1a946098b2704960ca2128d3f917a5081e0398b27170a31c44018a1c83d7453c57d89db028a1a82039c073040e2caa039c0730d1e0ca436a80730d1e0fb2039c07303d6021c3528137229e28842948c7483d701cc60b8073165604dc194820f103657e430181eb0e661c9c7c78479084907ae40d820f054e0b6c0f5842508f21c9439387150eba1fd20bdd16f0a52285a039c605040e094409b808704aa535c103860500e62dbc164832909da57e410787d90fae17543919137195a09dc9e0825902f60d1c19a834114050956103807304aa0ca4302808708e657e4154820f03521f643ed87d70e5e1c5489b96a705aa5aa49e08bc3057e089c1a394ea84ab081c3028251865208ae40d95f8840f181435082072be60182103c8170d7a57e419441eb84ce04cc69740738652193c11586052bf21f6c3eb873d0f8644dca4285af288218ac03982e8826f17fc12881eb161604dc1578328826f094458e868f0bfa081c09b425184a207ac12a826f0bfe3022137c2ab043216040f580870e1e0ca410e82b5112a1d64133923102724b1212ac68f06521c4491a8581043a0ca40f582b509da4c2c3ec861b0882) (q (ReplayFast.packedGroup 6 0x30bc03981ad002e128461195850a7e1944275918f0c06005c54b85771622002432e807300da09c41e68c1b00064e6c8b6940f1bba19f47034017812a018404a815d002e2bb20bac3d707be4fca0aec15d012a2d240ba863b059605e404e9505043505e604a817505922bfc039815d169222d400483d5165e05e42ec8a5d16960abc9a287d7226e59d40d64179916a17f42b882fb07ae4fca0bac09500e605745a48175013a08242348a5c82eb02540ae8b490ae2002432e863d00e617f445a8371077a05d42ec859714ba2d2c82f84bf07b20f7c59d8035035e0fac0fe82b51ef505d604a815d169215c400485fd116a167432e863d099201cc2c8960b07b210c20aec09514ba0abc2c0837100e60ad410e932500da366a00bc1ad069a025459d9109002e13bc2ac414583d60abc7324095812a079c0bc817503ae06b400482c10ca60d340a28769002e08241138503195102560f3809502f205d40d686890c8600240ae85d9272a0fc45c641e782ea079c0d64179835a05d40bc81e78d1216f20bcc17503ae06b40bc82c1069a244c00b8757226e4f041b44179812a05d40eb81ad175218148f0417582ea02545d281ad02f2032c6634179835a05d40048cc50bb207c44d14175843206b406189a305562e944bc806306820b245658dd703d609643ac90730669057604a8ba6828b0b041a68730822b085410340cd89f201ca051c3af00e502560d680950146333456686050455028e04a82ab035a1a241b880c3056a2b3410e820f1e6e2fb41a082c900ee54c4002854916ee405a04ac073014606b406683472c3a02549ca8f9c819b028c0d682ab001219741b880c3056a42441a580cd068234ec16484e7066a3cbc776815704c24d42051c1ad001217640398095068e028c1a580cd80c6057454340a38012176432e80c3059217f42b882392396139a04ac2ab2c3a0d5c2508605198d01de10782a70c8624ea004c077001202540518a73152e193452e86af102a06b46ab80cd27b1028e004809500ee028c5b98c470fe21cbc03b95651621028e0d680090146025490c87f10fee1c8c35e811508f2083c5764115855e045400440a380ee01ba04ac00900ee028c03b806f00122c4404a8a96814701bc51d87f70d7a1fc439184790412051203bc0090166028c061800902ea01dc139417580e60024ad780612e4a297205ec5710bfa06bc8c281791bdd028e0518bed001a2e9c5668009035a191c33387f10e5e55945a440a396922b3400481ad041e20ea004c1ad0012324c66495451c5a26bc35e96f7159d01ae18a921c801300245f8817500d61a9a046c34105920d8419a84e704be054c05e406b80122fc4039800d19922eac5a684a1159e0aa4368956480130024667806b0c0215c42d0820900e633242508b4d159e0aa4368920c80d700241ec8cce8013079c0048bf110261f640d68689169a0864035920d0b0a1ccc2ff87c504a2161c30a861f0d3e1534664406b84b22d346eb8ace80131f644c780c3068205d434a80a3001201ac041808d08aa092c7139307279a13d42b6424b87960964b108b4c80d7002403581750d2a030c4c784630496341c129825f017a096c3534253835a05d434a80c3001201ac6838463049616044c782512bc6185c61a82a304b609e400980bd0c72176c30785f4849705d434a81ad0186094c13082510495094e3538341233607740ab900b033d01ae1e581ad0926455430a806b0c06000c1914009835a094c13082550c0618144cc8323000a0024249958b0c35096e1a081db291500260ba8695131e030ca2891c900120d841a392ef175630d4aa98b4c84ab05d434a898f01861854af18493186a51448e4845f011a109c21192ef0b4d094e0ba8695035a263c0618e2704a21854af18493186a51448e4845f011a108c47142518c0618141ee40a382ea1a5406183410fb206b4128801d00361c2cb2d808d0b8e014424980a302a6119430a91ef0c06181412f83dc84a305d434a80c306821f642c0898f1ade389c9e6833b02ae4e64301824babf22b3a0f3cb4d03d62b3a0bac6f90185057e24d8072827b195c8e083b2818704f40f3815f15960184ab280c3185e1cbc3ac8ccb2421057e0d6868902ea14a40f380c30496057c0648a9682bf190c344815e8497030c5888a5d221259da0f3c175027a030c5b98ba514e605ee9de875d0d7a566c039413d827a05d651b89c913c2030c503807302bb206cacd413d827a06b4061815d00c22c440ea8ea50ebe1ee40bd415d8d12030c32181e702ba2824511852902ea331430083d90aa6331c5ba881b10a90576344815c83cf30d40af8cc882bb190c3c487b30eb2030c1848ea502f630ba09eca3b0fe6030c31f81ad0d1204f40ae81e70fd228240ba8a3e82bb2784a1d8a38827b06b451d87fb0ec21fdc35e80c3027a281c51b96450ab504f609e81418d1228ec70d87f0827b160451d87f70d7a30bc5ba824a8187030c0a0815d035a1a2409e8a3b0fe638b4128820d041220ec0068bd906ca27ea128c14102ba04f41288571093e4d22128c13d001a030c0a0815d14761fc439782512c222fb2128c0c30282057499288e0818704f40a0815d147606b432386890fe638b44f08365165e094452e897b0c0618145a580c30bc6197c15c4251801a04f2125ccc708d633120f5c2152615) (ReplayFast.packedGroup 6 0x1a3409e96d114b506a60598a60827b06a4137813d14761fc43978663069a03fc18b834f05b60d5c1049456869f09bc0d4815d14761fc4397834d01fe04f418b846b0fe6198c31f8a530d1a0d942888a58869b09bc0ae846b035204f451d87f30cc618fc2f08875069a26ec5298a590d1a0d921a6c26f02ba28ec3f8872f035211acb9782090cc6178443a813d241a0d5c4df4317862e26ea0d4c15d04de0d3c0d486010cc60f64039846b297a178418e90ba83530d3c0d4826f14761fcc31f835714aa29641b2861d06990d5e09e820d041228ec3f8872f2abd06a6137813d02ba28ec3f8872f137606a4106820905aa18ac4e9846b138e01cc75d89ce835304f44dd826f02ba198c30083d900e6526c23589c709e208242f081a9287d0d3e006815c84df04f40ae80b314c22734108826f001a2a2a137ca3b0fe21cbc08191b882e70574331826e827b28ec3f8872f0166198c0308ad3069e0d5cae2806302e6082409e435781662b4c0308a3b0fe21cbc008820902e60b6c15880ff0aba57c21aad20d041204f4008434f81662b4c0ae806114761fc4397800d0ae235a4031434d8ae22034104847e866b4e3c0044329a63218f218bd1b9137d0c5628b800885d34d7c0044147a5c612ec1d581470af90b8e1e6807285b301cc7ad85ab11a50b1e93491f705c506060ba859080a30144966417da43e0ecc95c867d070d03865ad80e117fe0b0c039818115b90386070817d001103860708a490a4a33a41638c41001a2ee434482d916b5038665d82c71882038400484b7283a00345dc8ce9135a045c66d954109de1b149078493068e24fc24e8c9e82fb0ba4b7c8cdb058e3104674868914922d6c08195d72a922ee4aaa817c85d303841638c4081c30d0c4d684bb01c211dc5ff40e199b603841744309805e5582174cc9f0a4e2d6c630884c85c3190c40042d981922b72163c37100dd01c603896c0858b0854160c07300da36aa15cd0b9216614147c342a3891e396a145d14b21c62ae213cc86310e224dc4434273851601ca138c3bd2a41096e25e8579286d089695f919f099905660ac8c27161e096c54a821503d61c4c92f821d056a095c44a900900e64b1433e8413082212b480983f7201905665878c25185a0564502852900e61a24138415982b201cc11294d3184a0024a068521161e09c61ae8a94844b2c3c112820f152908965e2920d0e661c9c35e80c5152905666128c1904e21f645878273140a08941048c2d0d12190c293849d02b236cc5e280ff06821574ac2844a844b306412d8225185909ce6168c19161e190c34483890e560f1c54a42258bfa253c1b4822500e509c65878c250c86306429382710f1109be235832484b730ac137815d04b6198c23583251832057451d87f10e5e2c3c12d846b2e5e08249068bc506d21fcc31f8c2d125e4c241a38565001109c63448c2c84b7096c137cc2728762c3a12dca052b46096c29585251832343c004425b8cd61fcc9c48c2c84b30c4c8b4425596c60b0c603425385d63bf2125c4d32a524272115c6012551089e0d6830e840f18ec46093f283fb395c714952a835b47ac08f84bf09a505760d6815d035e0824ad18919095206bc10486631dd2031c68841f180e6508c85d81e789021b7a0d6c02d0cc60f6479785e107b23cbcbab81ac83a338c4240959282bb00b40ae81af0cc601cc25481d10b2e0c64b4d916d2e9107460ae802d0952198c0398f2f06320744469415d805a198c19283190cc600b41ec81f900e65d5c0ae41d1aeae5d920d7c6a9005906b6039831902bb13fc2a8413f8a960dba072c4f70556581a061d505255d00b6108802d0cc652ac2f184ff08f9025632e868080cf5d2403940178bfa17940724009812a005c0048c33027e30ba004c073002e025461784f90012057403383ad0d0a2a5c036817080cf057400485d900e6025400b8c2f0942019c5b980c31846045c0fc84a9035a1a5c33d81511e9906b604a815d0012019c1bb415d82ba025400b8073094230ba0aec095002e30c40d683cb02ba2c420d6c067002e02545b98c23022e08a454b807300da0c4c6b5415d802e025454b82152bf64a1204ac0c30686019c0a88095086601cc0d6853f035e2bb40308b3b2b62045c24c815c835f06bc0338ba5058201cc0c08aca835f06b434480950a4e06bc04a81ad00e612642938643075d06be0338b9901922afa0aec4a91edd04de4698072812b002435280c30686019c0a880950df22e346468c830952045ca05815d1ae9025604a800921e2030a04ac067171a2f646468c831c2e06b2033c0730012030c04a83430d4a251c18880670b4a04dc94c84a9229e164c2ca88d307f625241fe8033003e02ec05492690486024c88f8e6b1565019e0618009012a251c18886a500be13a41418343026e4a642ec8c9116962fbc321868d00ce331a09bc009012a0a0c039813716922fb40e88acc82bb5dfc0394137843a4c940048095062206b4039853f1b3a04dc811409580e6005c61784f902ba025400b8a9700e601b4619800918460fac0d7867d04ea005c54b807300da4edc8c583fd1ada3faa0d7cdf902f30fec8e796fc82bb005c6178017152e01cc03681ad2b0a14fc6ee413f80e604fc6114095802e002404a8c3100e62a5c2ec8b11272a12a47ce8c1d185e34b41ae4095802e))))) (q (q (q (ReplayFast.packedGroup 6 0x22e0568359011502ce206944e81170d0414c81c901f6066c2f880b301ae022c056840d09fe10c48e1911481670a6404983e703a64f32056c0b30102028405580ad015e151423840b386821a6c0e480b3085a11c423784912ef107261a0825f06760ce431c966e8167081c1a0862309fa17c477d93cd006a0cec0598d73039113f635380fb83b603ea103c207085e11ba20ac415075513ee1a08f8102b600b4237862323d210bc9f244f9828655640ad44bb89764322238c15b08e113de0768cec88e7057423981b489eb5804b40812089e7102480e44f182be0e1a276cdab206e102481844eb80da3672271d01d1b3a102480f40d5874e1a6c06a805689b338347558d8089a33f947ed84091b2509ae737908704d6407a260cef31da2184c77b44bba19a14147c544b980760c5221dc4ef087512b6b2f917509610b9601684ce811302241728f77025a382a253c1bd263d1296241931e881b103410f852f04dd128e290852306e912861c382a10d12161224fc53509de5b8a24dc02d062912663498761039f073c75243e5885211c2039c3e500e50fa61f4807288031004039447f894601ca203c40700e51016202807288131024039440b881601ca207c40f00e51046208807280db01b4039447d894201ca201c40300e5104e209807288ef13cc03943eb87d601ca0b5c50102d5002628c800888e3146c004446f8a3a0022214c429001110b62168008885f10bc004416182c200220adc15b0011081e260800880f701ec10343e7867e0f9a0ecc69903b1110632093088387076c0e14017802e5c0212ec07d04b9107e379841e887b18a403943f1859a540a03fc07f14950f162b7865f003d081603083f100c20f141ec8205001214841d5807309d610f49b943c580c201cc25091c7064615dc22083c50011110603984a129461b8c1d5443d8552057221bc49d070d0fc629a83aa80d7109403543ef8c86044c67c43c7878e05220d1c0c903450b8eb95873305c61f144244321a66a0c8a0a3c6010b460c8443a40bd828e0fc405e83ee828f0fbc1f8843727ee051a21bc01107de0fc421b8441087a085428386e488d73ef433e8fd6883b107403943b18a2a01ca070c3b100e5004600880e084ab004412a425180220942234c0110bdd044e008811288c70044b55441580221052048c01101210a3e008828e86470044191416580220592186c011061911560088ea888970044bd0444180224cf221ec0112a2d10de0088a00886300448914427802249da212c011250d106e0088b6c881b0044a9d43f18022290a1f7c0112a250fb600888c487bb00444d043d5802224b21e6c01117410ece0088be6875f004465a43ab80222d0a1d4c01117950e260088b94870f004459b437b802232221bbc01118410dd60088c9886db00444e84365802228aa1b0c01116310d760088b0686af004457a435580222de21a7c01115ad0d360088ae4862f004444742fb80222eca158c01118910a860088ca4851b0044603426f8022330a10fc01119c508460088bc0841b00445ef41b580222d8a0d7c011141d06a60088a8c834f004452741a380222aea0c4c011158d05fe00889e882bb0044532414980222a7a0a0c01114f5031600889f6817b12ec10f40b3ace20022016c4bb0011007e164863c802300b405981490cc6004400f80c50ae22034b9884e30179031633180c48023198c00880c580de28ec3f8872f005a02cc4f285ff02ba0a6403981b50ac613dc06240118ae2203491d80b50c0628ec3fb86bd2bf20042012c94b048a0a74012402d828200b40068210828302cc1a081490cc617f42b881410ac21784a3f80b505f60a84a0240c58ef20022059c149002202cc0c4817f018a57fc5ac417f8312069c062817f041e00420bfc011029202cc41d96172bfe2edc0068bfc818b03140a4853a818b0834104801102fe0524a9687f70d7a1fc439180c48313069c00881492a5a1fdc35e87f10e5e1c8c0ae820d034605fa0aec149002202cc331815d0bc20034312818916ba0b0c60041a780220524a9687f70d7a1fc4391866300de5cbc0d1c209018905ce2bb807f014e02dc12f8cf2829305cc0a4802c831302ccabe8b5c82e705240b9817f8cc62794037417394761fdc35e865f02920044331806f0bc600340bf414988d605720a0d13b18bd04f64ce807281cb4c3c269409fa62e0022008c13d00e613dc04f801101ca2a8400681af041259aa04fc173031204f4008809f0012534c0a086010c8e198c1ec807329364e3c27b935d1375027e09e84fb027a14c4290818902e60504008831f26da46344078d370fe21fe42498471068e0a343d287b91cfe033c0d3919308320204284850d097205248f2809f127e20aa0c4c073031200240398173002204f431f815d09760b240d1927f138a51ec4e341899f8204f20a0c0b315be04f45c8813d0166050456f818900121de40394189816606244e694d3002106260598adf02e705049b687f10d12386c09e414189f604f2008c01101662b7c09e8073035202cc0088a8b14761fc439791b901fe198c561973903120022008c1a914761fc43978355151e06a40088a3b0fe21cbc09e8355028226fa008c173002208240d4813d14761fc4397920d1506149c15841a994ce09bc09e81a907b201cc27b8779040a0022137ca5914a6) (q (ReplayFast.packedGroup 6 0x483412a84632881092e0ae884d035107060e0802d03f507f605b91ae81170e3404540c5818a0db20edc34d0ace0a320d1c1a30711032606483a8829317fc03a40fb885217fc1f2846f0c6e0df207cc42924fa15c42fc829b0b420e64232918500ea03f206ac40d06b2441a064c5670291031605e80c9018901a66bc8cf680af015c02f84a92eb21a9433e865b0bb2087403483a7067e0e7406a84c508b22ae413440d580be015cbac86a50cfa196c2ec821d00d20e9c1a1833f073a4ad406a91d500be19f402b97590cb61a942ec821d00d24ad41d3833f0686035406b839d051609a206ad783035a4cccaa68d5280d35d6425497832e8601a4a3a80db2896453c72b86f9015e12041cf8457058e096c125978703f9015e02f867d00ae035407c82d901f604dc8b6812903b606b4156824d898e060c25d831481f7015c02f80d501f219f416c813722da03ec26383150252060c21b4129a3021b7a07dc0f900ae176402f80d50cfa0b6426984bf005a490c10e812881f3017c33e80d5026e45b42e0829100ae1a9422f846123ce134c8cf90df23021be416340d580ae03ec2ec805f0cfa196c26584c501aa5d340f09181251e06ec0db81b90dbe002415683f9077237b402283f3116208748b28e2f1ba212ca06ac05f098a132c02b85d90cfa1a941b885a50686453c0ed80d5033a4ab419892d50b8245b48bb8315000e03e40b5831f059e1be41978223025237647a6901f215209341d24129818e511409483090a7214bc64d41299b3a3c640948eb28663017c1a184cb0bb219f402b84c50d4a453c06a819d255a0874156833109e63672198c47d25390c2623e91e2850710244998ed281ab11746f6804b030a11bc1f08359076e108a02bc05f0cfa1a9402b84cb05060d0c06a428380be015c26580fb0bb219f432d82df061216cc14192be86130874bdb92ad02de256c271405781f6017c33e865b026e0a442e0805681ab03540cf405780ae4ee2141c0b904434dbc6a940fb80be19f435280a1014e02a411084cb026e0a448b6917d0dbe00cc1a180fb050603540cd899b22410886052805f0cfa196c110844106125edc9b7811f024616d4b42430980be19f4110844101a6017c352867d05061a641c984c5067e196c0538dd10bb2030c24584b2850702a405280a701424ce407d83a0844302a402f867d0cb608841418d73061204dc8b686b922fa0f0418a82cf0b7e10f2184c6a504420cfc02f867d05065ab432d85d9098a0ab41c0832f066218f42bd822306120e9c06984b286130364bdb4221814a176402f867d0cb6110426284470442047c1564265a80614f2110c0a100360c241108471203e2ae461d907d1f7e0ab49938265210d111e32d805f0cfa176422084c5014a0284223801b0612088455c847109160e04bdb926f23ba12ca245c0a50cb615dc9b744718152029c050834301f65b22223c0a90882029405380a1023e0e040b180fb2f6d0e0605492bf098a0e0417486e70aee50da1c0c0a9257e029498f83f907724c542ff83812f6d11060549775026d10f625d84378572103c6bf442f88163f52216d45b1b1a101c6c5442ba2da074422f442389760fe66bf840921863e2428290bc83a3074425443ed86d214e4b0a43e787ce374c20490b087cf10042078dd487bb078c36343d38c7218d42e7848f1df90eee0ad8008873310a422f438d8d12087a1bac47d00c10cee26585ea862f548426642d19f264464282910e82633d3486581311bb1070601782cf230e07dc0e08cec8533033494e427f8826375213ec0bb27f61b2a10dcfe31fba14147be4207a67e25da0f7d0b51bb2101485f41eb877a550a0e9c3d327e635120e4c4a90862178c81b418d88fa34f20b6c02d1c76197c2bb85fd12a24b24217952a82a71fac0c6878b0412111cbcc81ee82830eac0ac82ab07f102ce1c3820d02ca2132056c59f0b8e086a037c0750bfa01ba045c2fb01920d3a03ac06f00ea082415b82990ae216841ef971f015a0d040459357020e0722045c06f00ea082414c85710b420f7cb8f82b7028202b203ac06f053202b4a3c800d0116054c2b8816d07b20c9403a817301f64c7c4d88319016505b6a3c81d30116050c00680ad081a05b403083ab09f20d5a0b6c68b0c861a4ca4a862082ab0c7421e414182ae0722037c06f04fe004410c81410bfe02b41ac840d043a178c81e41418022003413f816d0282074c0aa8317040d05561a087a302aa09f404180ff02b606720a0c14105a207ac3ec416d801a0bec008827f043253641ba83dd00224674220816c85c70bec171834e84ff01841d58205067614bc006827f040a10da19dc3ed02d909fe27781d30abe1edc35e827f05a21b1437884b502da0c86040846e85a30e24b7b814084ff050cade815a840b08140da420784fa05b20e9c4a312b205b20e4c03504c24e642fc848b262905b61a0815b005a47a41a0815b040e188c70f935681cf180c3028419064102b60ad80ac811753541a08623011602a407381990be2346c0b68005053219840839297006a4ea41dd807482db0a6431c93cd07a601d2073c29906821a6c0e980b929aa0dc40e48623015a05b418f838d07260e6419b82d10c7217cc3068491049210347a8908b21563e349b580e704fe48fa0e9c0a90682108c2158d1b071a0cdc2d3863b23d1) (ReplayFast.packedGroup 6 0x176458f941b11b102160368dd480ff3da42048f7080eb40c4202902a80df060c0f1406b9fb63fb426b8fe880d30ad480c813f2079012632086430da6136c59f401785323bfa008d103222a102c701400d80c601845178dbd196d0006000800d05620034000801106ee0b541ec860106c2190c0ac8689002e02f40bb88010f5244dc07c8f6301ce52ca00bc00d00020d84008837705aa0564328860102925c6c1d48209241a11dc39691370e721e64b5b8355002e14e47b1828b09ca180c19183e30aad005e006800107aa0b54008837707b233fcb8d802d01165414a148324802300040068017002206bc291802d05aa057c219806f07520564158865106c20f542fe857112a2012416e816d064618141f5881f0c2a1f643ed872f0f865a9c8dc920d042e16bc0a6810109b90126006815906aa4c4c18d841b0ee5005e000800d002206bc1b0800d00de0322008c00d05621a241b0852b270a1c9c1e3400180ea057c03580bd00920b540348689002200b403a84f10c861fac35e8365002e00041068389078a2dd4191407580d21a2402482d500d602f4008802d00fe01d41c380170c860b84000820d27d24ebc89b8389078a1a74186407580fe021403a407f80d21a2403580bd02fe0aac321935480eb0aac034868900920044016806b012e02f4006849919f20c9c67a406980920044016806b012e02f40da82a1034e190c042815f0556126416a800d19f601a42fe857101b901ae16a80751dda178416a8011005a01d40248431013a593c2b885fd12a20adc006831500d501d689d82d50022031419a859900ea08240068425056a01fc006831d01650316008802d05aa03442fe80c481a301f419040c580ea08240068107002200b46fb9461084a0ad403f80b380da371203fc34d035201fc0ae404980220122045c2d522765c6a008c08b002202cc045868b001a0b5406283ab036a14e4155806f09e2044c6bc935519ea33f41f782b31d390316059868b082a1a2c32187eb0d7a031429c82a102be44b2062c4b70d16190c3f586bd229a578c20c823705a902ce04580b305aa0f64a4e80d081671d740a480bd0d161fac32181cf02fd022e04580b3018a0a32068c2ab05aa1c9c35e8277225a020c24984e0818b02f429182d5036a0a84b8d8209241a1ccc39386bd08f20b52059c08b03b606d2045c2d5011602cc1d9835d0ca212dc29c864319c206848a640b38d1600341a581412962190c059408b817a148c16a800d01160ecc10685390c020f64b8d8209018a124c0aa40c587661944896918f0fb20944391838a8117148c05e82d5016601fc104971b01160dea059c3ab0a7233c2048d16d0935022e155807080ff4834396913705860d2c9d28c050286062432891ab0a5a14e41744071995601c4296853902860ba200bc2c318f9004603780bc801b003400b807f00220eac1d7826f079a190c23d4011802e10340068011043e0844290847d0de1004603f8017081a0034048801100c20d5c1ba84ef0a425c4a008c011001a01fc00b840d01160bec80388130e5e55941a7408b8c861034213847d0a4213bc8fe407f802e1034008835d00c60ecc23e84ef0a42157c3dc851280b300b40c181dd05d201642374017801a012400b405983fa0bd2024c00504a9005e18c8468800b001414d4011816600443218204802301bc05e800d0022022c030401180de02f4062801108fa028a008c06f017a0314344801700220eac10c917300b20f2c07f8048802f005c318863304aa25dc9a482072a0a16dc03f40c580de003416381b480b300441968204809301bc05e868909aa0cd4274840d08fa47f200bc0b3002e257c9f585e300b1005e03780bd067e003412a80b3002e00440b2821d0bc634548b98173023204342ff8005079609042158e42802f02cc03780bd067e003412a856f0c0225dc1ec82070456070416d80350d16254402484e10a1e081400b8493233e190ca0940b380de00340598643294613c46bc84a907dd02ce05e80d5016603140da834d042203440d340c5817a1a24062806102a605fa062c0bd0d12022c0a980c481ab068c34482a0816702f4008816527b61f64250821d02ca02cc0ae96f700c102ce00882e32dee127422585e31ca639dc81b400d801a03542fe80d50bfe095405984a3005a38ec1118165039102ce059830902ca092a184c011061201841ae96f728fa1f62184c011084e1c4206ac0d5063e12a4184431f81aa10c2184c309063e0c240b2830901aa00b412a8e3b0446072218fc40d06b2059410e90348613035412a856f095210c4184949b056e0f7c18a840d06b2464218ac02d285201f4b7d82e88613035421884a9061209542b7865f07ae165cab990cf05d616448e191168613035412a84a90ade166c27f975704e5035616a83d90856035216dc02d1bee0cd216ccddb216e101486040d587b213fc8e192b904e600b4bc19321081a035487c84051c0d0b562f18165043a13fc8bf42c784de087c0d3880304210a6e016842900760a3e214849a8347068c1c3428b87d65c2a12dc4bd0999095612a85e11dda44ec1fd82550bc2189412d425785b61ccc38b806d04ad096e19185e1095210c46959105051e11541f5837b075e149c26142558bba0c8c008856b02ca08742398d150b0e45c43df87c7017a44dc39b806f05aa))) (q (ReplayFast.packedGroup 6 0x402b831100be048c029867d0cea132c262804105ce01f404b80dd01c62904259974d1ba1038e99f81fb12f9037602b807d095201040f283970bfa0004029805f00ae19f48e784d10082087406a407d8002015c188805f0246014c33e84cb00fa115c42b8391148101f6000805f0082014c02b867d239e0f6410e807d03c2134406acc3b09d901f600080570622017c33a8053098a19f48e780410996048c1ec821d09d24754021807d03ca290203ec00100ae0c4402f867500a6131433e84df0246037202bc05300fa010448783d91e2a038c02b85de80fb01f402bc00100ae226203ec05300fa0104b2797430bbe08747e28c3b204901f6000805f00a61314071867100ae473c2ef858d07ae0f7c31e80d527e601f404080d12df6108a06ac00100a6017c07180570bbe165c1ec86710996131426f80e5223e035455a815f04d50396000805f00a6038c33880570bbe16343ba84cb24b20e4c11040e38002014c44c91cf00cd035600084e908fa433c09d82ad249626446b081332675014e00080d5066a014c02b805f0cfa01041ac80e3026e45b41fe83fb017200c4676843c81c70104ba1800100be014c33e80d500ae038c072838f09a50396000805301aa015c35280e481c70004029805701aa1a9407180e58bbe12a4b76929881c70004029805700be1d4433e80410d4a087407e84a925325d6419f839d23aa4cca06ac0010082017c06a805300ae0c041fd867d2e8604da06ac00100be014c02b804106020fec33e813701aa177c254860129ae5d648e940d58002017c029867d00ae010418083fb026e000402f84c700a6015c02085df095203540be40c5a3de126a029c00100be0104029867503e101d613d85312539014e0008041128e21b4029833f072203140f384a9028e01d206ac04d01c901d620e821d187601d2064d5950951031606280ad017245b4246849b02ce0162029c001128e010411480c9015a45b436f848d093602e4029805909ee134a064c001116212a203ac0751b55015602c849a80a7000402f8041230202e401684c7226a0d6402c916d00a607ca020c00100be1a9402a80d5128e032433a80410172070cbc180c59cb602b60298093817a43da029c0ad1bea10046fe40418002017c1a180c901aa251c0a8805509d201040298f61012602f4200840f04e902f688284051c09024e00080530082017c1a180d5128e05440498d611ee204b4702409380021a9402f805501aa251c0648675068601044c2805301261be48b681511ec2103c6ff8a41086a041c08484c7018a038c93380bd093601641fa85bf2ed62e3a071c033059e0ca41fd40c580021a941009044817b4b6c13e803a812745b415188091cb64b4c1fd80bb0936016493696cf0651014e00086a5007e0004352914f09524c840208343089e116c24d8e971a0605aa020c001019203544a38385083e077402f867500aa010402992e90652000431b95992899014e000804100a60d64064805f0cea03544a380550d4a45b4049805922a638cc37c88088127000402f80c90cea03544a380550306134c71b86370c765b3c09595728083014c1ac80d500aa01048b6918b07f638dc0c1805989b21c7420782d08083014c02080010d4a4c14254405380aa016419a4041800203241c2834301aa251c02a86a506b202f41f6914f012607fc02085e71e5e17a410e83390792060c0c280528083010413680ad881e10248774093800203241c280d5128e017c071805506860d6405e83ed083e0e5433a8093020e0424263818f030602b410e93a905a6080c00940ad99fe10840fd80ac8127015426996cf000201542698637019203544a3805f03ba0e540e6834309d20674345979b0126167c00e8245208e1b4c062806114ea583c56940e3a1e20002064c00101aa251c02a83430d4a1a0444c863301c6032437c80e702962dc44a4813681cf000402a80d501c6226405c83fd026d032600080e300aa035435286810c66134c08483431132251c06483a1074e0af474b920b1c5604da064c00101c6015406a86a50d0218cc269805f00b20d6406440e38002035444c918b00aa1a94340863309a60d0c34d894709525e0c37c844f2642052c24d8183057235fc20290c481ab00041a186a500ae03541e884a881ab000402f83430d4a19f402b8055026e45b41fe92db07f6126c71b80c924d20e9a064c13722da060c21b824c818b14840c640bd817a37cc70184011bf502f605e840f081243b205ed0f5080a440a02ac0010686215c2fe80010d4a4c14000805500be031433a80bd128e132c262834312ea4af42bb95ef0c7a4ba4169916d076e55c419985fa80ab1d9c2fe800101aa032402f80c50cea131405e894709be01541a18151018603767ff807e80ab0004062805f09960d0c1ca805480ff473c03f833b08fa576a06ac00100be031405e894706860544265838514810326000805f018a19d426280bd128e473c1a18151099613a42fe8043a452137c06480d5040636ec6ae8d7b2ed638146f5822301c649cc23681b1051236ac23f810f008607b4039847481ab48a40648dbb1aba35ecbb58e051bd6370c071927308da06c4144847f053e043c8ed83eb1ce9032613a8000818b000405e8899239e1d9c03340bd8002015c3ba4055833e0154a7a409d82b6139a045c0010cb6) (q (ReplayFast.packedGroup 6 0x40dcaea904701ba4a741568532859f45b49a386b90c7a4b4c05780b9093638a427b805885830bac2e540bd817a0b0407380eb04ea0aec05e81b505a6177a041cd8d085e3f82024c2cf058e012406e808302ce0184529861914b5020e16b87330f8a399c439808315a637c455b42d3836a132409d804f0b1a0f5c31e96f527e502f607580e70fda02f496d83fb129200c41e183b7078204ec1fe81e1093602e40b58058817b03ac3f680bd099643da163c60b09b63dec3b182c6801f09cc266848d001d0b462cb8ef4859f33bc692840b1a410b1e2058da4858305e413942bd8c02177a15dc2bb01d606c40368e04857703ac0d88141222e033423b8ac085732b040eb813084b70ffc2a1825a856f03ac81b87ed2065010602095de80d3010403442b5808212b2000c46b00010ace2168000856301041ee4279808209e204ac09500010ab6020942a850f010414342a7808225aa0b8c17100010a5e14b800085470d6c000409981320002150c0411ff50a7e020961885330104950428f8082497a146c2ef00010a2e02096cc820b010408242898082542213ec3ad0001030602080c084f701041b74277808210e20d5c001008206aa13ac04128c109be020949684db0104ae4426b80825782133c0411a9109660208a6884af1a140004255963e0002128c04120ed093e02092f0849b488c000424b808259e211bc041127108ae020834884530104a56422380824e42110ce130001087e0208b6a842f0104b88421180824c8a107c0412e050836020890a8413010448a42078082247a010c0410041081602092c284030104b2f41ff808250020f9d685000107c6020967c83df0104ad641e580823e020f1d58100010786a7e800083bf52ec00041dda89a00020edc5530001075674d8000839f010494f41c9808246b20e1d169000107060208344836b19fc00041b18cf200020d7c675000106a63398000834f19c400041a58cde00020d1c66d0001068632e8000833b196c000418d808229aa0c4c041153505fe0208c1e82fb01041b5417b808230e20bbc041057505ce02081de82db01040f14167808229520b2c041162905760208c3e82b31764000415580820ad20a9c041153105460208a9c829b1a04000414b8d0600020a4c0411885051e33b8000828319ec000413f808229fa09dc0410625039e0008ef30276039c772840b1ab1039e09f91cf00020104779813f1ab203ac33e85c11d860b9495f92d51ada3bc4767824f01ce14e42988ac0827f0004779813b1dc610446ac4139808217b2098c04102b104be34c846680df0104037412b805a0c5c1724003800626ea094c00908de12240a740f788ba3a4a075c0f7055a04c4075916d099607ba075c04101d63efc07b82ad0262078ca0084c7049a060c253846e81ef010400080eb1f7e06e408f924b005e00a401880f7059a197431e81e328025b34405917d2682019c9f3822304d503ae6ec8139026652d48658ed5099603ac09b924522da4ab425d82e8823301d403e84a902320d6403f4119808211f406e8d251a46445403f852f0a424e7c0ac411380da377a087c04104b20002062c0b9015202ec24180c4821b4b744a4849a81fb0004274841d0cfa11aca2d84051f750016002800081234b5404840e380820c4ca30849509960f64317857509520382059d03b1b56102c818407f8002037403f82e5016609ec10e80e30cfa13aa071c07f0166087413d82c101b902ce000804105ca00b419a80d101ba0dbc15a80b30cea19f40718eec80ff010407f80dd00fe2c6c15480fc80ff010400080dd054e03f45a2847700fd03f606e820f04ad03e602084fa81cf01045648ad90a5e148455084ef06de2192072c041043a09ec1b782b52029037603e847d00822a840eb804106de49ea063c06d04cd01f6020800100ea01f456c807f856a01b414b407d808230f41578ad880eb11dc0668cb6800b01b4a2d40038082018403a804100c214a403e853509de01fc0ea849f1c461ecc3da87b10f4a1e7489b8f990c06000c2ff800524fa17dc2f985df27aa18e431880c705360a3c6b6950f09063eda063c6510516519457940058832551c21440038c06018429a8529000651bc002407f8002010403084ef0a6a14a43448a5508fa222421d855f162e180c3de858b0aee1d8403f9323025d01fe02086410da62c5483c923080fb0004030950b0d1212a4063807d0a6a13bc2af87b9100e01fc6938d2b1a8219f40d240d585d64c6a03fd50b00c212a4063807d09de1c6a03ec04100eb05640bd8a5a80bf4f347954057880e3dea029d01d203610146ce4043843a017403a944e80830004021805f00ae19f433a831100a601040908123005e02dc05c8241257e4b5a020c0010086014c02f80570cfa19d418884c5008201f4ba6812927f64b5a03ec00100a6017c02b867d00f3132c520404380f24964000805f00a6131402b867500f202ac33e91cf062202dc123978301c6010405282df0172132c27486a5208e184403e8dd1067e0d7c77683a3008501f6259924b09a23fac09984c080f30004029807d29ae1d9c000805f00a6015ca6b86cd239e19f4020807903ca134477680d480f30004029805729ae1b3418881ff0002015c188805f0246014c8e7867d0cea132c262804109d2411c52080791dda010e03f804280fb) (ReplayFast.packedGroup 6 0xbc09180b70046013434b8287034649ac05c80f504921844b0680a6809b009409080f50062006c01781230172029405b926b136205340ce82490c220ffc05383370682023c02640a79052087c856404d804a048c05c8121006205340ce83ff016e184401782492496486c4d892592d3205bc41489ce8057055410e929d00824022012c025014e02d4087804d00c2029c53a80b502a600ac01195db1ea6051c37c8063253a010496540a7804a03ec053825481f7013410e929d09d5032e10e929d00b9013623e80eb2eb2013413681d705563eca026c04d031a11f4075975900da0aa46e2404d8262013408b806d1ad501360118025033a02d423e810f01d609b46a984c701860132053c023028e044a026c21100b9009601580a7095203ac0268007053a3cfc473802501f5029e08e80a714ea2b5406e80cb02a504760158023014e11f40759759056a462c11882472b72001c08e81470df2096446e80f3210104761369694814f00ac011811d22563cfc1238f1b048a029c05d803309620ffc09b826908ba019c0a380f70d3606546a9411d804613a40aa9699223e177c15e913b0b2e5b5c1548297210a101484140fb81d611f411590ae809b057c05a847d067a325a015c0fb004605b401580a70152091c1fe811d0996052c09b80fd2eb2085c88f9699009a163c0d38f0c823b05b46a9402b81f605b46a9802302da0c04265811d07f604dc07e975909621214015821681f7008c0b6813d0116354c18084cb0ffe052cb8c9269223e085c07e80fb1b11052e011816d0602132c3ff917d026e03f4bac911f042d04f60b68d53023b008c24a84cb0482029c05d86df096204da087c56f02b24d2207dd153081e03aa011c155004503ce15482ab02a1036618280d383e6047a015c2a7000e047407985a92831008e015802303ee03aa011c023231612a408783d90bbe43142058dde805706740a586950386008c06985b903a203ac015841329d9034e12b8023043a036407597832642034c07d8dd50d92421207dc40b1bba371426b828e81a7008c06c80eb2f064c8406e80d3081637741008dc481a7421410090c2816b153c25480ea804702d40ce825702961a54011815521124a24075978303a24c8416c90d101a6080406e40d3acc24814bdc4023816a070c2dc90c101a6008c09e80ea81a702d40e185b9218216ec8449661027a037407597832642080486840b5816a43446b981fd03f605dcb328d7303fa0d64257825d01f502d605a92692eb2034c07540b5816a0da410182a92111080e06e853515a902d605a820d211209ec100c28f0a6a010205ad0d504024d0c30293d5016a0392100c3fd24d21204b3241fb83fa4e5a0fbc1f7027a473c13f90c083ef07dc05f84131ba507de85b840f1bb504f620384091bb5043e0878dd5082242c2087c4030816374a069c0d31bb6103c20490b70a864302069c0bf0826101c6e985431ba9011605c8cec805703ac2098dc4803b00ac00e8413080e378a015cde521b6102c870401d9bce102486e400b81520294019802f003a034c1ff804500161a5434c85fd0bfe188c09583e119da00fc139400b808a098400e802b005e4a5c069800a81df03bc0878201052d036620984071ba9011606981f701c200cc09e8205008a0294017811f01b24af44b184572555036606c8033005600740d093f3036a0c3c34a92a683ef07ec06985df0c0246640fb801d005600bc9b2800b814e002a100c405051907ee0fd801d005600bc054803301a60ffc2548273257a4d949f981a1008a0294b69812483f7029402289a901b304ec11640d381b208f400e803300564fcc052802f01a6047ca6640d381b208f40698159040a08743d74125a6de009a087c40308223722077cdc72126102c84b40e98566104c204800081b3034c017819d008a029409280d90276052a06cc1b10459034e0548033021e026e8be8582808b00cc054917d0089015e23e807c808b036c022805701c1011602b80db04e6026c2cb859323320074015802f26ca036c13980a9014e1d4c02282e505d24cb413095a0808b01144124011802202f605e8dfb080e381a05ec4130812441a04dc0570bbd024e297853900f9015e06d827301a603640538033005e00ac00e819d00ae38ec10181fb27f64f24100804904b220ca02bc4c90355012610d80571ff9003e07380eb04ea0aec05e813b012606d413e800f09920b4471d8a110136180c1488e8701de0bb407480488437182c7bd840b1b9503a613193e1058e09e2024c0eb04ea039c15d80bd0126003c0da809b0276132474382ed05920afc1488a1105a20f2c13e860f1ba20554024409b81d6039c05e813b04ea0aec04981b5001e13245088e3b009e09f404d966301d203c62d992bf015e54aa074c0bd0aee077a04dc271052a18e417581de801f03ac13a81b504fa09cc266800f0b7217048b680f1005a467c05c81ff013600f467680470436118410b82290412030451280e8813703ac13a81b504e617042dc84cd233e02ec05c813b01361ac40be80af04fa0424448821d06a5024e075813b017a09d407387ed0996131c04982c122da0b3c1e984b901d604ec0738275017a1fb426584c701260b3c164863901de0b04ab983d3227646ec30184e9012645b401d8059028605ac05b80a502ee03ac09d80930582)))) (q (q (ReplayFast.packedGroup 6 0x412029c00100121fb40d8803304da001c8f396630d3204bc821953509923cb201acd711a021d34981400984da05b40ce80350d320d0400491c50002001c01a800900a6094c0b68193103a06ac1814053833a4b5a004c001000e05b401a834104de2074125828b030e1a640ff819d1eb6014c0328067061e1ac48dd93f31ba2002497583f32399019e0ff81b925c90196000816d006a20740c9800703560b02029c001000e067406a8052806b0004003819d006a014c175931b077a000a029c57903fe06742e98753257e0f041df84d300a6126a01ac16d03ca067401a80651c5255ca032c16d006a001c03782c900ca019a037c00702da07fc137823722fa5bba033c19d0aee06ac00f40358002001c175803503fe067435c8003098a3caa032c18f04ee07ba02ec5312f15016e0738d5d08123baa029c06f00b1012e0479118806b00d4003404385ca01bc1744035834206d40b6820f03fe00d48309663013500d60d081b503fe1d4c0b6820f297209b434b803500de0ba402183b122da0162021c00103425b4c95f8252806b135426795ef030a06aa019c4d5099e0f6c0d580f729dd00be02581aa805703a4041402583b20322011c4170c26022200ac0010fda06847978eed2dea0602003c13b0001000e00082730fda02b2000c02f004a00cc0d08001000618dc9b780b92f060232001c02f004a000417e80330a7a010a000c0f5006a00ac0b68025034200040368d890452030410a80c31b39000601180f5008600940198e3b000e016c01a802b02da16940d082dd09d2037410b8003016a3624971806501863e7c0f6823323b6014c26983f31d4203c408081030002005403989c680a74b8c01280230996347c07e807b0501010e015816d0226085c7e24035806605642b7802f00ce0212017c02b02da00cc012802f00a60c14a7082a1006a010a029c02b0066014c0ac85c102da008c6a987ff0996017461d80fc80a700ac0b69694805f00ac019802f00a6019e05c802b2f061b7c033405382da008c2e097832f6e04da017c033017200ac0b6802529be00bc01ac1590296354a017c0b90dbe3bf2015c02f004a00cc015803501165e0c02980850b6a025434b824e811700940d080eb011602e408d81bf038e0ba404680df0bae45b42218436811b008c01281a105fa1ae40338137098a14f2045c053010a16d42e28066810b00940d0936e80a7034c01240358066008c017802b006a09b4075826b004a0c1402985c1026e132c1cd828329d9014e1368084806b009414983050046354c2659695004a068401181590b823bd407e82ad00a500ae015803500660094017808d090a068401184b109525e0c136857701ae49d42ff83f12006066c265816b0852119201ac02b005e00cc0128697068202542dd84a9115e2f2424b9004805700cc07580350d2e095423e802a806b009401781a1014e0c1c16581f31792037c18280cb03ca03ac019936f24b2022c06191e9223e00d445e854e814f029c01940cb8066009401780cb037e0c14053c5bb014d032e0198025005e068406585b10b7654e2065c02f0196036401240cb8066029e2e48066811b00940d0823a810b09ac94180ea808700940be81cf047e46eca6f402f80660094011802f095208c4bc1808502fa1a540a3820f014e08f40658637008607440ee4043805e00cc01280a7047a0bfc042820f0d2e08c4bc1817d04da121404680d718ba066c37382a30086056a065c02529960942053c033005e021434b82312f0605f4012810b29c100be0128033014e02540338697045e032c07d810b29be53848dd83d3053e00ba085c1c5049d03ee17c85ca8197009405380950d2a019c01980f50b920dfa053c0330046029c07a85c1098a04da053c033019600940d0826502160a8407d81590392134c95f80a7255a0a7cb7881de821700941a0823729c103ee0198025051607fc0dd826f26820b241a081ab046e14f4a6f40cb8066009401184cb026e17042d980f503c209bc06540f5a1be0092065c02302b2132c09b85b301d6009496f847d0195021625482312f061be40be407f8262081c9e3403380fe160404280f50bbe019c1fe83fb017649a40198243021503d68e7808500fe16042ef8066810b008c03f8581004a06848c5826d095208c4adc80850996116426285df2eb2030c11a80951db639cc72388292006273a042c02504625e0c03f8581034206b42ef824d0b5a02540be8695059208e4185407f80fe00940d096f50bfa15c4bb2823921be516400f8175026e5e0c11881ad02fa093203fc0f5010a32f40a4807d03ae0374036810f01f6024c03f410f82723622042c0f5010a0624098817b00da0fac29a8ddd25b63752042c025034202141ac81fd005a08d446381c902520cbc9568784810b03d407d8085158601b42ef8dde810b0fac049853509362b4c4a4808481f703ec7e181d715a601b46ee40fb83fe37741fe806d21860fac56140f586d233640ae8ce703ae14d456d806d1b1204e46ee40a781d60f9c0cb80091bda108a047c4d90812013687f910b0a0a3e42017d16d257e0152012c02502465e0c0128121005e03d40119601034e18f40758577004a04840188123017200bc8be802301ea58040d3863d0bbe16341f3402f804a048407a80232c0201340d1863d0aee009409080310036) (q (ReplayFast.packedGroup 6 0x5e0c019804300d2001403c8699004a0194018819724ba03f40d684d30c6e166c03dc21d055a5aea018c033008601a4002807909960654018407983b21a6a018c04300d2485423284a8804b01a4025804307ee12048a98031004a01d6bc1816a80d30014025835900ca010c034807501fe132c0078055093a4ab40d9846100ba3de203ac07500d2001c002804b06b20194021824b1c6e0fec8be80b9054201dc02c96df010d01de956816b0d6e0b34a664075800a019400184cb00861344034804b00b600ec035c35902661362034c007000a0194021916d0006132c01d84cb032e00546f6404b800a0194021801100960ba424d92ad22da015e03c800280970044016800500ca010c01a80030996012c008800500ca010c01680350006132c2448547038e2902025c46f00774ab45204035891a45b401d40119b720ba401a80ed00225e0c0b140358936258c19a401189360ba4019818b2cda12a2002c0430066001424980cd002200b417284cd23da00d43b382e90d36062ca52401186b2004406e806d1b1e381c0eb80930261004629085310abe381c7f387b3026601b40eb872f027e46e40b34005819a001c01981a1036a010c02b80bb015202e415080690022012c13e800502ee17042d98ffd26de1ac40614011800e010c02b80b9006606840da802d05ca133407f82d123d6024400780e90aaa0044244846f00a6019c1568efe80d3037403482e501fe11f40074069806606d41ac85310022381c7f381790b6604b49b78f7280af01a41ac805701ba14c40088e07222a4afc2078fce80d300cc0d081b5005a034417284cd23da03fc048800f01d2155405e814f03fa00ec92483b927e60c3c069808e80af00cc0d081b5009600142e08291044900161ac800480970d640bc800580a204c40eb8004808700240ff875307fa012c021826d002214c406e807500da015c700404b800e012c06e826d00ca05b400481ff07fa0a2c0d0800309961314125808f04d6411c0c080c2809701942748009000e07fc1fe875304de07340348535007212dc285854102861064136804a807301940b6800903fe0ff414581a1006600b4174849b011e00e40c18187030a1b5c187833505121a6c31c885d08a6411c02d854f03e901a6137806900120194098836906961814542806d04ce383a034c065001207fc1fe8753051601a429a853106d200b40478267076901a603290e480a703b40c58168809b00240bc802f000500d624193212ef600ea019c007011200cc01a800904da038201ac035009a01a40368131011200cc05880ad1b26014c04592ad019a01fc273843f1bd501a6044803315820ae40668fe8809b04c4044803300ea5a9403e4035806a1a540448033088a0134266842b005a10741ac821d055a01a2026c04d006a1a549f180332cc60f6c2648f2d00d501c682382b080d701ec0448033006a111402684c90186473c0709783264202cc156806a809b00d434a93e30066598c04482e509aa133c1ac84490c6e12fc03891cf01c25e0c4b184590dea33b40264071811201ecaba4069811201a201ac089006601c404e803506b20b9492480b0806b01c403b803508ee027a01ac07b006614d429c8995005a0b94174849b099a47b495680ed07724fcc6a2810d02aa010401a409f811200cc88e409d83fe035a03bc033023101c603880770262037465b8c8b168a12740a24077826201c4320868900ee018452d8b2d03ae0abc293849d0d5a121c1e787e30fc2277c57e87610f720b241bc81e9013d01de098807100ee031c560407782621a24038864103ae045455880cd2c5d01c603b80710262321c65e8b3f19622b0c29386890c86075c710407781121a5401996d509520364ab880e10b0609cc482857480e301dc277806102f62b4c66e8643055e1a24038806301be558c09a897080ef00cc072868900ee05ec0b2817f0a6a190cac8407780ee29840308b33055e14d4293886480ef1a2434b809d15a60abc0388063059201dc06fcc952a1a148c07c409d8c861a240eb86190a6a58bc5ee8ab705920abc43285212a1a00b40ad812901390366044869500665b5425480e126f61f440ed8ae90ae9035e01980090ea61d3c12d80510085017602e963481ab4f542fd400181de0002069ca110001032e16080008193038c00040b584a60002056c1710001026604c8000814f0d9c000409b86e6000204ad1ff0001023e7b38000811b0bcc000408b85da0002044c1b1000102160d78000810706a4000407b834a0002032c7ed0001014e178800080670504000402f809e00cc01783d900a60644004806500ce03842d5806f806e0132033c00103623c1a032c00100120ba42fe929b0d3606c40704053800200248c0874f01c206a4317403383065292017c009006600ba028c093002100ce01984c90012036c226929b04460144237403389920024a9189b5030611bc01985ab00a3177c026c5c309b2102c0264033801200be2ef80e0801300040ce80090fda0564136803300a63c9c028802f01fe18bc13882951c52003c09d82eb03be4b04024854e805f000400481590066014c95e8f270fda133c017954e80a7000400487ed04da133413984bd03fe45f2019c00104da00240d887ed2cc6001c01991e700a605b4083810900ca0a04139406580021fb4b3184c91c76) (ReplayFast.packedGroup 6 0x560028033007e002400092ad09ee2902007c00d00160004002803323da133c0708359001e00fca5240119fda3f7c2828f7e801f05e4006800b0002133403780e0801b003c24d800505d2058400680010066004400a8017249a06cc00cc4a92cda0cac8fc8012802f002c4b184d2802b0004070800f09362524004803c8023003c24d894905d2002400080c500060384265803a801f00340048001001e1234062849109a201fc10482a707d61814886400f9ae6151c0e3829b000212ac07092db001200042548056801b03e4002400980160014019800902da0d0400681ff007e0ff400184cb001e0eec0ad81f0801f05b40028033001a00fc00481ff07fa000425380250682000c26582370df201740af85ea801b002400584cd099e473c017400b8002001401986330c76078c005800902da1624015400b8066000401681e3001600340f3801c801b002c01680010c660d6401984bf03c618ec001916d0d72011402a400b800218cc01981b5098e00141a08237148100060328033000e0044007800d0016000400480db00060134aa783df03a90006032800f001a02940028033003247ac6b98039002a000c266803f2eb212fc92680010952466414780171dfe024c1568fe6802b001c007800d003201940058011000a0b2404184c9009e0ef49fa801480330194007800d014a020c26786370249003e002800705920194041817922ee1ae400484bf0172047c013800500ca05e400382c922ee12fc04186b90172047c93480092e7e0a4407f8023001d00360028033001a4fe400c8021020e0424014802b807e000a014c011000a001c16480830992164c6a282bd04e10086002834100664fe400382c900ca020c26a819f077a164c22e946a80330014019800d27f2019400480190eea135200cc0050682001c004809925f20d1c032802f009a0004249827b1c2a03ca006c005000e0b24041800d092a0064004829902e65d340dc970e80375e0c0014019801a03fc008800700ca001400c800300560f2c26480c90182085c11481e10ad20e0a00cc00d092a004400a84c9225e011c25485ff2665005603291ed000e133400281e10b1a020c16481eb002200cc79681d4801b01940068015036e4ab40134015800a001c0068363016e0b240418015001206e4152830e802b019426a8005000e0034931801101720a149da82e5002a0234bc180650056012410b4015800a001c1b183590395003603284cf097e047c0064011800a019401480a10156008408f8019001b05cc0134005800a05b40064005800a005400d801106b200c40498037043a4a7481e403783f212a2006c005002a006c021872d00fa01840318011001a12dc32886b50ad200dc9a484a880870bdc2b180ff008321d4254403780c2087494e8fa304520b1410b401d86b2107403f8093221643f42028e0c8037019400e84cd002a0fdc267802f0036001c019925d006e041c90a84a900ca13348f681a100664ae40ea93e303a500de0d0862f0382115c34d401d800e068400a863b2e7e18dc0328011000a0d6401897592f06024c9b780411a01006e008801500365e0cb67401b80ca00cc26684cf006e014c076816b0d36115cb0140118022005600381a100660054016801b003a06d401a80030996010c52092ad038e56dc2374043806606840da803d8006132c01d82e8806b00b48b6803509350076002801b00fa001c0308063002a00b40d0806505ca133407f82d10122003c07480cf00720724924801d06960d44098815300da11dc77f8d771bf2082c109807307d2044201cc02d00ca47b426682e500660ba424d94a503160ee4033869b08a604aa00dc0150036019402682e48037001c0d08033036a09bc09c8038802b0054004801b007a0d640ff83fd004900f60188007002a0024032804d02f2133c0288637097e06f408f931f0542124424480d50d6100c6002806300c200f403e401b800a018c030807d012600f200ac00500860054049800d801a04c200ac04300360d647f18031002a3f4403280bf081e363a018c04300360d647f180311b2201942098fe680870d64002807d000e018403181a1007a024c021801500ca1334139863b02f21ae42e080b90542089a021c007000a018c030807d007a0d640d0803100ca01440bc85b3257e0edc2e080af01720a8403b936f0d625b7ca14403d82622b041a590988063001c002807d00c6068401981b503c6132c018809302620d2c053403180c2190c03182c306b201f401292bf00620a84098834b21c9009688c8e0d0812442a00dc007000a0184321806305860d6403e81a1006601fc10b8093003600940da81e3006200f415383eb221500f60d080b51e5500c627484b70ca21a2c0d083e3257e473c06584e5091e173c3f3879a804b0f2c03f83590066019402895c104fa449c114401b800e068400a8065007a014426695c10dbe006c31d85c101720a847514015a23243f42078e0c800b010c002806500960d6400a80311fda11f40124031812614c40988be9168a357c51a40258a4201fc06082090c86028a00ac04b000a0194021800700d2009401b916d01fa00542548451032e131c0838109010206840fc821d055a4ea404d96ba802b4ab48b6803701fa019400a807a804b01a4002804b00ca010c01292ad1482041c03a402580d2))) (q (ReplayFast.packedGroup 4 0x1400a92bd0aee007c2e9922500250056006800b000a0f1400340138002004a008c003001a0674007800b000a12a497183f309a61d9c9f1805e8007003c0198001001a06740da800b000a132c00894a50366541400a8003003a006c27b93210032126a00dc001006600340ce81b50996005400d401d8002003c019800d033a06d400884cb002a000c05c84f701890056008800f060245b48be92d3093602e427b401180660004006819d036a003c00886df0996005434c81db0016030c0048003083a08a400b82192f0647acb5d4017801e030200ac033000200340ce81b50d36003c26580110dbe000c2ff84a88023003c0198001001a06740da84cb060200240089153003a0312008c033001a003c000819d036a0c04265800322da4b4c02c8034801f0024002834100220664083800f000900460028157001f003c1648006801f00cc0068001033a06d4002834103ca002400583290996571c6a2400d80020014006800f010a00442c4918b22da473c1fd93b725b6016419991208023003c006800900020014008800309a2132c1ac80250126290403f809501364ab42734011af060014019803f001e00340048001002a0044265801c80230034bc184a5000a00cc01f80090016000402084d312c60f2c008807f054e08a410480931e85) (q (ReplayFast.packedGroup 3 0xc007800b000a006400a82290aee086400f84f5024d004600d800b0006004c269800d033a00049ca80332c86004400781b509d200242688229002e086415b9031081236aa00dc00b0006004c269800d033a00049ca80052c860fcc00792e300224afcab880af24d24f342e580708027000c006819d0016000400284d300264afc1db80af0036506c1ef93cd0b95006e005800309a625d408f80030002002452040138016003c04b800b00060044000800d033a00240028019002615dc9ff825f281e016c268854725da01ac24d40198016000c269800d033a001406183c50b320882009c00b0006134c006819d0002) (ReplayFast.packedGroup 1 0x11001a02e4000917d000a002ca65800680030004004800d033a0044bc184d1002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38000 : (runProg 6 (evenMask 217) (s38000,get4 s38000 0) p38000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h100 h106 h107 h110 h112 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7502 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4977,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5576 u127 127),Z1819,Z1819⟩,⟨(R u126 Z2815 126),(R Z6874 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4162 u84 84) u112 112),(R Z7688 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5103 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3119 u122 122),Z7031,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4388 u107 107),Z7823,(R u12 Z443 12)⟩,⟨Z1385,(R (R Z5333 u90 90) u112 112),Z1385,Z1385⟩,⟨Z2295,Z6151,Z2295,Z2295⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4620 u107 107) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1635,(R (R Z5447 u100 100) u112 112),Z1635,Z1635⟩,⟨Z2560,(R (R Z6777 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3665,Z7308,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3919,(R Z7527 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5001 u100 100) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),Z5606,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4264 u90 90),Z7723,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),(R Z5742 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3233 u64 64),(R Z7072 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4435 u107 107),(R Z7852 u52 52),(R (R Z543 u76 76) u107 107)⟩,⟨Z1461,(R (R Z5355 u90 90) u100 100),Z1461,Z1461⟩,⟨(R u62 Z2351 62),Z6635,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3527,(R Z7213 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z705,(R Z4668 u112 112),Z705,Z705⟩,⟨Z1655,(R Z5479 u107 107),Z1655,Z1655⟩,⟨(R Z2611 u122 122),(R Z6798 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3724,Z7407,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4075 u100 100),(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5037 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1939,Z5641,Z1939,Z1939⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6918,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4306 u90 90),(R Z7750 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R (R Z5810 u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4488 u100 100) u112 112),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 Z1536 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6725 u68 68),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3589,Z7244,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5508 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6825 u68 68),Z2649,Z2649⟩,⟨Z3776,(R Z7449 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),Z7608,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z5082 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),(R (R Z5678 u100 100) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6980 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z387,Z4340,Z7787,Z387⟩,⟨Z1358,(R Z5185 u84 84),Z1358,Z1358⟩,⟨Z2207,(R (R Z5846 u112 112) u127 127),Z2207,Z2207⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩,⟨⟨Z644,Z4531,Z644,Z644⟩,⟨Z1590,(R (R Z5411 u90 90) u127 127),Z1590,Z1590⟩,⟨(R Z2477 u64 64),(R Z6749 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3619,(R Z7270 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4944 u90 90),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1761 u100 100),(R Z5551 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z6847 u28 28) u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3831,Z7479,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R Z7512 u28 28),(R u1 Z12 1)⟩,⟨Z864,(R Z4984 u112 112),Z864,Z864⟩,⟨Z1825,(R Z5587 u100 100),Z1825,Z1825⟩,⟨(R u56 Z2834 56),(R (R Z6879 u52 52) u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z284,(R Z4171 u84 84),(R Z7693 u28 28),Z284⟩,⟨(R u7 Z1146 7),(R (R Z5108 u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z5723 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7040,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u106 Z484 106),Z4400,(R Z7828 u52 52),(R u106 Z484 106)⟩,⟨Z1390,(R (R Z5339 u90 90) u127 127),Z1390,Z1390⟩,⟨Z2316,Z6281,Z2316,Z2316⟩,⟨Z3501,Z7197,Z3501,Z3501⟩⟩,⟨⟨Z683,Z4630,Z683,Z683⟩,⟨Z1640,(R (R Z5453 u100 100) u127 127),Z1640,Z1640⟩,⟨(R Z2585 u54 54),(R (R Z6783 u28 28) u68 68),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3672,(R Z7355 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3971 u127 127),Z7541,(R u65 Z28 65)⟩,⟨Z921,Z5007,Z921,Z921⟩,⟨(R u117 Z1905 117),(R Z5620 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2945 57),Z6896,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4271 u90 90),(R Z7736 u28 28),(R u71 Z322 71)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5790 u107 107),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3317,Z7078,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z548 12),Z4462,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1472 u30 30),(R (R Z5361 u90 90) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2364 62),Z6679,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3533,Z7223,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z714 7),Z4675,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨Z2632,(R Z6803 u68 68),Z2632,Z2632⟩,⟨Z3739,Z7419,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u107 107),(R Z7588 u28 28),(R u65 Z67 65)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨(R Z1949 u54 54),(R Z5652 u127 127),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z3020 57),Z6948,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4311 u90 90) u127 127),(R Z7754 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2171 106),(R Z5821 u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z4495 u100 100),Z620,Z620⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6733 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3595,(R Z7250 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z751 71),(R Z4913 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5516,Z1706,Z1706⟩,⟨Z2658,(R Z6832 u68 68),Z2658,Z2658⟩,⟨Z3784,(R Z7459 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4132 u84 84),Z7623,(R u12 Z158 12)⟩,⟨(R u22 Z1082 22),(R Z5088 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1977,(R Z5682 u100 100),Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6990 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4351,Z7798,(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R Z5316 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R Z5862 u127 127),Z2242,Z2242⟩,⟨Z3433,Z7155,Z3433,Z3433⟩⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨(R Z1602 u127 127),(R Z5424 u112 112),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2507,(R Z6753 u68 68),Z2507,Z2507⟩,⟨Z3641,(R Z7276 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4950 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1770,(R (R Z5558 u107 107) u127 127),Z1770,Z1770⟩,⟨(R u117 Z2749 117),(R Z6853 u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3839,(R Z7484 u52 52),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,Z7516,(R u1 Z16 1)⟩,⟨(R u22 Z877 22),(R Z4990 u127 127),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1833,(R Z5592 u100 100),Z1833,Z1833⟩,⟨(R (R Z2876 u120 120) u127 127),Z6884,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4186 u84 84) u127 127),(R Z7703 u52 52),Z295⟩,⟨(R u71 Z1161 71),(R (R Z5115 u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3189 62),Z7044,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u12 Z497 12),Z4415,Z7837,(R u12 Z497 12)⟩,⟨Z1427,(R Z5344 u90 90),Z1427,Z1427⟩,⟨Z2321,Z6383,Z2321,Z2321⟩,⟨Z3508,Z7201,Z3508,Z3508⟩⟩,⟨⟨Z690,(R Z4646 u127 127),Z690,Z690⟩,⟨Z1644,Z5458,Z1644,Z1644⟩,⟨Z2596,(R Z6790 u68 68),Z2596,Z2596⟩,⟨Z3689,(R Z7381 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4059 u90 90),(R Z7550 u52 52),(R u65 Z32 65)⟩,⟨Z940,(R Z5023 u107 107),Z940,Z940⟩,⟨Z1919,Z5626,Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4282 u90 90),(R Z7741 u28 28),(R u71 Z327 71)⟩,⟨(R u56 Z1202 56),(R (R Z5139 u84 84) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5796 u107 107) u112 112),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z555 12),(R Z4467 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1487,(R (R Z5366 u90 90) u112 112),Z1487,Z1487⟩,⟨Z2404,(R Z6714 u68 68),Z2404,Z2404⟩,⟨Z3566,(R Z7228 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),Z4703,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5489 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2640,(R Z6810 u68 68),Z2640,Z2640⟩,⟨Z3758,Z7428,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4096 u112 112),(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5073 u84 84) u90 90),Z982,Z982⟩,⟨Z1954,(R Z5657 u100 100),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6955,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z5171 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5827 u127 127),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3380,(R Z7126 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z626,(R (R Z4512 u100 100) u127 127),Z626,Z626⟩,⟨Z1568,(R (R Z5397 u90 90) u112 112),Z1568,Z1568⟩,⟨Z2459,(R Z6737 u68 68),Z2459,Z2459⟩,⟨Z3610,(R Z7254 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z771 12),(R Z4919 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1736 u42 42),(R Z5526 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,(R (R Z6839 u28 28) u68 68),Z2662,Z2662⟩,⟨Z3823,Z7465,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,(R Z4140 u84 84),(R Z7632 u52 52),Z194⟩,⟨(R (R u22 Z1099 22) u54 54),(R (R Z5093 u84 84) u107 107),(R (R u22 Z1099 22) u54 54),(R (R u22 Z1099 22) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z5688 u100 100) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3105,(R Z6998 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R Z7806 u52 52),(R u65 Z422 65)⟩,⟨Z1373,(R Z5321 u90 90),Z1373,Z1373⟩,⟨Z2250,Z6029,Z2250,Z2250⟩,⟨Z3445,Z7164,Z3445,Z3445⟩⟩,⟨⟨Z654,(R (R Z4594 u107 107) u112 112),Z654,Z654⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6757 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3647,(R Z7285 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z825 1),(R Z4957 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R Z6859 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3859,Z7489,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7520 u52 52),(R u65 Z20 65)⟩,⟨(R u22 Z882 22),(R (R Z4995 u100 100) u112 112),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1871,(R Z5599 u107 107),Z1871,Z1871⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6888,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4256 u90 90),Z7713,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5120 u84 84) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z5736 u112 112),Z2041,Z2041⟩,⟨(R u126 Z3208 126),(R Z7051 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z519,(R Z4422 u100 100),(R Z7846 u52 52),Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5350 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6411 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3515,(R Z7205 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z701 u110 110),(R Z4654 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1651,(R Z5473 u107 107),Z1651,Z1651⟩,⟨Z2605,(R Z6794 u68 68),Z2605,Z2605⟩,⟨Z3716,Z7398,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4067,Z7561,(R u1 Z37 1)⟩,⟨Z954,Z5030,Z954,Z954⟩,⟨Z1928,(R Z5632 u112 112),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4291 u90 90),(R Z7745 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5143 u84 84),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u57 Z2102 57),(R Z5802 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4478 u100 100) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1497 u125 125),(R (R Z5372 u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2413,(R Z6719 u68 68),Z2413,Z2413⟩,⟨Z3572,Z7235,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z736 71),(R Z4731 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z6815 u68 68),Z2645,Z2645⟩,⟨Z3762,(R Z7444 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R Z7596 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5077 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1963,(R (R Z5672 u100 100) u107 107),Z1963,Z1963⟩,⟨(R u57 Z3034 57),(R Z6972 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),(R (R Z7768 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5177 u84 84) u112 112) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2196,(R Z5838 u112 112),Z2196,Z2196⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z632,Z4524,Z632,Z632⟩,⟨Z1579,(R Z5403 u90 90),Z1579,Z1579⟩,⟨Z2467,(R Z6743 u68 68),Z2467,Z2467⟩,⟨Z3615,Z7261,Z3615,Z3615⟩⟩,⟨⟨Z782,(R Z4939 u90 90),Z782,Z782⟩,⟨(R u106 Z1755 106),Z5534,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,(R (R Z6843 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3827,Z7471,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7641 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5097 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5696 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z7018,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z430 65),Z4379,Z7812,(R u65 Z430 65)⟩,⟨Z1378,(R Z5327 u90 90),Z1378,Z1378⟩,⟨(R u12 Z2260 12),Z6081,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩,⟨⟨Z667,(R Z4603 u107 107),Z667,Z667⟩,⟨(R (R Z1631 u28 28) u64 64),Z5441,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6761 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7290 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R Z4967 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),(R Z5570 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6865 u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3863,Z7494,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7503,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4979 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5579,Z1820,Z1820⟩,⟨Z2825,(R Z6875 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4163 u84 84) u112 112),(R Z7689 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R Z5104 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z5717 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u122 122),(R Z7036 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z452 12),Z4391,Z7824,(R u12 Z452 12)⟩,⟨Z1386,(R Z5334 u90 90),Z1386,Z1386⟩,⟨Z2299,(R Z6195 u28 28),Z2299,Z2299⟩,⟨Z3469,Z7191,Z3469,Z3469⟩⟩,⟨⟨Z679,(R Z4623 u112 112),Z679,Z679⟩,⟨Z1637,(R Z5448 u100 100),Z1637,Z1637⟩,⟨Z2570,(R Z6779 u68 68),Z2570,Z2570⟩,⟨Z3666,Z7309,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3927 u100 100),(R Z7528 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5004,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5617 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4266 u90 90) u100 100),Z7727,(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5127 u84 84) u100 100),Z1182,Z1182⟩,⟨Z2048,Z5745,Z2048,Z2048⟩,⟨(R Z3234 u64 64),Z7073,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4439,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2356 62),Z6673,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3528,Z7216,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4670 u112 112) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,(R (R Z5480 u107 107) u127 127),Z1656,Z1656⟩,⟨(R Z2612 u122 122),(R Z6799 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3733,(R Z7409 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4076 u100 100),Z7581,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z5040 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u54 54),(R Z5642 u127 127),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4307 u90 90),(R Z7751 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5159 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R (R Z5816 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7102,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4490 u100 100),Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6726 u68 68),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3591,Z7245,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4909 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5509 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R (R Z6827 u52 52) u68 68),Z2652,Z2652⟩,⟨Z3778,(R Z7450 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4128 u84 84) u90 90),Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u86 86),(R (R Z5083 u84 84) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1974 u110 110),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,(R Z6982 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u112 112),(R Z7792 u52 52),(R u1 Z389 1)⟩,⟨Z1361,(R (R Z5186 u84 84) u127 127),Z1361,Z1361⟩,⟨Z2209,(R (R Z5852 u112 112) u127 127),Z2209,Z2209⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩,⟨⟨Z646,Z4535,Z646,Z646⟩,⟨Z1591,(R (R Z5417 u90 90) u127 127),Z1591,Z1591⟩,⟨(R Z2478 u64 64),(R Z6750 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,Z7273,Z3620,Z3620⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4945 u90 90) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1765,(R (R Z5552 u107 107) u112 112),Z1765,Z1765⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6849 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3832,Z7480,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,Z7513,(R u1 Z13 1)⟩,⟨Z866,Z4985,Z866,Z866⟩,⟨Z1827,(R (R Z5589 u100 100) u107 107),Z1827,Z1827⟩,⟨(R Z2851 u53 53),(R Z6880 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z288,(R Z4182 u84 84),(R Z7694 u28 28),Z288⟩,⟨(R u7 Z1148 7),(R Z5109 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u107 107) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7041,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4402,(R Z7830 u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R (R Z5340 u90 90) u100 100),Z1391,Z1391⟩,⟨Z2318,(R Z6309 u28 28),Z2318,Z2318⟩,⟨Z3503,Z7198,Z3503,Z3503⟩⟩,⟨⟨Z684,Z4631,Z684,Z684⟩,⟨Z1641,(R Z5455 u107 107),Z1641,Z1641⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6786 u68 68),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3675,(R Z7357 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4049 u84 84),(R Z7544 u52 52),(R u65 Z29 65)⟩,⟨Z926,Z5010,Z926,Z926⟩,⟨(R u117 Z1909 117),(R Z5623 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4278 u90 90) u107 107),(R Z7738 u28 28),(R u71 Z324 71)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R (R Z5132 u84 84) u100 100),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5791 u107 107),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3318,(R Z7080 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z550 12),Z4463,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1481,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1481,Z1481⟩,⟨(R u62 Z2368 62),(R Z6681 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5486,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),(R (R Z6804 u52 52) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3741,Z7420,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨Z971,(R Z5046 u127 127),Z971,Z971⟩,⟨(R Z1950 u54 54),(R (R Z5654 u100 100) u107 107),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z3021 57),(R Z6949 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4312 u90 90) u127 127),(R Z7759 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5165 u84 84) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),(R (R Z5822 u112 112) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3372,Z7114,Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4506 u100 100),Z621,Z621⟩,⟨Z1557,(R Z5392 u90 90),Z1557,Z1557⟩,⟨Z2455,(R Z6734 u68 68),Z2455,Z2455⟩,⟨Z3596,(R Z7251 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z754,(R (R Z4914 u84 84) u112 112),Z754,Z754⟩,⟨Z1712,Z5519,Z1712,Z1712⟩,⟨Z2659,(R Z6834 u68 68),Z2659,Z2659⟩,⟨Z3787,Z7461,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4135 u84 84),(R Z7625 u52 52),(R u12 Z159 12)⟩,⟨(R u22 Z1088 22),(R Z5089 u84 84),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u7 Z1981 7),(R Z5685 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6993 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4363,Z7799,(R u65 Z415 65)⟩,⟨Z1369,(R (R Z5318 u90 90) u107 107),Z1369,Z1369⟩,⟨Z2247,(R Z5868 u127 127),Z2247,Z2247⟩,⟨Z3434,(R Z7156 u52 52),Z3434,Z3434⟩⟩,⟨⟨Z651,(R Z4590 u107 107),Z651,Z651⟩,⟨(R Z1603 u127 127),Z5426,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩,⟨⟨Z811,(R (R Z4951 u90 90) u127 127),Z811,Z811⟩,⟨Z1773,(R Z5559 u112 112),Z1773,Z1773⟩,⟨(R u117 Z2755 117),(R (R Z6854 u52 52) u68 68),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3840,Z7485,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7517,(R u1 Z17 1)⟩,⟨Z878,(R Z4991 u100 100),Z878,Z878⟩,⟨Z1836,(R Z5593 u100 100),Z1836,Z1836⟩,⟨(R u56 Z2888 56),Z6885,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4187 u84 84) u127 127),Z7705,(R Z296 u86 86)⟩,⟨(R u71 Z1163 71),(R Z5116 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z7048,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4416,(R Z7838 u52 52),(R u12 Z499 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5345 u90 90) u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,Z6387,Z2334,Z2334⟩,⟨Z3509,Z7202,Z3509,Z3509⟩⟩,⟨⟨Z692,(R Z4647 u127 127),Z692,Z692⟩,⟨Z1646,Z5459,Z1646,Z1646⟩,⟨Z2598,(R (R Z6791 u52 52) u68 68),Z2598,Z2598⟩,⟨Z3690,(R Z7390 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u90 90),Z7557,(R u65 Z33 65)⟩,⟨Z941,(R Z5027 u107 107),Z941,Z941⟩,⟨Z1924,Z5627,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6903,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4283 u90 90),(R Z7742 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5140 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5797 u107 107) u112 112),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3324,(R Z7085 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z557 12),(R Z4470 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1490,(R Z5367 u90 90),Z1490,Z1490⟩,⟨Z2406,(R Z6716 u68 68),Z2406,Z2406⟩,⟨Z3568,Z7231,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z5492 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2642,(R Z6811 u68 68),Z2642,Z2642⟩,⟨Z3759,(R Z7434 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4097,(R Z7593 u28 28),(R Z87 u68 68)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5074 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1956,(R Z5658 u100 100),Z1956,Z1956⟩,⟨(R u57 Z3031 57),(R Z6957 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4322 u100 100),(R (R Z7764 u28 28) u52 52),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R Z5172 u84 84) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5830,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3382,(R Z7130 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4518 u107 107),Z628,Z628⟩,⟨Z1571,(R (R Z5398 u90 90) u112 112),Z1571,Z1571⟩,⟨Z2461,(R (R Z6738 u28 28) u68 68),Z2461,Z2461⟩,⟨Z3611,(R (R Z7255 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨Z773,(R (R Z4920 u84 84) u127 127),Z773,Z773⟩,⟨(R u106 Z1743 106),(R Z5527 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2663,(R (R Z6840 u28 28) u68 68),Z2663,Z2663⟩,⟨Z3824,(R Z7466 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4142 u84 84) u100 100),(R Z7633 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),(R Z5094 u84 84),(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5691 u100 100) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,(R (R Z6999 u28 28) u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),(R Z4374 u100 100),Z7808,(R u65 Z424 65)⟩,⟨Z1375,(R Z5322 u90 90),Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z6031,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3446,(R Z7165 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R Z4595 u107 107) u112 112),Z657,Z657⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6758 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7287,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z827 1),Z4958,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,(R Z5565 u127 127),Z1790,Z1790⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6860 u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3860,Z7490,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R Z7523 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4996 u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1893,Z5600,Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6889,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4259 u90 90),Z7714,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z5121 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),(R (R Z5737 u112 112) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7058 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z531,(R Z4424 u100 100),(R Z7848 u52 52),Z531⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5351 u90 90) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6455 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,Z7208,Z3519,Z3519⟩⟩,⟨⟨(R Z702 u110 110),(R Z4655 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1652,(R (R Z5474 u107 107) u112 112),Z1652,Z1652⟩,⟨(R Z2607 u122 122),(R Z6795 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3718,Z7399,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R Z7562 u52 52),(R u1 Z38 1)⟩,⟨Z956,Z5034,Z956,Z956⟩,⟨Z1931,(R Z5633 u112 112),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6910,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4292 u90 90),(R (R Z7746 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5146 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5805 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3333,(R Z7093 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4479 u100 100) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1498 u125 125),(R (R Z5382 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,(R Z6720 u68 68),Z2418,Z2418⟩,⟨Z3574,(R Z7238 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4905 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5498 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R (R Z6816 u52 52) u68 68),Z2646,Z2646⟩,⟨Z3763,(R Z7445 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R Z7603 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1966,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1966,Z1966⟩,⟨(R u121 Z3046 121),Z6973,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4336 u107 107),Z7777,(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5178 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2198,(R Z5841 u112 112),Z2198,Z2198⟩,⟨Z3388,(R (R Z7135 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z635,(R Z4526 u112 112),Z635,Z635⟩,⟨Z1580,(R Z5406 u90 90),Z1580,Z1580⟩,⟨Z2469,(R Z6744 u68 68),Z2469,Z2469⟩,⟨Z3616,Z7265,Z3616,Z3616⟩⟩,⟨⟨Z787,(R (R Z4940 u90 90) u100 100),Z787,Z787⟩,⟨(R u106 Z1756 106),(R Z5535 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6844 u28 28) u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3828,(R Z7472 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4155 u84 84) u107 107),(R Z7646 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3116,(R Z7020 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R Z7813 u52 52),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5328 u90 90) u100 100),Z1379,Z1379⟩,⟨(R u12 Z2261 12),Z6083,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3454,(R Z7178 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z670,(R Z4614 u107 107),Z670,Z670⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5443 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6762 u52 52) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z7297 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),Z4971,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5571 u112 112) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6866 u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3864,Z7496,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7508,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4982 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5580 u127 127),Z1822,Z1822⟩,⟨(R u56 Z2830 56),(R (R Z6876 u52 52) u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4167 u84 84),(R Z7690 u28 28),(R u22 Z267 22)⟩,⟨(R u7 Z1143 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R (R Z5718 u107 107) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u122 122),Z7037,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 Z454 12),Z4392,(R Z7825 u52 52),(R u12 Z454 12)⟩,⟨Z1388,(R Z5335 u90 90),Z1388,Z1388⟩,⟨Z2310,Z6215,Z2310,Z2310⟩,⟨Z3498,(R Z7192 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z680,(R Z4624 u112 112),Z680,Z680⟩,⟨Z1638,(R Z5449 u100 100),Z1638,Z1638⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6780 u68 68),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3668,(R Z7322 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3931,(R (R Z7529 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5005 u112 112),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1902,(R (R Z5618 u107 107) u112 112),Z1902,Z1902⟩,⟨(R u57 Z2942 57),Z6894,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4267 u90 90) u100 100),(R Z7730 u52 52),(R u71 Z320 71)⟩,⟨(R u22 Z1183 22),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u56 Z2049 56),(R Z5752 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3303 126),Z7075,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4443 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5357 u90 90) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2358 62),Z6675,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3530,(R Z7217 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4671 u112 112) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R Z5481 u112 112),Z1657,Z1657⟩,⟨Z2613,(R Z6801 u68 68),Z2613,Z2613⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4086 u107 107),Z7584,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5041 u112 112) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1946,Z5645,Z1946,Z1946⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u90 90),(R (R Z7752 u28 28) u52 52),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R (R Z5160 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2164 106),(R Z5817 u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3351,Z7104,Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4492 u100 100),Z609,Z609⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z6729 u52 52) u68 68),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3593,(R Z7248 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5512 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R (R Z6829 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3780,(R (R Z7451 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4130 u84 84),Z7614,(R u12 Z155 12)⟩,⟨(R u22 Z1077 22),(R (R Z5086 u84 84) u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1975 u110 110),(R (R Z5680 u100 100) u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6983,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4343 u112 112),(R Z7794 u52 52),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5192 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨Z3428,Z7153,Z3428,Z3428⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨Z1600,(R Z5419 u100 100),Z1600,Z1600⟩,⟨(R Z2479 u64 64),(R Z6751 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3633,Z7274,Z3633,Z3633⟩⟩,⟨⟨(R Z808 u112 112),(R Z4946 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1767,(R Z5554 u107 107),Z1767,Z1767⟩,⟨(R u117 Z2746 117),(R Z6851 u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3833,(R Z7481 u52 52),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,Z7514,(R u1 Z14 1)⟩,⟨(R u22 Z869 22),Z4986,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1829,(R Z5590 u100 100),Z1829,Z1829⟩,⟨(R u117 Z2863 117),(R (R Z6881 u52 52) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z291,(R Z4183 u84 84),(R (R Z7695 u28 28) u52 52),Z291⟩,⟨(R u7 Z1149 7),(R Z5113 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5725 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7042,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,Z4403,(R Z7832 u52 52),Z493⟩,⟨Z1392,(R Z5341 u90 90),Z1392,Z1392⟩,⟨Z2319,Z6329,Z2319,Z2319⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩,⟨⟨Z686,Z4643,Z686,Z686⟩,⟨Z1642,Z5456,Z1642,Z1642⟩,⟨Z2589,(R Z6788 u68 68),Z2589,Z2589⟩,⟨Z3677,(R Z7359 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4051 u84 84),Z7547,(R u65 Z30 65)⟩,⟨Z932,(R Z5021 u107 107),Z932,Z932⟩,⟨(R u117 Z1911 117),(R (R Z5624 u107 107) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4279 u90 90) u107 107),(R (R Z7739 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u56 (R u22 Z1198 22) 56),(R (R Z5136 u84 84) u100 100),(R u56 (R u22 Z1198 22) 56),(R u56 (R u22 Z1198 22) 56)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5794 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z551 12),Z4464,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1484,(R (R Z5364 u90 90) u107 107),Z1484,Z1484⟩,⟨Z2401,(R Z6683 u52 52),Z2401,Z2401⟩,⟨Z3563,(R Z7225 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5487 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z6807 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,(R Z7421 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨Z973,Z5049,Z973,Z973⟩,⟨Z1951,(R Z5655 u100 100),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6950,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4314,(R Z7760 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5166 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5823,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z623,(R Z4508 u100 100),Z623,Z623⟩,⟨Z1560,(R Z5395 u90 90),Z1560,Z1560⟩,⟨Z2456,(R Z6735 u68 68),Z2456,Z2456⟩,⟨Z3608,(R Z7252 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z758,(R Z4915 u84 84),Z758,Z758⟩,⟨Z1724,(R (R Z5523 u100 100) u107 107),Z1724,Z1724⟩,⟨Z2660,(R Z6835 u68 68),Z2660,Z2660⟩,⟨Z3789,Z7463,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4136 u84 84),Z7627,(R u12 Z161 12)⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z5090 u84 84) u100 100),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5686 u100 100) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3103,(R Z6995 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u127 127),Z7800,(R u65 Z418 65)⟩,⟨Z1370,(R Z5319 u90 90),Z1370,Z1370⟩,⟨Z2248,(R Z5971 u68 68),Z2248,Z2248⟩,⟨Z3437,Z7158,Z3437,Z3437⟩⟩,⟨⟨Z652,(R Z4591 u107 107),Z652,Z652⟩,⟨(R Z1604 u127 127),Z5429,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2521 57),(R Z6755 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7283,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z4954 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z5560,Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R Z6856 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3854,(R Z7486 u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7518,(R u1 Z18 1)⟩,⟨Z879,(R (R Z4993 u100 100) u107 107),Z879,Z879⟩,⟨(R Z1839 u52 52),(R Z5596 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6886,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4254 u90 90),Z7707,(R Z297 u86 86)⟩,⟨(R u71 Z1165 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2033 56),(R Z5732 u112 112),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 Z3201 126),Z7049,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4418 u127 127),Z7843,(R u12 Z500 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z6395 u52 52),Z2336,Z2336⟩,⟨Z3510,Z7203,Z3510,Z3510⟩⟩,⟨⟨Z695,(R Z4648 u127 127),Z695,Z695⟩,⟨Z1649,Z5462,Z1649,Z1649⟩,⟨Z2599,(R Z6792 u68 68),Z2599,Z2599⟩,⟨Z3691,Z7392,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4063,Z7558,(R u65 Z34 65)⟩,⟨Z942,(R (R Z5028 u107 107) u127 127),Z942,Z942⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6905,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4284 u90 90),(R Z7743 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5141 u84 84) u112 112),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2083,(R (R Z5800 u107 107) u112 112),Z2083,Z2083⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z559 12),(R Z4471 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1495 u125 125),(R Z5368 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,(R Z6717 u68 68),Z2407,Z2407⟩,⟨Z3569,Z7233,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z4706 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R (R Z5493 u112 112) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2643,(R Z6813 u68 68),Z2643,Z2643⟩,⟨Z3760,Z7440,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4099,(R Z7594 u28 28),Z88⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5075 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1957,(R Z5661 u100 100),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4324 u100 100),(R Z7765 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5173 u84 84) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5831 u127 127),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4519 u107 107),Z629,Z629⟩,⟨Z1572,(R (R Z5401 u90 90) u112 112),Z1572,Z1572⟩,⟨Z2463,(R Z6739 u68 68),Z2463,Z2463⟩,⟨Z3613,(R Z7256 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z4937 u90 90),Z774,Z774⟩,⟨Z1744,(R Z5530 u100 100),Z1744,Z1744⟩,⟨Z2664,(R (R Z6841 u28 28) u68 68),Z2664,Z2664⟩,⟨Z3825,Z7469,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4146 u84 84),Z7634,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R Z5095 u84 84) u112 112),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,Z7009,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),(R Z4375 u100 100),Z7809,(R u65 Z427 65)⟩,⟨Z1376,(R Z5325 u90 90),Z1376,Z1376⟩,⟨(R u12 Z2252 12),Z6057,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3447,Z7167,Z3447,Z3447⟩⟩,⟨⟨Z663,(R (R Z4596 u107 107) u112 112),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5436 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6759 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7288 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R Z4959 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5566 u112 112),Z1791,Z1791⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6861 u52 52) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3861,(R Z7491 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R Z7524 u28 28),(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4997 u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5601 u112 112),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2938 57),Z6890,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u90 90),Z7715,(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5122 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),Z5738,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3231,Z7069,Z3231,Z3231⟩⟩,⟨⟨(R Z540 u76 76),Z4427,(R Z7849 u52 52),(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5352 u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6515,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3522,Z7210,Z3522,Z3522⟩⟩,⟨⟨(R Z703 u110 110),(R Z4666 u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1653,(R Z5475 u107 107),Z1653,Z1653⟩,⟨(R Z2608 u122 122),(R (R Z6796 u28 28) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3719,Z7400,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R Z7564 u52 52),(R u1 Z39 1)⟩,⟨Z958,(R Z5035 u127 127),Z958,Z958⟩,⟨Z1935,(R (R Z5637 u112 112) u127 127),Z1935,Z1935⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6912,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4294 u90 90),(R Z7748 u28 28),(R u71 Z333 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R Z5147 u84 84) u127 127),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5806 u107 107) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,Z7094,Z3335,Z3335⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4482 u100 100),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1499 u125 125),(R (R (R Z5383 u90 90) u107 107) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2425,(R (R Z6721 u28 28) u68 68),Z2425,Z2425⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),(R Z4906 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,(R Z6818 u68 68),Z2647,Z2647⟩,⟨Z3764,(R Z7446 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4118 u127 127),Z7605,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5080 u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R (R Z5674 u100 100) u107 107),Z1969,Z1969⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4338,Z7778,(R u71 Z370 71)⟩,⟨Z1341,(R Z5181 u84 84),Z1341,Z1341⟩,⟨Z2200,(R (R Z5842 u112 112) u127 127),Z2200,Z2200⟩,⟨Z3390,Z7141,Z3390,Z3390⟩⟩,⟨⟨Z638,(R Z4527 u112 112),Z638,Z638⟩,⟨Z1581,(R (R Z5407 u90 90) u127 127),Z1581,Z1581⟩,⟨Z2472,(R (R Z6746 u52 52) u68 68),Z2472,Z2472⟩,⟨Z3617,Z7267,Z3617,Z3617⟩⟩,⟨⟨Z798,(R Z4941 u90 90),Z798,Z798⟩,⟨Z1757,Z5536,Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6845 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3829,Z7474,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4156 u84 84) u107 107),(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5101 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5700 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,(R Z7025 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z436,(R Z4386 u107 107),(R Z7815 u52 52),Z436⟩,⟨Z1381,(R (R Z5331 u90 90) u107 107),Z1381,Z1381⟩,⟨(R u12 Z2262 12),Z6089,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3455,Z7181,Z3455,Z3455⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4618 u107 107) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1633,(R (R Z5445 u100 100) u107 107),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6763 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3661,Z7302,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z4972 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5572,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6867 u52 52) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3866,Z7497,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R Z7510 u52 52),(R u1 Z11 1)⟩,⟨Z859,Z4983,Z859,Z859⟩,⟨Z1823,(R Z5586 u127 127),Z1823,Z1823⟩,⟨(R u56 Z2833 56),(R Z6878 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z269,(R Z4168 u84 84),(R Z7692 u28 28),Z269⟩,⟨(R u7 Z1145 7),(R Z5107 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5719 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3123 u122 122),Z7038,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4396 u112 112),Z7827,(R u106 Z473 106)⟩,⟨Z1389,(R Z5338 u90 90),Z1389,Z1389⟩,⟨Z2313,(R Z6255 u28 28),Z2313,Z2313⟩,⟨Z3500,Z7195,Z3500,Z3500⟩⟩,⟨⟨Z681,Z4627,Z681,Z681⟩,⟨Z1639,(R Z5452 u100 100),Z1639,Z1639⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6782 u68 68),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3670,(R Z7354 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3939 u107 107),Z7539,(R u65 Z27 65)⟩,⟨Z917,Z5006,Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z5619 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2944 57),Z6895,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4268 u90 90) u100 100),(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R u22 Z1193 22),(R (R Z5130 u84 84) u100 100),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2052,(R (R Z5789 u107 107) u112 112),Z2052,Z2052⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),Z7077,(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z547 12),Z4451,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1471 u30 30),(R (R Z5358 u90 90) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2362 62),Z6677,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4672 u112 112) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z5482,Z1658,Z1658⟩,⟨Z2629,(R Z6802 u68 68),Z2629,Z2629⟩,⟨Z3737,(R Z7413 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4087 u107 107),(R Z7586 u52 52),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z5042,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u54 54),(R Z5646 u127 127),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z3019 57),(R Z6936 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4310 u90 90) u127 127),(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),(R Z5818 u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4494 u100 100),Z615,Z615⟩,⟨Z1553,(R (R Z5390 u90 90) u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6731 u68 68),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3594,(R Z7249 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4912 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5514 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z6831 u68 68),Z2657,Z2657⟩,⟨Z3783,(R Z7452 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4131 u84 84),Z7615,(R u12 Z156 12)⟩,⟨(R u22 Z1079 22),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1976 u110 110),(R Z5681 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6988,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4344 u112 112),(R Z7796 u52 52),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5315 u90 90) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,(R Z5856 u127 127),Z2212,Z2212⟩,⟨Z3430,Z7154,Z3430,Z3430⟩⟩,⟨⟨Z649,Z4547,Z649,Z649⟩,⟨(R Z1601 u127 127),Z5420,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2480 u64 64),(R Z6752 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3635,Z7275,Z3635,Z3635⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4947 u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1768,(R Z5557 u107 107),Z1768,Z1768⟩,⟨(R u117 Z2748 117),(R Z6852 u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3835,Z7483,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7515,(R u1 Z15 1)⟩,⟨(R u22 Z875 22),Z4989,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1831,(R (R Z5591 u100 100) u112 112),Z1831,Z1831⟩,⟨(R u117 Z2864 117),(R (R Z6883 u52 52) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4184 u84 84),(R Z7696 u28 28),(R Z294 u86 86)⟩,⟨(R u71 Z1158 71),(R (R Z5114 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3182 62),(R Z7043 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z496 12),Z4404,(R Z7835 u52 52),(R u12 Z496 12)⟩,⟨Z1393,(R (R Z5343 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2320,Z6331,Z2320,Z2320⟩,⟨Z3506,(R Z7200 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1643,(R Z5457 u112 112),Z1643,Z1643⟩,⟨Z2590,(R Z6789 u68 68),Z2590,Z2590⟩,⟨Z3679,(R Z7375 u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),Z7548,(R u65 Z31 65)⟩,⟨Z938,(R (R Z5022 u107 107) u112 112),Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z5625 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2948 57),(R Z6899 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4280 u90 90) u107 107),(R Z7740 u28 28),(R u71 Z326 71)⟩,⟨(R u56 Z1200 56),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5795 u107 107) u127 127),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3320,Z7083,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z553 12),(R Z4466 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1485,(R Z5365 u90 90),Z1485,Z1485⟩,⟨Z2402,(R Z6713 u68 68),Z2402,Z2402⟩,⟨Z3564,Z7227,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R Z4691 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5488 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3756,(R Z7424 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4095 u112 112),(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨Z976,(R Z5056 u127 127),Z976,Z976⟩,⟨Z1953,(R (R Z5656 u100 100) u112 112),Z1953,Z1953⟩,⟨(R u57 Z3029 57),Z6954,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4315,(R (R Z7761 u28 28) u52 52),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z5170 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5826,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3375,Z7123,Z3375,Z3375⟩⟩,⟨⟨Z625,(R (R Z4510 u100 100) u127 127),Z625,Z625⟩,⟨Z1566,(R (R Z5396 u90 90) u127 127),Z1566,Z1566⟩,⟨Z2458,(R Z6736 u68 68),Z2458,Z2458⟩,⟨Z3609,(R Z7253 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u12 Z770 12),(R Z4916 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1734 u42 42),(R (R Z5525 u100 100) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R (R Z6837 u52 52) u68 68),Z2661,Z2661⟩,⟨Z3822,Z7464,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z164,(R Z4139 u84 84),(R Z7630 u52 52),Z164⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),(R Z5091 u84 84),(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5687 u100 100) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3104,(R Z6996 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z421 65),(R Z4367 u127 127),(R Z7801 u52 52),(R u65 Z421 65)⟩,⟨Z1372,(R (R Z5320 u90 90) u112 112),Z1372,Z1372⟩,⟨(R u12 Z2249 12),(R Z6011 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3443,Z7163,Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4592 u107 107),Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5431 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6756 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7284,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5561,Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R Z6858 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3858,(R Z7488 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,Z7519,(R u65 Z19 65)⟩,⟨(R u22 Z881 22),(R Z4994 u100 100),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1844 u52 52),(R (R Z5597 u100 100) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6887,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4255 u90 90),Z7708,(R Z298 u86 86)⟩,⟨(R u71 Z1167 71),(R Z5119 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2036 56),(R Z5733 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3203 126),Z7050,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4419 u127 127),(R Z7844 u52 52),(R u12 Z503 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5347 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6409 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3512,Z7204,Z3512,Z3512⟩⟩,⟨⟨(R Z700 u110 110),(R Z4651 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1650,(R Z5463 u127 127),Z1650,Z1650⟩,⟨Z2602,(R Z6793 u68 68),Z2602,Z2602⟩,⟨Z3696,(R Z7393 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R Z7559 u52 52),(R u1 Z36 1)⟩,⟨Z943,(R Z5029 u112 112),Z943,Z943⟩,⟨Z1926,(R Z5631 u127 127),Z1926,Z1926⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4288 u90 90) u112 112),(R Z7744 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5142 u84 84),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u57 Z2095 57),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4477 u100 100) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1496 u125 125),(R Z5371 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2412,(R Z6718 u68 68),Z2412,Z2412⟩,⟨Z3570,Z7234,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),(R Z4707 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5494,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,(R Z6814 u68 68),Z2644,Z2644⟩,⟨Z3761,(R Z7442 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4103,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1962,(R (R Z5662 u100 100) u127 127),Z1962,Z1962⟩,⟨(R u57 Z3033 57),(R Z6969 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4327,(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5176 u84 84) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2194,(R Z5837 u127 127),Z2194,Z2194⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z631,Z4523,Z631,Z631⟩,⟨Z1574,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1574,Z1574⟩,⟨Z2465,(R Z6741 u68 68),Z2465,Z2465⟩,⟨Z3614,Z7258,Z3614,Z3614⟩⟩,⟨⟨(R u12 Z777 12),(R Z4938 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u106 Z1746 106),(R (R Z5531 u100 100) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,(R (R Z6842 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3826,Z7470,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4147 u84 84),Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),(R Z5096 u84 84),(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5693 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,Z7011,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z428 65),(R Z4376 u100 100),(R Z7810 u52 52),(R u65 Z428 65)⟩,⟨Z1377,(R (R Z5326 u90 90) u127 127),Z1377,Z1377⟩,⟨Z2259,Z6059,Z2259,Z2259⟩,⟨Z3449,(R Z7172 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z665,(R Z4602 u107 107),Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6760 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3653,Z7289,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5567 u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6864 u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3862,Z7492,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),(R Z7526 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5000 u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1895 u53 53),Z5602,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R Z7716 u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2046 56),Z5741,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z3232 u64 64),Z7071,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4434 u107 107),(R Z7851 u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z6551 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7211,Z3524,Z3524⟩⟩,⟨⟨(R Z704 u110 110),(R Z4667 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1654,(R Z5476 u107 107),Z1654,Z1654⟩,⟨(R Z2610 u122 122),(R Z6797 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3722,(R Z7401 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4074 u100 100),(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨Z961,(R Z5036 u112 112),Z961,Z961⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6913,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4295 u90 90),(R Z7749 u28 28),Z334⟩,⟨Z1235,(R (R Z5157 u84 84) u107 107),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5809 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4486 u100 100) u112 112),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u126 Z1530 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6722 u68 68),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3579,Z7243,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),(R Z4907 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5502 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6823 u68 68),Z2648,Z2648⟩,⟨Z3775,(R Z7448 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4126 u84 84) u90 90),Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R (R Z5675 u100 100) u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4339,(R Z7780 u52 52),(R Z386 u68 68)⟩,⟨Z1355,(R (R Z5182 u84 84) u127 127),Z1355,Z1355⟩,⟨Z2204,(R Z5845 u112 112),Z2204,Z2204⟩,⟨Z3424,(R Z7143 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z641,(R Z4528 u112 112),Z641,Z641⟩,⟨Z1582,(R Z5410 u90 90),Z1582,Z1582⟩,⟨(R Z2475 u64 64),(R Z6748 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3618,Z7268,Z3618,Z3618⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4943 u90 90) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1758 106),Z5540,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3830,(R Z7477 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4159 u84 84),(R Z7649 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5102 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R (R Z5701 u100 100) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u122 122),(R Z7029 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z440,(R Z4387 u107 107),(R Z7821 u52 52),Z440⟩,⟨Z1384,(R Z5332 u90 90),Z1384,Z1384⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6149,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3456,Z7188,Z3456,Z3456⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4619 u107 107) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1634,(R Z5446 u100 100),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6769 u28 28) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3663,(R Z7305 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z5575,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6872 u52 52) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3868,(R Z7499 u52 52),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38000 ok38000)
