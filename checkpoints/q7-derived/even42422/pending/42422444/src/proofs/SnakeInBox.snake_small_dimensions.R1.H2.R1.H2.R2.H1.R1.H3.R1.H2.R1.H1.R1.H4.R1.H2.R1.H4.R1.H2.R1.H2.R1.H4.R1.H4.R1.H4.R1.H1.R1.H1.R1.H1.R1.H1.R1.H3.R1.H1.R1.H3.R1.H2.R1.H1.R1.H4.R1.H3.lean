import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s39954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85767007469579) (lf 7453223277486374420500) (lf 57349)) (node (lf 127005875364007) (lf 981870486714236956) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 139646433067080) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 138001460822078) (lf 8121147447) (lf 8121147447))) (node (node (lf 9195012228) (lf 1026915279751708683) (lf 7969741119849947774998) (lf 9195012228)) (node (lf 7449468971) (lf 125351037075496) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 8486484175180238897236) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 693629111553441800) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 7114162187) (lf 972886377069330464) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1026915279751970860) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913024035) (lf 1130522262853320712) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 101164197412872) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651824268) (lf 85767007567900) (lf 909828291207708714) (lf 990895282651824268)) (node (lf 13624713411) (lf 100062672371766) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 137999715434528) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 6125057699778824273932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 85769020735499) (lf 7969786154746709934100) (lf 1204359)) (node (lf 10920940888539839889416) (lf 9371981903129110954012) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107619411) (lf 119853881704520) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 134704670769240) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 81000833945388945089052676) (lf 100064618528822) (lf 7969885235038023893014) (lf 81000833945388945089052676)) (node (lf 26941189365801) (lf 136347495612456) (lf 26941189365801) (lf 26941189365801)) (node (lf 12765570287955625000986) (lf 1117012562409111638) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 855758700152094728) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1117009265149542484) (lf 7969759141945038684196) (lf 819742003734659206)) (node (lf 4362592303) (lf 1144008871808516140) (lf 4362592303) (lf 4362592303)) (node (lf 13134568226422340206660) (lf 1103489670241091596) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309887) (lf 8191246156226359771144) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 774704904928591900) (lf 972881985465417790) (lf 14966579351)) (node (lf 125908377182341) (lf 105558217130048) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941677) (lf 1130500274499485732) (lf 1941677) (lf 1941677)) (node (lf 3457387) (lf 765688909446594572) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 9328721960) (lf 7969885233938512265236) (lf 2483134469)) (node (lf 59926672416811) (lf 864791188308672552) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544200349672429731908) (lf 1035944469373550668) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007277) (lf 7969624018563054534664) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 1035933474257109003) (lf 7305658335394219212826) (lf 1433739)) (node (lf 100067571941522) (lf 1144050653250650152) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241820701) (lf 9150621008329054142554) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 738665112659066888) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 1035947767908483083) (lf 7969885242734605287460) (lf 50029725442067)) (node (lf 140200551833759) (lf 864791188845625398) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029942616103) (lf 1130525562193559572) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490121) (lf 828743704692031500) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 7822284264148849655836) (lf 891817186803892286) (lf 15235063971)) (node (lf 13356253318) (lf 1144019866924712000) (lf 13356253318) (lf 13356253318)) (node (lf 1958125) (lf 137999850209318) (lf 1958125) (lf 1958125)) (node (lf 3424633) (lf 7453160227091591118868) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 136348770959400) (lf 792716001010778134) (lf 1105927)) (node (lf 130304007577741) (lf 1035933474257109032) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834291348) (lf 125351439925324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310388927) (lf 666607518621007880) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10403094675) (lf 125353654517832) (lf 972868784883023904) (lf 10403094675)) (node (lf 105015777091735) (lf 8486367059599694495788) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382577569822) (lf 1130485978969063432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457321) (lf 7305676339897124077576) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 1117019159478976519) (lf 101166210678822) (lf 15944730714125)) (node (lf 106115557171377) (lf 1144014369366540342) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 1130525562327777302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 6272586616372495335436) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 1144000075715379228) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123517960) (lf 9371927879724791709760) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635)) (node (lf 3408255) (lf 738671705165398036) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 954848888546885643) (lf 6494001592850987663380) (lf 286731)) (node (lf 1035927981531652230) (lf 1116978477548617756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285601153036) (lf 1035944469373550664) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798679) (lf 1103500669115629636) (lf 7986798679) (lf 7986798679))) (node (node (lf 221195) (lf 94565113888779) (lf 7969786155846221561878) (lf 221195)) (node (lf 11879702699) (lf 139646433067048) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 8486529211176512684116) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 6493947543058389352456) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747780) (lf 136348770959436) (lf 118754235842592) (lf 116558702747780)) (node (lf 16644571321) (lf 1144008871808434220) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 1130534357481406472) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 7453340364479616499720) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 1026906483658653724) (lf 855777394668585002) (lf 4228128799)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475754) (lf 16443179040) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424613) (lf 7969732107153134878732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 1144000075715018763) (lf 891813891221798932) (lf 1335435)) (node (lf 3154485291) (lf 819749693805658152) (lf 3154485291) (lf 3154485291)) (node (lf 6107586579) (lf 125351439925320) (lf 6107586579) (lf 6107586579)) (node (lf 136905775325369) (lf 138004682096744) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 774704907278172292) (lf 1035927979182309430) (lf 747682203089240090) (lf 774704907278172292)) (node (lf 35737416572945) (lf 119853881704488) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610379350171) (lf 1117018059967332438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 972852292208558088) (lf 3227927) (lf 3227927))) (node (node (lf 2214780937) (lf 119856096297046) (lf 7305703376888051138596) (lf 2214780937)) (node (lf 69823350956079) (lf 9150566939844758159404) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134568226422339960868) (lf 1130485979774369812) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3440961) (lf 909801898499457032) (lf 3440961) (lf 3440961))) (node (node (lf 4362346527) (lf 819740898920677404) (lf 972885284000301124) (lf 4362346527)) (node (lf 1026937276495052932) (lf 1026926274868215872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 101164465848332) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 9060401192) (lf 8191264177221939052564) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 981884780365135912) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200349672429617172) (lf 119852807929932) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1810621) (lf 666607513789169672) (lf 1810621) (lf 1810621))) (node (node (lf 95668115947654) (lf 1116998270033264704) (lf 891813891624452122) (lf 95668115947654)) (node (lf 20669825044) (lf 7822239236948668891180) (lf 20669825044) (lf 20669825044)) (node (lf 14832853149) (lf 9372063002007264231514) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 7010510420318724866056) (lf 3244321) (lf 3244321))) (node (node (lf 87421711769747) (lf 1117012563684425818) (lf 7453250308979743342630) (lf 87421711769747)) (node (lf 1144019871287591070) (lf 8486367065097252634678) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808136231) (lf 1130493676490096662) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7969660049559096819724) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 8486367050803601473564) (lf 891820485338775620) (lf 12013887651)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973843120) (lf 1130507971483648042) (lf 15973843120) (lf 15973843120)) (node (lf 3539321) (lf 693635708623208468) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 94567060275244) (lf 972859988789952534) (lf 581639)) (node (lf 8707709976289488486564) (lf 5100863528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 1117019159478976588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443547838) (lf 6124994647185017716744) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013756563) (lf 136347495497739) (lf 96764002959392) (lf 12013756563)) (node (lf 105015642841255) (lf 94563100852268) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070879) (lf 1130493675550572552) (lf 14967070879) (lf 14967070879)) (node (lf 3326251) (lf 765686710423339016) (lf 3326251) (lf 3326251))) (node (node (lf 10477894764999764770828) (lf 1144040757645852683) (lf 855775195645329446) (lf 10477894764999764770828)) (node (lf 106115624272048) (lf 100062672289846) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755017) (lf 1130493676758532122) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7231817308207136849932) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 1026906483658948636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 1035933474525855808) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056371) (lf 138001998348358) (lf 2056371) (lf 2056371)) (node (lf 126452897726475) (lf 101165002129428) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 7453232284685629177876) (lf 548899)) (node (lf 57727112241189) (lf 981870487788011548) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 119852807929928) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1103512763743715396) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 999900282413105174) (lf 1269899)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189211) (lf 9150621005030519259220) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326217) (lf 7453178234893030866952) (lf 3326217) (lf 3326217))) (node (node (lf 5838921751) (lf 981901273039798283) (lf 828753601907441700) (lf 5838921751)) (node (lf 172627486654490) (lf 8486457131592242069548) (lf 172627486654490) (lf 172627486654490)) (node (lf 1876069) (lf 1130488178260787212) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 8781505937789120135176) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 1144000075715117084) (lf 972878686393663536) (lf 6375596059)) (node (lf 46734412128323) (lf 1026920777712959542) (lf 46734412128323) (lf 46734412128323)) (node (lf 1941613) (lf 138001997414432) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 828753600296828940) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 94560953106443) (lf 101165002719252) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1117019159478976584) (lf 14295916691) (lf 14295916691)) (node (lf 136905573990584) (lf 630578716770140168) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 774704907278172292) (lf 1144014370239397942) (lf 891797393312579610) (lf 774704907278172292)) (node (lf 11215908654132681310224) (lf 125351439925288) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029609626) (lf 1144040757645852758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 6272631650169745866760) (lf 3408153) (lf 3408153))) (node (node (lf 5972959253) (lf 126453166162006) (lf 882806693040783396) (lf 5972959253)) (node (lf 8523341871) (lf 9150611975841031946284) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 1130494775867523092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 1071931485487693832) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 8043600157037493141532) (lf 1071965575314260038) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 1144019866924679232) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503584176538449985582) (lf 1130496976098770982) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391859) (lf 5682272796012252938260) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 125351036780555) (lf 999880488116797460) (lf 13221568645)) (node (lf 97318390292645) (lf 1116992771199516712) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 136347495612492) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826975227967) (lf 6493920521460625080328) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2214731785) (lf 116557292929096) (lf 972862188887408666) (lf 2214731785)) (node (lf 65424633159703) (lf 819749697295401004) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 9372063007504822370404) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 7969741112153366380552) (lf 3309861) (lf 3309861))) (node (node (lf 8043492070650799079562) (lf 1035953267949748324) (lf 7969786164642314584102) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 100060658991158) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 134702523662358) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 5682272791614206427148) (lf 3457357) (lf 3457357))) (node (node (lf 6778298403) (lf 85767007830044) (lf 972886378143219782) (lf 6778298403)) (node (lf 48933166964745) (lf 1035933474257289280) (lf 48933166964745) (lf 48933166964745)) (node (lf 203417570787410) (lf 1130514568553513002) (lf 203417570787410) (lf 203417570787410)) (node (lf 3391869) (lf 6493947549655459119124) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1630343) (lf 94567328743468) (lf 6493992586751244533782) (lf 1630343)) (node (lf 8707709976289488437388) (lf 125351037042728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215052822) (lf 1144050653250650188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 7010438362724686807048) (lf 3219847) (lf 3219847))) (node (node (lf 5704425491) (lf 9060401228) (lf 118759604551712) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1026915279751938092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 134702523547656) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 7969786148149640167432) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 139647037456490) (lf 8781559997477323096102) (lf 86322065875085)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738601) (lf 138001058578458) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 747674506507845644) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 1144000075715411996) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 9372062987713613070400) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 16845832296) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 774704900767711243) (lf 909808493555613716) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 1204357) (lf 1035913685262712860) (lf 828755799856988180) (lf 1204357)) (node (lf 26940786647049) (lf 9150611967044938924060) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 136347495612488) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143965709) (lf 100064886849590) (lf 7969876227838769135638) (lf 42333143965709)) (node (lf 16040452263) (lf 119852807929896) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905947) (lf 9372062998708729348180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 738665108095631368) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 7969741127546529169444) (lf 819742003734659206)) (node (lf 12684992669) (lf 981879282807259180) (lf 12684992669) (lf 12684992669)) (node (lf 55531981545509) (lf 1130496974353940492) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473723) (lf 8191237149027105013768) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 891809490222497840) (lf 10671579287)) (node (lf 55531042086981) (lf 9150620988537844842550) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 16845176864) (lf 7315693645) (lf 7315693645)) (node (lf 3342697) (lf 747674510937079820) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 105557411561479) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 95668988559498) (lf 1035922479140667432) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 1144050653250650184) (lf 1744981) (lf 1744981)) (node (lf 25502253148) (lf 6493884492663606050824) (lf 25502253148) (lf 25502253148))) (node (node (lf 385055) (lf 954868679756480523) (lf 6272640667264605274138) (lf 385055)) (node (lf 12953460909) (lf 1117019159478976552) (lf 12953460909) (lf 12953460909)) (node (lf 6241869909) (lf 1026940568922259546) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 7231862342004387381256) (lf 3277083) (lf 3277083))) (node (node (lf 1261056276323008520) (lf 136348770959446) (lf 101166076461092) (lf 1261056276323008520)) (node (lf 140200686117047) (lf 9371981911925203976236) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 138001058529300) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 6051198665889813790732) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 9150404801462079504412) (lf 122058139566174) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1026926274868248640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 1130507971215212582) (lf 16040911023) (lf 16040911023)) (node (lf 3539315) (lf 6493929535256949604372) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074183301) (lf 9060565032) (lf 7305604289999667413014) (lf 11074183301)) (node (lf 95119232770189) (lf 954868679756480552) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 119853881704524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640382) (lf 7305577260705321746440) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111379) (lf 119856096297032) (lf 972867685371379744) (lf 1812111379)) (node (lf 105015777091763) (lf 7822284272944942678060) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451359) (lf 1130480481410842632) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 6494019600652427411464) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 891813892429758502) (lf 1286173)) (node (lf 175926222913568) (lf 1026920777310076982) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846502) (lf 1130511268676403222) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 6493929530858903093260) (lf 3391829) (lf 3391829))) (node (node (lf 3020201989) (lf 1026906483658915868) (lf 3020201989) (lf 3020201989)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 138001058758704) (lf 2007251) (lf 2007251)) (node (lf 3506557) (lf 7305604288900155785236) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899282953) (lf 94563771711499) (lf 738672809240461334) (lf 4899282953)) (node (lf 4228259887) (lf 139646433034280) (lf 4228259887) (lf 4228259887)) (node (lf 5973401685) (lf 116555346788436) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7969669054559328321544) (lf 3293443) (lf 3293443))) (node (node (lf 5704491029) (lf 125351037075467) (lf 891820483057057824) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1144008871808401452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 1130511267736879112) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 891813890416492552) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 774704900767809564) (lf 7453277332776530870314) (lf 990878240020267148)) (node (lf 6644359235) (lf 9150539923744552026166) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084363) (lf 1130514567479771162) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244383) (lf 891789696731185164) (lf 3244383) (lf 3244383))) (node (node (lf 88859811084653856798556166) (lf 8486457122796149047324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14631395466) (lf 125351037075528) (lf 14631395466) (lf 14631395466)) (node (lf 2023543) (lf 1130512370872401982) (lf 2023543) (lf 2023543)) (node (lf 864776894657298443) (lf 6125057704176870785044) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 155653) (lf 85771235721244) (lf 7969732111551181389844) (lf 155653)) (node (lf 819750800901554310) (lf 1026906483659030556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 116554004594760) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523800679) (lf 1130534361105285182) (lf 8523800679) (lf 8523800679))) (node (node (lf 1122438) (lf 1026915282369413164) (lf 6494019608349008805910) (lf 1122438)) (node (lf 4228243495) (lf 126450682921000) (lf 4228243495) (lf 4228243495)) (node (lf 5973385289) (lf 981901274113589332) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 6051225685288554807304) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747794) (lf 9329000524) (lf 999907975236206624) (lf 116558702747794)) (node (lf 136352328261814) (lf 1035922479140929580) (lf 136352328261814) (lf 136352328261814)) (node (lf 106993846205060452603936802) (lf 1130525561388253192) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424565) (lf 1071957875511640072) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 954848888546983964) (lf 972878685991010346) (lf 1302559)) (node (lf 14161584323) (lf 1116992771199778870) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 137999849668640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309923) (lf 6272631652368769122316) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335431) (lf 85771235967004) (lf 8191147083631627206676) (lf 1335431)) (node (lf 10920940892388331913224) (lf 1116978477548781596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839151171) (lf 1117012562409111624) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161192) (lf 1130534362850115672) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81000834017446539126980612) (lf 100064886964278) (lf 8191246163922941165590) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 139646433148968) (lf 35737416622121) (lf 35737416622121)) (node (lf 12765570287955624935450) (lf 1144034160575987798) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 882780298318970888) (lf 3260687) (lf 3260687))) (node (node (lf 2214780949) (lf 1144030862041055243) (lf 765702103586127908) (lf 2214780949)) (node (lf 4362592287) (lf 8412697176895033917484) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206628) (lf 1130514566540247052) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3350935) (lf 891787499989942280) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 9150359765465805717532) (lf 999903583229689918) (lf 14966841503)) (node (lf 125358554259650) (lf 954868679756546112) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676909) (lf 134702523777060) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 7969786150348663422988) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 116553870016519) (lf 8191246162823429537812) (lf 4630618117)) (node (lf 24741897609229) (lf 100060390408232) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731860) (lf 116555346772044) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007229) (lf 630578721601978376) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 1035933476740448320) (lf 7453232287984164061210) (lf 1302663)) (node (lf 2523172) (lf 7084369473998944649260) (lf 2523172) (lf 2523172)) (node (lf 6241755165) (lf 9371981937213971415130) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 6272640657369000624136) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 1035947770391609434) (lf 6494019617145101828134) (lf 6107144219)) (node (lf 864796144030826654) (lf 864791189785149494) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 1130534358286712852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 7010429357724455305228) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 864776896133988380) (lf 972881980096708670) (lf 11476983971)) (node (lf 126457193447558) (lf 954868679890862144) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960177) (lf 1130534359494672422) (lf 16040960177) (lf 16040960177)) (node (lf 3449251) (lf 7969669061156398088212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 139647305891880) (lf 101165136347158) (lf 73735)) (node (lf 103915460010125) (lf 105560230330408) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775720983) (lf 1117018059967332428) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 5682272789415183171592) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 126450682888203) (lf 91266444738592) (lf 10403111059)) (node (lf 101717107859607) (lf 864785693569187884) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382309134366) (lf 1130488177992351752) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195179) (lf 7453250292487068925960) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069837) (lf 1117019159478976523) (lf 1071957877524906022) (lf 51129237069837)) (node (lf 869299194305118384) (lf 954863182198439990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 137998776467478) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 6493947545257412608012) (lf 3408215) (lf 3408215))) (node (node (lf 125905692565637) (lf 954848888547278876) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 138000521297968) (lf 2023603) (lf 2023603)) (node (lf 3441023) (lf 747678904554356756) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 954848892238331932) (lf 828753600833699860) (lf 548875)) (node (lf 8486322024707295297670) (lf 1144000075715493916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 116555346772040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 1103503967650562116) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 94567328989228) (lf 855785094336987158) (lf 352267)) (node (lf 11879702695) (lf 116554004594728) (lf 11879702695) (lf 11879702695)) (node (lf 16644776148) (lf 1026937270387376212) (lf 16644776148) (lf 16644776148)) (node (lf 3178761) (lf 828747002958528520) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 139647305891916) (lf 130849266532384) (lf 1237015)) (node (lf 4228210715) (lf 954857684774584364) (lf 4228210715) (lf 4228210715)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7969849198544423469064) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 1035913683047612444) (lf 891806191687614506) (lf 6375612447)) (node (lf 15235342531) (lf 981884781439172662) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535279146) (lf 16845832224) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457381) (lf 738667311682322444) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 1144000076588236828) (lf 909828289731313684) (lf 1597579)) (node (lf 7181017131) (lf 864785690750451752) (lf 7181017131) (lf 7181017131)) (node (lf 102157552558725185994768402) (lf 1117018059967332424) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905708437720) (lf 5460866824533992112136) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85771370446980) (lf 100064618692662) (lf 765696601867157530) (lf 85771370446980)) (node (lf 91880723694654925561987088) (lf 1117012562409111592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 1144039658134208598) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 999873890375434248) (lf 3277079) (lf 3277079))) (node (node (lf 5972959255) (lf 125353386082390) (lf 7453277329477995986980) (lf 5972959255)) (node (lf 69823350956063) (lf 9371927868729675431980) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 1130488178797658132) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 8191327221019652587528) (lf 3522881) (lf 3522881))) (node (node (lf 2214830097) (lf 819740899189112860) (lf 107764488405060) (lf 2214830097)) (node (lf 1026937276495052932) (lf 1035933474257174592) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324303) (lf 1130525563267301412) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 855760901994168332) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 9328836648) (lf 909808495569223700) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 1026920777309929512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307530437) (lf 125351037157452) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126034063100707004) (lf 6051198663690790535176) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1140957193) (lf 1144019866924613639) (lf 909828290133966874) (lf 1140957193)) (node (lf 1499191) (lf 819749695953223724) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 9150621013826612281444) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 1144034161180262490) (lf 828759099599880230) (lf 120407194837147)) (node (lf 9371810785588483047582) (lf 864791191127326774) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 108203214782563847118798918) (lf 1130494776001740822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 8191020978444014092300) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 864776897476165660) (lf 972885278631592004) (lf 15235113123)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 1103489672254357546) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 94567328710700) (lf 82470351667222) (lf 1122439)) (node (lf 8707655931444491223180) (lf 116553870278696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1144040757645852748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555359906676926) (lf 6272568599774962565128) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161240211) (lf 136348770959432) (lf 104465953177632) (lf 14161240211)) (node (lf 105015642841239) (lf 954857684640268332) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587295) (lf 1130494775062216712) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 828759097586614280) (lf 3375405) (lf 3375405))) (node (node (lf 10478164982626875818004) (lf 1144040758518464614) (lf 7453376409769309945894) (lf 10478164982626875818004)) (node (lf 106115490054320) (lf 1116992771199696950) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500754985) (lf 1130494776270176282) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 7305604284502109274124) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 1035913683047907356) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 9150620994035402981440) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795)) (node (lf 136348770959367) (lf 855765297221861396) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870490002604060) (lf 7969741118750436147220) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 9150566931048665137180) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 125351037157448) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1130514570432561222) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 1144008872681259052) (lf 101165136936982) (lf 1400971)) (node (lf 12819226795) (lf 116555346772008) (lf 12819226795) (lf 12819226795)) (node (lf 51133398278171) (lf 9371981933915436531796) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 7969687068957837836296) (lf 3178765) (lf 3178765))) (node (node (lf 47832446984211) (lf 981901276328181844) (lf 7010510435711887654948) (lf 47832446984211)) (node (lf 21072527386) (lf 954857686116761644) (lf 21072527386) (lf 21072527386)) (node (lf 59930430972003) (lf 137998104789004) (lf 59930430972003) (lf 59930430972003)) (node (lf 3359035) (lf 7305793433487435923464) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 6715389547731715719196) (lf 101166881767472) (lf 4228112407)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742821) (lf 138002265882656) (lf 7315742821) (lf 7315742821)) (node (lf 3408231) (lf 7010510422517748121612) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481320) (lf 7305766418486741418004) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 94563771711528) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 1144040757645852744) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 6051162634893771505672) (lf 2089211) (lf 2089211))) (node (node (lf 139271) (lf 105562176553024) (lf 972862187813208090) (lf 139271)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224362949183415074970) (lf 136347495776342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 6493992579054663139336) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 9329000534) (lf 891813892295540772) (lf 5972860937)) (node (lf 96114251527134608588390430) (lf 9371972904725949218860) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 1130496974890811412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 5534689831825006821388) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 8412535038512355262492) (lf 111063023288394) (lf 1335331)) (node (lf 47834058006599) (lf 954868679756578880) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 1130500274633703462) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 675621310113693716) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 125353654517800) (lf 693636808134836246) (lf 10000375941)) (node (lf 97318390292621) (lf 1144014369366392872) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 139646433149004) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975096895) (lf 828743704423596040) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288473609) (lf 116557561364552) (lf 747687700647411744) (lf 3288473609)) (node (lf 1396180759832092710) (lf 9371765739143089799212) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 52232909938767) (lf 1117019159479009382) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 8191102041038283653128) (lf 3162407) (lf 3162407))) (node (node (lf 981871590655615114) (lf 125351439925259) (lf 792724800862027814) (lf 981871590655615114)) (node (lf 1441187619047604256) (lf 954863182198407222) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941351) (lf 138001058545686) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 675616912067182604) (lf 3490125) (lf 3490125))) (node (node (lf 3020234789) (lf 954848888547246108) (lf 1071965570348154950) (lf 3020234789)) (node (lf 57729259986953) (lf 105560230510656) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023669) (lf 1130525563669954602) (lf 2023669) (lf 2023669)) (node (lf 3416479) (lf 828747003763834900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 954857684640038923) (lf 7010501420816051503126) (lf 1122313)) (node (lf 1433647) (lf 126450682888232) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 981901273039814740) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7231799291609604079624) (lf 3227907) (lf 3227907))) (node (node (lf 237589) (lf 5771984907) (lf 122058139484192) (lf 237589)) (node (lf 9076653869361651925158) (lf 1035922479140896812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810649) (lf 138001058430984) (lf 1810649) (lf 1810649)) (node (lf 3522861) (lf 792708308187611144) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186389) (lf 139646433312779) (lf 828759099868315690) (lf 103914386186389)) (node (lf 5570601027) (lf 8412670160794827784246) (lf 5570601027) (lf 5570601027)) (node (lf 57731139051561) (lf 1130507970409906202) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 765688905285763084) (lf 3539291) (lf 3539291))) (node (node (lf 30239321546787) (lf 954848888681562140) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 116553870311496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 138004682702958) (lf 2040053) (lf 2040053)) (node (lf 774704907143184412) (lf 972858889278324756) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1335429) (lf 1035913683047514123) (lf 7010528441314304147476) (lf 1335429)) (node (lf 57727649128485) (lf 9371972895929856196636) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 139646433149000) (lf 1728595) (lf 1728595)) (node (lf 1144050661371723958) (lf 1130525565817438282) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 42333143932933) (lf 100064886882358) (lf 8191237156723686408214) (lf 42333143932933)) (node (lf 16040583343) (lf 125351037157416) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1026940568519524438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 747672307484590088) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 1035944469373550603) (lf 747687705076613156) (lf 86871553228934)) (node (lf 105565801250972) (lf 1026915279752052780) (lf 105565801250972) (lf 105565801250972)) (node (lf 59930430971973) (lf 1130500272888872972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506491) (lf 882780300735184904) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 774704903586414620) (lf 882809992917844030) (lf 12819095707)) (node (lf 46734412128261) (lf 9371981917422762115126) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693613) (lf 138004682096672) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 6494019602851450667020) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 105557411561483) (lf 7969876226739257507860) (lf 2483101701)) (node (lf 1417261) (lf 94565113888808) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 116554004594764) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056429) (lf 7010393326728413020168) (lf 2056429) (lf 2056429))) (node (node (lf 647215) (lf 105558888153099) (lf 6494001596149522546714) (lf 647215)) (node (lf 105564995961004) (lf 1144040757645852712) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869901) (lf 9150612001129799385178) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 7305649318299359805448) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 139647305891926) (lf 1071957877390688292) (lf 1269787)) (node (lf 140200686117039) (lf 1116987273641803820) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273482279) (lf 1130507970007253012) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342663) (lf 6124985642184786214924) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 9371765730346996776988) (lf 130854232637544) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1035933474257207360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 1130512369261789222) (lf 17114718383) (lf 17114718383)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 7113867275) (lf 7969687076654419230742) (lf 13221666949)) (node (lf 103915728511141) (lf 105558888153128) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406036) (lf 1117012562409111628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563509310) (lf 7453151213295266594824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5570207763) (lf 125351037042695) (lf 90166933094432) (lf 5570207763)) (node (lf 101717107957927) (lf 864785692227010604) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 1103463281693196296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 828755799051681800) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 1144039659006836836) (lf 909828290939273254) (lf 18143888236565)) (node (lf 106115691421881) (lf 1035927976699035702) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071983720075411622) (lf 1130512368188047382) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 7969669056758351577100) (lf 3424597) (lf 3424597))) (node (node (lf 6778363941) (lf 1035913683047874588) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 8486484164185122619456) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 1130507971886301232) (lf 2007219) (lf 2007219)) (node (lf 3539325) (lf 7969687075554907602964) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605864921497911300) (lf 94567328825388) (lf 6494001593950499291158) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 116553870311464) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1117009263874195540) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 125353654517836) (lf 999906875724562464) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 954857684640301100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1130512367248523272) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 909828288926007304) (lf 3260721) (lf 3260721))) (node (node (lf 990895282651873428) (lf 819740897712603164) (lf 7969786166841337839658) (lf 990895282651873428)) (node (lf 5570650179) (lf 9371900852629469298742) (lf 5570650179) (lf 5570650179)) (node (lf 61030211084331) (lf 1130525562596212762) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 909804095509102604) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120685952419553286) (lf 954848890023739420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860392116362) (lf 126450682921032) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523817079) (lf 1130514569895690302) (lf 8523817079) (lf 8523817079)) (node (lf 864776899690758172) (lf 6493992585651732906004) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 286725) (lf 954848888546885639) (lf 738671709728833556) (lf 286725)) (node (lf 1035923583015338118) (lf 1035913683047989276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153092) (lf 981901273039798344) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523800663) (lf 1103490773510832196) (lf 8523800663) (lf 8523800663))) (node (node (lf 1138699) (lf 1035922479140667403) (lf 828755799991205910) (lf 1138699)) (node (lf 7449468967) (lf 7114162216) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 9150566961834990714964) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 6125012661583527231496) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 136347495530503) (lf 108858631045152) (lf 116558232961156)) (node (lf 16644513974) (lf 94565114150956) (lf 16644513974) (lf 16644513974)) (node (lf 15504023779) (lf 134699302060040) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7231979435594699227144) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 85767678656540) (lf 101166479114282) (lf 2214846491)) (node (lf 15235326147) (lf 1144014369366655030) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 138000118136864) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 6493992581253686394892) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 1116978477548142599) (lf 792714905257377812) (lf 1597575)) (node (lf 1400875) (lf 1144000075715657756) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 1144034160575987784) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 138003608305758) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81000834017453136398098442) (lf 981884783653765174) (lf 891795196571336726) (lf 81000834017453136398098442)) (node (lf 35737416605737) (lf 1026940568519524392) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765561280206010400794) (lf 1035953265466703958) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293455) (lf 891787497707929608) (lf 3293455) (lf 3293455))) (node (node (lf 1543675913) (lf 1144030862913814612) (lf 828759099465662500) (lf 1543675913)) (node (lf 8523358271) (lf 8486484153190006341676) (lf 8523358271) (lf 8523358271)) (node (lf 13134550210374361710628) (lf 1130525561656688652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375425) (lf 8781541966586139164680) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 9371720694350722990108) (lf 104465953521726) (lf 999903581552459926)) (node (lf 116561454579844) (lf 105558888218688) (lf 116561454579844) (lf 116561454579844)) (node (lf 1957999) (lf 1130507971080994852) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 792710507210866700) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 891794097059708948) (lf 2483200005)) (node (lf 26941055082509) (lf 100060658843688) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 1117009263874179148) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 5534689829625983565832) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 105560230330379) (lf 8781397861293667696666) (lf 1433735)) (node (lf 2523156) (lf 819749695013699628) (lf 2523156) (lf 2523156)) (node (lf 1810651) (lf 1117012562409242714) (lf 1810651) (lf 1810651)) (node (lf 3178785) (lf 6494001586253917896712) (lf 3178785) (lf 3178785))) (node (node (lf 6107160603) (lf 119856096428122) (lf 828755801064947750) (lf 6107160603)) (node (lf 1144019871287656622) (lf 8043645207327418089526) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61029808365607) (lf 1130488178931875862) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 8043645193033766928412) (lf 7453376426261984362564) (lf 12013854883)) (node (lf 15436669062) (lf 8412670166292385923136) (lf 15436669062) (lf 15436669062)) (node (lf 1958065) (lf 1130500274902138922) (lf 1958065) (lf 1958065)) (node (lf 3473785) (lf 8191029990041315360788) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 819749699509993516) (lf 882787994900365334) (lf 188423)) (node (lf 130303739076749) (lf 1116998268757737512) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 1144039658134208588) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678942) (lf 675614713043927048) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013723795) (lf 9329000520) (lf 101166478606368) (lf 12013723795)) (node (lf 135802102669479) (lf 9150449846254446313516) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658223678075989245982) (lf 134699301470216) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 7969759126551875895304) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 7305766428382346068006) (lf 18143888187405)) (node (lf 106115624304824) (lf 981884780365316150) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731273498697) (lf 1130534358420930582) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 828747003226963980) (lf 3424599) (lf 3424599))) (node (node (lf 94569074278532) (lf 85767678951452) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 9150611986836148224064) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 765693303332274196) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 85767678558219) (lf 7010510426915794632724) (lf 286739)) (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601103884) (lf 1117009263874179144) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986667575) (lf 1130525565414785092) (lf 7986667575) (lf 7986667575))) (node (node (lf 614411) (lf 1116987273641295879) (lf 909828289865531414) (lf 614411)) (node (lf 12819243183) (lf 981901273039798312) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7010456377123196321800) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 116557292945492) (lf 6272640672762163413028) (lf 3691175955)) (node (lf 21072691242) (lf 8043735273822407524396) (lf 21072691242) (lf 21072691242)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 8191210127429340741640) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 85769020833820) (lf 972870984980430890) (lf 2080595991)) (node (lf 15235375299) (lf 9371927874227233570870) (lf 15235375299) (lf 15235375299)) (node (lf 13355929156955920744490) (lf 138001460477984) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506533) (lf 6272640659568023879692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 94560953106439) (lf 972878684514615316) (lf 1335443)) (node (lf 7181033515) (lf 94562832187432) (lf 7181033515) (lf 7181033515)) (node (lf 14698586323) (lf 1144039658134208584) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 5534653800828964536328) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 94567463469188) (lf 100064887128118) (lf 855768595756744730) (lf 94567463469188)) (node (lf 11215841098488869093392) (lf 1144034160575987752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675210) (lf 126450951569494) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 74773770272776) (lf 3293463) (lf 3293463))) (node (node (lf 5972877321) (lf 126452897726550) (lf 7969786163542802956324) (lf 5972877321)) (node (lf 4228309039) (lf 8486529189186280128556) (lf 4228309039) (lf 4228309039)) (node (lf 130307497435301) (lf 137998641659924) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 972852293282758664) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 7822239228152575868956) (lf 909835988728627270) (lf 4362346525)) (node (lf 125358554259588) (lf 105560230395968) (lf 125358554259588) (lf 125358554259588)) (node (lf 69826438324271) (lf 137999715991588) (lf 69826438324271) (lf 69826438324271)) (node (lf 3482023) (lf 7969885229540465754124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 119856096297000) (lf 8781559987581718446100) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 1035927976698888232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510330785941) (lf 126450683002956) (lf 121510330785941) (lf 121510330785941)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087))) (node (node (lf 2214731789) (lf 1144019866924613643) (lf 972878684917268506) (lf 2214731789)) (node (lf 34638307581975) (lf 8412535047308448284716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 1117018059967381604) (lf 1810589) (lf 1810589)) (node (lf 3293473) (lf 7305658325498614562824) (lf 3293473) (lf 3293473))) (node (node (lf 120407060603027) (lf 1144034161448697946) (lf 7010555472807673069606) (lf 120407060603027)) (node (lf 1144019320927797406) (lf 9150449851752004452406) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108203214782563847118798886) (lf 1130496975025029142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 666609717644263436) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 9150449837458353291292) (lf 909835983359918150) (lf 1351717)) (node (lf 40136939708425) (lf 981890277923536960) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 94567060308012) (lf 6125057705276382412822) (lf 1237127)) (node (lf 8707709976289488486540) (lf 5771952168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 136347495776332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 139647037456456) (lf 108863999754272) (lf 1220629)) (node (lf 100617327796375) (lf 94563771940908) (lf 100617327796375) (lf 100617327796375)) (node (lf 139652943790238) (lf 1130496974085505032) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440941) (lf 7010555456314998652936) (lf 3440941) (lf 3440941))) (node (node (lf 10478164982626875817996) (lf 136347495776267) (lf 891803992664358950) (lf 10478164982626875817996)) (node (lf 1597507) (lf 1144014369366573110) (lf 1597507) (lf 1597507)) (node (lf 57731273269289) (lf 1130496975293464602) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 7453178237092054122508) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 85769021128732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1116998268758081600) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763)) (node (lf 85771235426332) (lf 882786895388737556) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 747678908983590932) (lf 1106053)) (node (lf 57727649128487) (lf 9371927859933582409756) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 126450683002952) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 1130525565549002822) (lf 17114783975) (lf 17114783975))) (node (node (lf 1663115) (lf 864791188308672523) (lf 7969849206241004863510) (lf 1663115)) (node (lf 16040452267) (lf 1117009263874179112) (lf 16040452267) (lf 16040452267)) (node (lf 51133398212635) (lf 1117009263874359380) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 8191047997842755108872) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 1026937269984591883) (lf 7305658340891777351716) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 9150539918246993887276) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264581) (lf 1130493675819008012) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 7453367386077380771848) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 774704902646890524) (lf 855780693203468336) (lf 6375596055)) (node (lf 55530505183301) (lf 9371972910223507357750) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742797) (lf 138003205521440) (lf 7315742797) (lf 7315742797)) (node (lf 3424615) (lf 7305658327697637818380) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 100059182333959) (lf 7453340371076686266388) (lf 1089541)) (node (lf 95669055742090) (lf 981879282806915112) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698569875) (lf 136347495776328) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 6124949611188743929864) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 105562444988480) (lf 6272631660065350516762) (lf 253969)) (node (lf 11879702701) (lf 1144039658134208552) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956382669815962) (lf 139646433312854) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 828752500516749320) (lf 3162395) (lf 3162395))) (node (node (lf 5972959241) (lf 136348502523990) (lf 909828290805055524) (lf 5972959241)) (node (lf 106115691372719) (lf 1035922479409578028) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 1130500273425743892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 5682263784414951669772) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 8486322014807327686684) (lf 1071967774337515594) (lf 2617548835)) (node (lf 56630687899719) (lf 105558888251456) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 134702523793446) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473779) (lf 6124994653782087483412) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074117765) (lf 126450682626059) (lf 6272586621870053474326) (lf 11074117765)) (node (lf 130304007577771) (lf 105557948629032) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307415701) (lf 1026940568519524428) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7010429355525432049672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 9060401224) (lf 882795691481792544) (lf 3288604689)) (node (lf 1396180759832092694) (lf 864785691287486508) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 69825364451415) (lf 9372063008604333998182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 747672311913824264) (lf 3211559) (lf 3211559))) (node (node (lf 981870491076804746) (lf 1117018059967332359) (lf 855785095410728998) (lf 981870491076804746)) (node (lf 175926223028272) (lf 100061330079798) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 1130507970141470742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277139) (lf 6051207673089068548108) (lf 3277139) (lf 3277139))) (node (node (lf 55528357437477) (lf 85767678918684) (lf 999910174930747466) (lf 55528357437477)) (node (lf 57730333745221) (lf 1116998268757917760) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056437) (lf 138000118644778) (lf 2056437) (lf 2056437)) (node (lf 3441021) (lf 7010456383720266088468) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1140924421) (lf 954857688331354156) (lf 7231862349700968775702) (lf 1140924421)) (node (lf 3288719403) (lf 7114129448) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 1026937269984608340) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7305586267904576503816) (lf 3252619) (lf 3252619))) (node (node (lf 5704491029) (lf 9328836684) (lf 12348882976) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 94565114118188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14899970264) (lf 1130507969201946632) (lf 14899970264) (lf 14899970264)) (node (lf 3178801) (lf 855785093397463048) (lf 3178801) (lf 3178801))) (node (node (lf 103914386137229) (lf 139647305891946) (lf 7010555475006696325162) (lf 103914386137229)) (node (lf 5033746499) (lf 8486457137089800208438) (lf 5033746499) (lf 5033746499)) (node (lf 66527500509225) (lf 1130511268944838682) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 855760899175350284) (lf 3162463) (lf 3162463))) (node (node (lf 56628540153895) (lf 8043735265026314502172) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860392116362) (lf 5771984968) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007269) (lf 1103489673596534846) (lf 2007269) (lf 2007269)) (node (lf 819740903148535836) (lf 999880487445200916) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 7305676346494193844244) (lf 1597573)) (node (lf 57727112224777) (lf 1035913683316555804) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 1026940568519524424) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 138002266128458) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 882787997316579350) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 126450683002920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 50033349713947) (lf 1035947767908483158) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 792708304429383688) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 116557561544788) (lf 6494019616045590200356) (lf 100065692762246)) (node (lf 1564735) (lf 1035922479141011500) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 134702523580428) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 7453376393276635529224) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 8043555121041219354652) (lf 891817192172601406) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 1144014369366818870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315497005) (lf 1130494776941264932) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 828755799320117260) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 105562444922920) (lf 882786897804951572) (lf 4630585349)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 981901273039798348) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056413) (lf 7305541231908302716936) (lf 2056413) (lf 2056413))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 828753601236353050) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 136347495776296) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 9371972930014716657754) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 7453223270889304653832) (lf 3375389) (lf 3375389))) (node (node (lf 2080612379) (lf 1026940571136852058) (lf 855774096133701668) (lf 2080612379)) (node (lf 140200686117023) (lf 1144008871808679980) (lf 140200686117023) (lf 140200686117023)) (node (lf 65428391796839) (lf 1130512368053829652) (lf 65428391796839) (lf 65428391796839)) (node (lf 3408201) (lf 6272559594774731063308) (lf 3408201) (lf 3408201))) (node (node (lf 11476967587) (lf 864776895194464284) (lf 7305793463174249873470) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 105560230428736) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773452463) (lf 1130514568285077542) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375481) (lf 7010438369321756573716) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 9329000488) (lf 738672804677025814) (lf 13221798021)) (node (lf 97318390243469) (lf 981890277923356712) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 1144034160575987788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884026638398) (lf 7969660047360073564168) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1812127763) (lf 125353386082376) (lf 792724797103849504) (lf 1812127763)) (node (lf 101717107957911) (lf 8043645201829859950636) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418591) (lf 1130484879457419272) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326247) (lf 7010528434717234380808) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 126450951569419) (lf 972878685722574886) (lf 18143888236557)) (node (lf 106115691421873) (lf 100062672257078) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108012517094375590) (lf 1130514567211335702) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 6051225687487578062860) (lf 3490133) (lf 3490133))) (node (node (lf 6778298373) (lf 85769021095964) (lf 6778298373) (lf 6778298373)) (node (lf 12101532535098123534404) (lf 981890278997311552) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2056439) (lf 1130512369932877872) (lf 2056439) (lf 2056439)) (node (lf 3359103) (lf 8191048004439824875540) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9195012228) (lf 981879282806915083) (lf 828753600967917590) (lf 9195012228)) (node (lf 3154468903) (lf 5771984936) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 1144030862041071700) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 675614717875765256) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 126450682920971) (lf 107759119400992) (lf 117108525670533)) (node (lf 136902151184567) (lf 94563771973676) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 1130514566271811592) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 972878683709308936) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873420) (lf 864776894657396764) (lf 792726999885283370) (lf 990895282651873420)) (node (lf 6644392003) (lf 1026920777310191670) (lf 6644392003) (lf 6644392003)) (node (lf 59930565173291) (lf 137999044902938) (lf 59930565173291) (lf 59930565173291)) (node (lf 3318163) (lf 972854491231813644) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 7114162248) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495)) (node (lf 85770967253020) (lf 828752501322055700) (lf 85770967253020) (lf 85770967253020)))))) (node (node (node (node (node (lf 548869) (lf 954848891969896476) (lf 6272640663966070390804) (lf 548869)) (node (lf 1035927981061849222) (lf 85769021210652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249052438445024641036) (lf 1026937269984591944) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523800631) (lf 1103492972534120516) (lf 8523800631) (lf 8523800631))) (node (node (lf 106507) (lf 1035922481624170540) (lf 7453250300183650320406) (lf 106507)) (node (lf 7449600047) (lf 136347495530536) (lf 7449600047) (lf 7449600047)) (node (lf 8120901705) (lf 9371927890719907987540) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 6272586614173472079880) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 136347495530507) (lf 999910174259494944) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1116987273641558060) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 137997836943368) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 7305766411889671651336) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 981870486713860124) (lf 7453340383171314171946) (lf 2214846487)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475786) (lf 138000520839200) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391845) (lf 7453223273088327909388) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 882806691967041556) (lf 1204363)) (node (lf 25841543503907) (lf 9372062967922403770396) (lf 25841543503907) (lf 25841543503907)) (node (lf 6107586627) (lf 1035953265466703944) (lf 6107586627) (lf 6107586627)) (node (lf 206716307046488) (lf 1130534363252768862) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 95118293049477) (lf 1035927976698888203) (lf 972859989864153110) (lf 95118293049477)) (node (lf 26941055115281) (lf 1035947767908483112) (lf 26941055115281) (lf 26941055115281)) (node (lf 12765570287405265141786) (lf 125351439925334) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 909801896485847048) (lf 3326223) (lf 3326223))) (node (node (lf 5972877333) (lf 119855827861590) (lf 7010555471708161441828) (lf 5972877333)) (node (lf 69823350956087) (lf 981879283881033772) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134568224772871192612) (lf 1130534357749841932) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 8191264170624869285896) (lf 3408193) (lf 3408193))) (node (node (lf 2214846493) (lf 7084369465202851627036) (lf 1071961177267748926) (lf 2214846493)) (node (lf 125357547602052) (lf 981890277923422272) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324327) (lf 1103489671851704356) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 972878683977744396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 116553870016523) (lf 7969903248337021779988) (lf 4630683653)) (node (lf 59926672416805) (lf 954863182198259752) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200348022960848916) (lf 1144030862041055308) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1941693) (lf 5682263782215928414216) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 1116998268757737483) (lf 882806692369694746) (lf 1433759)) (node (lf 20669825044) (lf 819749695282135084) (lf 20669825044) (lf 20669825044)) (node (lf 14832853205) (lf 1144034160576118874) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 828753600028393480) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 1117012562409111563) (lf 7010528451209908797478) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 8412580088802280210486) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 65428391780391) (lf 137998775877654) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293515) (lf 7453151215494289850380) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 8412580074508629049372) (lf 7969885260326791331908) (lf 15235080355)) (node (lf 126457193447558) (lf 954868681233039424) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941681) (lf 138001058709546) (lf 1941681) (lf 1941681)) (node (lf 3506553) (lf 675621314945531924) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 864785690750451723) (lf 891795194289324054) (lf 319495)) (node (lf 6936768500368374268044) (lf 1144019866924613672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641470535) (lf 126450951569484) (lf 52232641470535) (lf 52232641470535)) (node (lf 1148555360443678910) (lf 6051207670890045292552) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161207443) (lf 136348502523976) (lf 972874282441244704) (lf 14161207443)) (node (lf 135802102669463) (lf 9371810775139363586092) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587355) (lf 137997836353544) (lf 17114587355) (lf 17114587355)) (node (lf 3309867) (lf 8191120055436793167880) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521677) (lf 1144040758250029158) (lf 7453340380972290916390) (lf 51129505521677)) (node (lf 106115624304816) (lf 1026920777310109750) (lf 106115624304816) (lf 106115624304816)) (node (lf 57731273498665) (lf 137999044313114) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 7010456379322219577356) (lf 3490135) (lf 3490135))) (node (node (lf 125355869642914) (lf 981870486714155036) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 9371972915721065496640) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 138001461477438) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 792714901499150356) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 85771235803164) (lf 7305658332095684329492) (lf 548883)) (node (lf 22542605918217) (lf 8486484144393913319452) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1144030862041055304) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 134703328591940) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 972878684648833046) (lf 1155211)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189259) (lf 9371972926716181774420) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 7305604282303086018568) (lf 3227913) (lf 3227913))) (node (node (lf 3691241495) (lf 116557561380948) (lf 6494001601647080685604) (lf 3691241495)) (node (lf 21072691226) (lf 8412670155297269645356) (lf 21072691226) (lf 21072691226)) (node (lf 1035953273856082082) (lf 1130485979237498892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424567) (lf 855758702970912776) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 1116978477548240924) (lf 855785096081817648) (lf 4228112411)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 134703328296992) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539301) (lf 6494001588452941152268) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 94567060045864) (lf 999900282278887444) (lf 1597587)) (node (lf 7181000739) (lf 94563100622888) (lf 7181000739) (lf 7181000739)) (node (lf 14295916739) (lf 126450951569480) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 5682227753418909384712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 94568470126730) (lf 1116992772475125814) (lf 882790193923620890) (lf 94568470126730)) (node (lf 11215908654132681342992) (lf 1035953265466703912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675162) (lf 1117019159478976598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 2214764553) (lf 126450683002891) (lf 792723701350400036) (lf 2214764553)) (node (lf 8523341879) (lf 1026915280154820652) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820260036) (lf 1130493676355878932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195205) (lf 999873891047030792) (lf 3195205) (lf 3195205))) (node (node (lf 4362346513) (lf 819740899860201500) (lf 108864000032838) (lf 4362346513)) (node (lf 1630279) (lf 1116998268757803072) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 1130534359360454692) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359091) (lf 909804097522712588) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 125351036780551) (lf 972858890352525332) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 100062672109608) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 117112149942421) (lf 7114244172) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975227999) (lf 6272559592575707807752) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288473613) (lf 9328754760) (lf 101165405372442) (lf 3288473613)) (node (lf 65425170161687) (lf 8486322023603420708908) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832803997) (lf 1144039658134257764) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 7453232278088559411208) (lf 3178789) (lf 3178789))) (node (node (lf 711654513434574986) (lf 1035953265466703883) (lf 7305703377987562766374) (lf 711654513434574986)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 1130500273559961622) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 8781316788803793485836) (lf 3440973) (lf 3440973))) (node (node (lf 3020202019) (lf 9371810766343270563868) (lf 8781560015069509140550) (lf 3020202019)) (node (lf 57730333745223) (lf 1026926274868330560) (lf 57730333745223) (lf 57730333745223)) (node (lf 811091) (lf 1130512369530224682) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 6272586620770541846548) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1368199) (lf 94563100622859) (lf 6272631657866327261206) (lf 1368199)) (node (lf 8707709974640019669132) (lf 119852807815208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511405016791359471638) (lf 139646433312844) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 828744803935240200) (lf 3195139) (lf 3195139))) (node (node (lf 172051) (lf 116557561364556) (lf 111063023042592) (lf 172051)) (node (lf 105015642742935) (lf 981879282807144492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1130500272620437512) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 7305703361494888349704) (lf 3457325) (lf 3457325))) (node (node (lf 10478164980977407000588) (lf 136348770959466) (lf 909818391173873702) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 954863182332723254) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 1130500273828397082) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 7969687071156861091852) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642884) (lf 1116978477548535836) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 1144019866924957760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691)) (node (lf 774704906874748956) (lf 891794094777696276) (lf 774704906874748956) (lf 774704906874748956))))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 8781397857995132813332) (lf 1138821)) (node (lf 57727112241161) (lf 1026906484061798428) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 7114244168) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 138001997692998) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 100064618414134) (lf 7305793441184017317910) (lf 1155085)) (node (lf 12819226791) (lf 1144030862041055272) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905995) (lf 1144030862041235540) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 693629116385280008) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 1026937272601968724) (lf 7453232293481722200100) (lf 100615985488019)) (node (lf 12953559197) (lf 9371900847131911159852) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520133) (lf 1130494775330652172) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 7969876220142187741192) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 774704902915325980) (lf 7453376415266868084784) (lf 6375858207)) (node (lf 55531042054213) (lf 1035927976967716918) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742765) (lf 138003608223776) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 7453232280287582666764) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 100064886702120) (lf 855765300040679444) (lf 872488965)) (node (lf 94569476931722) (lf 1026915279751708712) (lf 94569476931722) (lf 94569476931722)) (node (lf 981901281160872082) (lf 139646433312840) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 893021) (lf 6272523563778688778248) (lf 893021) (lf 893021))) (node (node (lf 253959) (lf 105558217064459) (lf 6493992588950267789338) (lf 253959)) (node (lf 12953460911) (lf 126450951569448) (lf 12953460911) (lf 12953460911)) (node (lf 1810525) (lf 8486529214475047567450) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 7010501413119470108680) (lf 3195163) (lf 3195163))) (node (node (lf 1261056275651919880) (lf 136347495612427) (lf 972878685588357156) (lf 1261056275651919880)) (node (lf 106115691372703) (lf 9150620983040286703660) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820014244) (lf 134702523645972) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260743) (lf 666609712812425228) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 819740901202378780) (lf 118759604682840) (lf 2885984291)) (node (lf 56630687948871) (lf 981890277923455040) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 138001058676774) (lf 17114718439) (lf 17114718439)) (node (lf 3506547) (lf 6272568606372032331796) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 828747003898052630) (lf 13221601413)) (node (lf 103915460059301) (lf 105558217064488) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 1035947767908483148) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 7231790284410349322248) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1204243) (lf 9328836680) (lf 909817289648668704) (lf 1204243)) (node (lf 1396180759362191382) (lf 864785691555921964) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 69825364451407) (lf 1144050653250650218) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 8781397851398063046664) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 1117018059967332363) (lf 882806693175001126) (lf 981871590588432522)) (node (lf 175926223028256) (lf 981884780365283382) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846534) (lf 1103489670912180246) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 6272568601973985820684) (lf 3375445) (lf 3375445))) (node (node (lf 6778331173) (lf 981870486714122268) (lf 1071967769371410506) (lf 6778331173)) (node (lf 48933166948361) (lf 1144019866924793920) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 1130534359763107882) (lf 2007267) (lf 2007267)) (node (lf 3473789) (lf 7231817312605183361044) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2751602697) (lf 94567060389932) (lf 7969732112650693017622) (lf 2751602697)) (node (lf 3288719399) (lf 136347495497768) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 1035944469373567060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 7453160220494521352200) (lf 3260675) (lf 3260675))) (node (node (lf 696341) (lf 119856096297036) (lf 972881979022753824) (lf 696341)) (node (lf 9076626847213796245654) (lf 1116987273641525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 1103489669972656136) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 882806691161735176) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 1144050654123114616) (lf 7305703380186586021930) (lf 846763051944411276)) (node (lf 5570617411) (lf 954863183674900534) (lf 5570617411) (lf 5570617411)) (node (lf 13282196222757233557544) (lf 1130512368456482842) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211615) (lf 882782497342226444) (lf 3211615) (lf 3211615))) (node (node (lf 88858040197222780681601030) (lf 8412670146501176623132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624688778) (lf 119852807848008) (lf 13624688778) (lf 13624688778)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253)) (node (lf 819740903416971292) (lf 81370840039444) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1138823) (lf 85769020735495) (lf 765693307493105684) (lf 1138823)) (node (lf 57727649128457) (lf 9150620974244193681436) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 1035947767908483144) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 1130534361910591562) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 7453376400973216923670) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7114244136) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 119853881704534) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 101164196823048) (lf 3211535) (lf 3211535))) (node (node (lf 100066162565254) (lf 1117009263874179083) (lf 828755800930730020) (lf 100066162565254)) (node (lf 4362592311) (lf 1116987273641639980) (lf 4362592311) (lf 4362592311)) (node (lf 57731139018789) (lf 1130507969470382092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 7969885227341442498568) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 909831590682116158) (lf 12819095703)) (node (lf 125908377182403) (lf 9372062982216054931510) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 1130496975964553252) (lf 1941733) (lf 1941733)) (node (lf 3441003) (lf 7969759128750899150860) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 9060286504) (lf 7453376399873705295892) (lf 1409392645)) (node (lf 26941055131661) (lf 1144008871808172072) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 1026937269984591948) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 7453115184498247565320) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 1026926277485690944) (lf 7010510430214329516058) (lf 1302667)) (node (lf 12282388627) (lf 139646433312808) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 1035947768177016922) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 7969732104954111623176) (lf 3440925) (lf 3440925))) (node (node (lf 1946378259) (lf 1035947770123173978) (lf 882795693897973796) (lf 1946378259)) (node (lf 140200551833775) (lf 9372062976718496792620) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029942616135) (lf 1130514567077117972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 6493920523659648335884) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 864776895462899740) (lf 882809987549134910) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1116998268757835840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654017630382) (lf 1130525563401519142) (lf 139654017630382) (lf 139654017630382)) (node (lf 3408249) (lf 7305586274501646270484) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 136347495235595) (lf 747680004065984534) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 1026926274868150312) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 1035953265466703948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 8191020976244990836744) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 125351037042699) (lf 101166210138144) (lf 10134659219)) (node (lf 105015777091751) (lf 8412580083304722071596) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913148743045081579550) (lf 1103464381204840456) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408169) (lf 7231889363602151653384) (lf 3408169) (lf 3408169))) (node (node (lf 51129505521691) (lf 126453166194790) (lf 999900283486847014) (lf 51129505521691)) (node (lf 106115691389105) (lf 1116992771199664182) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 1130522263792844822) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 6125012663782550487052) (lf 3539285) (lf 3539285))) (node (node (lf 88255274378863047984037892) (lf 1116978477548503068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527523827993837576) (lf 9150566950839874437184) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023651) (lf 1130514568956166192) (lf 2023651) (lf 2023651)) (node (lf 3383707) (lf 693635713455046676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9195012228) (lf 981879286095626284) (lf 7010510428015306260502) (lf 9195012228)) (node (lf 4228243499) (lf 119852807847976) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 8412697198885266473044) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 8781325793804024987656) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 126453166161996) (lf 909835981346619424) (lf 85771907383428)) (node (lf 12886417590) (lf 981879282807177260) (lf 12886417590) (lf 12886417590)) (node (lf 6913024067) (lf 1103500665089097736) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 999900281473581064) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 85766739132444) (lf 855785095679164458) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1035927976699150390) (lf 13356277955) (lf 13356277955)) (node (lf 59930564976683) (lf 1130534358689366042) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 76972793528332) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 9371900838335818137628) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 136347495530568) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 134702925938750) (lf 8121147479) (lf 8121147479)) (node (lf 85771235688476) (lf 7231862348601457147924) (lf 85771235688476) (lf 85771235688476)))))))
set_option maxRecDepth 524288 in
private def p39954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3594094812325ad4b561a392d1051a18cc96a52d79a86342402c91fea5ab4acc1a452d38f9a1ada955cd27068e4b446cd80cd25560a34043823b0c6a18cc12882391b5e00b40188041257235fc0ae809f0d2619b435a92d30692068c0cf83fd1c4e359470f80dd0936051a969c34725664b4631f863b259f09b4138809305264b2a966c271259706f411c47318f961cc2964c7cd0d3d0d1e1a38df2a58f18fc31e808f012205f41158822a58b02440a952898bd21774036806f05ee4a6a1a3c34700d6031468492c31b350d1e94483471bca0d7c15d4347a55a375c1a3823d1b5e08fc69392891b364afc68492c3a586067c96052c38c660d3417092c18252359295fc05500f94ae60cd927ca5130d1c9568dd7018e0a346f2823d047e36bc69380552512366c41792a1825e04a46a18d6501be0462944d2ad1bae0d1c1468de5047a36bc11f8d2705c2359402a8d9b025220be03e8d088db31e9c36c4347a54237cc1af8de5105e0d1c944863303ce36bc1068dc325724af616f834ca54320bc31992b9069120be41792a0a5730d1c9448297051a370c6f2820d03ce36ba950c63510fe068c0cf819b1c4e35949508e1f244238642348b18a56b1f7c3d752b386be37ca956c09325594a5e33d86da905f18d405f81a30336389c6bf849b25650d1e31a8633147e28d41a381a3252e389a1a3ca3b10664ab46eb822d045e4a241a3859309f620b441788310c6a28d43198a3f03de0c7495a834506920b2c14b828d1b8637940fb86d70cea1a8495c80bd019e034c6938d092577012c03e52b9a53a0fb432e8587256f1f843cec7d30f394ad66f9834f147620cc9568dd7045a20b44188635146a07bc1af8d9b1bca035495283ed25670fe470f52b185c20462957c6db017a19ec35252a78c6a4a9a956c293046907be9558d9a83cf079c00d81eea557060c31a8185030e35fc6b292a981224a9a05bc0b9016e4a560dc81f68eaf1d5c6b25289a5124a6c94a52a781c6055a952c2ab254702f437a87cb0d394a866bf8d9b254218fc31e8635093626740be817b00a602b2950c15902b605746a18d27253f014c054529d8c6a10542088e192442387a94dc633018603141a652958c764a5414685c8a52b4a243198345069a068c71392951a124a6c6f9835f1bca084c10c8dc3252636ba94dc6350c664a6651f8a35252f13545195295a51a01f2949c1bb04054a4622a8104a51f0dac1a4528d8c7617942ea804f00a214d2945c5fb0cb2479c31052898c7618d42f285d50a6214bc94483f515de2bd470f83eb15d14a2602e92871c5217942ee83d31c32480c7118558a50f47fc6845285803a4a0e01881e4a50301448ff527f89aa2c7a344c7dd0d121f3e3e78638a4fb18d48f5c09102ad1c960d184ec8d0711ec59046818bf647aa1a3c633063a2ccc1a38b310bf619643ee86890f7a1a0c34087249c470b7c6f946818d021d5e1708df28e4b18d45918b2f0e4a488470f83eb16011c966b28e231c32119458d46838c662ccc2fd84730c490d1e31a8b230c662ccc18e83470cba1f743f186890d061d5c3b2872508e6122458d8b0f1b361814210846d024612e422147258c662ccc18e8681068e19743ee86890e4a17742ea92670c5e388c56f82e106ae04ac6b243478c6a2c8c319834716651a06319863516462ccc340834d0346389c1a3c4d516350d161a380c706891a0614b85e50bba1a042ac8b2c8d0318cc599831d159a181c32c87e10d021ec431a8b23165e13f42e88421163549ee3199259853616fa388c5b70ccd1a1e3438710838f496438941c5838a071c2f8527988861a163ae86250d0a1f1a93bc14302d549d62fd865aa48b49143895273858a49c63df87018fa61c02937c7bf0c4949b63e086830e520d52935c6130be60bf431652698c120ed423552678c2617cc17e862e8383070401952658d121c92931c6070cb54986344872506ad497e1ab82d524bb1c94385c7df0e151c0e38183570d061ca292dc7dd24b31f7c37f5257858a483631c920d0e05495608882d4a4a707d416947b38f661742928c6bf0eb71f0c3ad524f8c66183c333524d8e0e04e4359c6850d65492e03c847d1cf1492603c8ef8a48f1dc43c0871a8ed31f7c3b452458fbe1ef2921c64706cd18ae2f9862aa4831a0c38782d4a47f11ac91ec7570ec31f7c3b05235a46a17c291dc6bf24731f0c3815237856e032291ac02d005e143a919c11108d948c618b864aa45f0a44119522d8bbe175c244862aa457181c19382d2a45311d4913c41d0881489600c802f0749488e02d83aca44302541c383fca43f037c07f521d81fe00b40f54001800a000413b81f924370ab490cc6d30f961bd290bc633242b0c5432552138e6e48463d386aaa41f18e43c4920d8f861f520e0c1bf038217c2905c07107811dd63e587748c6317cc31852098be6183c317520789de192a902ccfd0936340a1fac09507020fd2901c07106fe0f0a900c06b078547fe035807ea3fb18e41aa87d10fa61c9a8fdc4bb07d6165424f86390ed247e63ef87cea3ef0a5411a51f58b2a0fac2c551f38c46148c8f8c7bf0f0f1f4c3c351ef8c721bbc3d687d6a3db12ec1f584a4a3d7188c8f4c65923cf1ef48f2c7df0fb9478e2ff847f0c4947860758150a3bf180431251dd885e10c401951db863e0c328ecc3b507b9) (ReplayFast.packedGroup 6 0x8c405e92c90dc54d3603580828ceb18d46e892211b9d19b6033827b017a1a8433a86d70d3a19b437a934c905f024c1498235047208ec0d9882ea69b18cc9a69294a6bf06e42a481fca6bb1eec36b4df38ab237ca9adc20d042633a29acc63f0c7a0064025804f009a4ae49688d1302fa36046968d6702c209141068978a6af067c170811e8d1f1eec347411f80da047a9a8c63519fa488467d52f9868e09ec0598633268e4be49a8806d033e0b841a2834d069e03041498db102324a9c6b58d83030a4d2c31f863d0c6a00bc06f83fd1a6205ec6de815b0b06207c9aac0bd0d3a4d4e33686c503614be60428089011635ac6d8819b25f14d1e0698ceb00d64d1a9a8c0b31a96360c094812319d634c49a7c06b1a354d361658345069e0ac29a5c6350826105c9a4cdbd244236ea354c065017a1aa408a534781a6033c67592bb1a2d4d1616181c7061d4d0e3ef87129c2f15042a48e16a68318d499fc09507f14cf606a80d319cd4cee1619339a4e2188a99bc187031a359a947c6e3251e0ab299ac63b0b914cce6de85491c251a563e68694a5474a8c156533185964a52997c6351ad635e42a492211aed47e62e8863923f21eba344c6890cb54cb63449274a56b174495a8784a65701540544671811a4cac033819f25f6374c31981910ce202f495286a1069e19d41a286d7059607ea995c06d01a6033c6769329a5763462338c19f25f6374c24d8191011a019c953823b001a02f406980cf19da346498c931a801b08ec04680670c661a7c35086710cea1adc3a286d703f607e4165800d00220d340a383ef0182056404e80af1a314c9e045806703724c1411886d58daa1f3437152f5a5ea1b5a992c06726094c8e6de8cfd260a034c90d5321830a057498fc0bd01424c7634e87cb0d254c6e047804b01514c66036931780fe4c5631f863d009601340bf53138826105c709467f8e7602f433f86a6a6231a8405e530f817a1a74350866d0cea1a2c39a8007800e01ea986c0bd07761a84985c7bb0e694c2603380691b754c1e0d98238a60b06e40fc5303811e4c0631a83f8a5ff18fc31985e90bba0bdc1b58344a5fb0dd423483bea5f718d431984eca5f349f4149802d04714bce31a8413082e4bc66ef92211bb94b8e2c1837509360fca953c091254d4b7e9108e148eaf035c06e92b91ad902ce1a380b30eae01bc31f863306d60d141778d531b164bc4091807d009a34e296ecd77244235e296cc09f05561a54947c7cd0ded346e026807c9a2b02540644757a5a24ab414b806f0c7e18f431a863305be0d141a68203069e02fc0c181a30336006c01881b3037605f41fe928f0eae361c6b78d1b1b4237146f08ddf02ba126c121899c8eaf01946cf875725ba08f411f8d148eaf01946d492df0ead367e31f863d02fa18d468c8d9f1ada36146e88dd3048a057424d899ca51f067c05f92ad25b23532059c29700de02cc0dd92e301664a3c0cf92f300aa4bde037807c8d531aa497ac7bb0d414bce6a992f199e604a46c552efa5de33ca947c2970c7e18cc94752ef843e37c237ec0bd0d4a0abc33dc67b0df94bb69768d7b032a3512976c18d03223582003c00707754ba6044808b1ad94b860dd805503c902ce14b863f0c6602cc1a4834d25b70b7c1b552d79ada06346a640b3a5ae0a5c037819f25c202cc10182df25764b6a970c06f1a92360409181291a5e33a4029807c81670a5c04792d5033e18fc31d82690166361c6a7812919de012c05640b3868e0a5c04792d525ae4b840db819b033e068c0c1863f0c7609a4037823d25c64ba404786350166035496e83f91b254bae2348114a5d30a0404592e90dea19b434e8d531bda019420c80bca5d30a0415652e7852e4b9603792e385be080a970c29700de080c16f8dc68d731e9c35c52df843208f496e807d19f94b76140808b0c6a104c2c18b2704621b8c338869f017a03546b3849b1b2d4b6e6ec821919e54b6601692b9006218d40d1819f07fa353c6a48d451aba358411e858309362c9a96bc63f0c760a5c04792d504d2006c955c08f015937ce3198a3b147e169c51c47578502022c6ef8da91b26386c11e80d508324a921a3c63f0c760d1c955808f0eae07bc14b8df304d24b560e182389be707bc6f992bf8c660d7c711c2df068907be3ab8daf2556370c0f7820f257d07be0f78e22a5870b2c1a792c2a54348641554e239b864aac04786331c46379414692d525420d241af928901914a861a392ab04a6375c13e808b00ce18cc0d18e27253a02f435086750dae4a5416592a0a5ab4aac6cd80d1257f3424959c04b23fd4a8695983449c471d5c6d78dc3036a4aac0478347047618fc31d829f04d20a4c11c802d257235fc0448e23105e03546cd4e2385264aac047823900464a7406481a31c4d20be13b80670c6602f495286a1069e19d41a286d7059607da3abd2ab068e08ec319825904ba01546eb8de5011609d43ab80c30306068c0cf8e271aca366c94e806501aa02f435086750dae388c6e1882f254a4a541a782cb068920be109882ea50f023c0554e2380de0a5c0dd8e2304051d5e6cd9287018a1d5c95f8d088eaf4a1c06292a102521d5a95fd2bf25554b0e155921903ed4a1e955834704ba015431f863306920dac9619286a5574aac05f92d4a5570d1c6cd863f0c764aac13792d5033e)) (q (ReplayFast.packedGroup 6 0x216431f863327460cbc1b38d672536351c1668d83272236049d3c1d305722cf2697cd4f043e358a5c8c8ab0c7a17542f3807d009e0144946845f17222ddc0eb80f71a5d4e8e4568b8b0e2622ac31f863d0c6a359c696929b1a8e0494673807d273f00640259355830205525c5c71311564d6418e86350c664e7c048929b253203840aa927d02b2031c0c1819d27362e2c9aa81291b2e4e8c5ce93a58caa4e5c6cd53a38c660cbc0888cb4a6ab18fc9ac831d06ce18ec66c9355059a33ac9c892d519d233b4137824326dd4d566819359063a18cc5ce8655272e34225c5cd0f1a8e35846708087019a018c5c5863317020cbc65a4b8ba6ea18d43199355173a13545c553558c6a18cc196832f198e134c9aa53a18f4e1a8a6cacd951a8e04d46704d95825a04ac67349719abe36540948d00915718cc4b8832f11554e7e9cc8d45273a4d3c671539d8252359a9cdc0c31a354e6603680df02394e5e31f93958b8a0d9a9c9c41f090a12e493c539185164a4a9c6c63306be0d12389d38d10b217542f2863b061e1c4c3ef86ff058607340eb853117214e3e2fd8622a71b4e340e6934482a7024431a815702a618fc31e802d003203840f2825d03014be697c8db28ed71f843e9876aa71b4e3442c830f0e261c743ef872d0dfe1f9c16181d724c617542f2863b0a6218d465c84d5194d4e3642c830f0e261f7c37f85d50bca18cc31d82c3039a075c2988ccea71316942e45261a4c21c4a3e0c7c30f814e0e35280bca6f735cc94d8d5490b318cc55f863f27060c74192832f14c6293c1b282fd157a17ec9c4937b10b20b14384872d0f9218942438a7490b3216431f863d0baa179c07680f701e604bc549898d08be05ec0c08057253601f4670537ba6f649c49be53898c662afc9c1832f149e18fc18e832514c60d9417e8abd0bf618f46b3929b1a8e4e2469682c501c21c2493e872d033a1f24312938b88e613d29c4c63d0baa179c07680f7024a2a4c673845f00a2216403e812519cd4e1e6a2882d1a514e1694d8d70a70718d45548633157e2a7c30284d50cb64e063f0937f8fa61c5418747598fa61d629bec12305894dee17e8abd0bf604ac312537987fa37ea9bbc2391b914dd61a79358a6e718cc59e832515c54dbe319936ea6e30d7c6b8536f967a0cbc56853598c664d6418f832f17dd4d663198b9d064a2d2a932d2650e254c6e6fd84131c054bae04892eaa5ff066c1a652eb846e08d401680c724f94a9e1ec803d00f54a6e0cc92a6a533024431a80e102e205526f9c32f061d1f7609481251a590a8e3ef87dd24e902de14f85e50bba0a8c1a380b3016e37ca93fcd6d0b0635e205bc29f054602cc05b8db7042a37c26f4c04f23fd13669028ce2828b051426c8d7a85470a6c31982a3069202dc31f829f06d50aa693f8b2885470a6c05b92ad053e18fc31a86330306066c0cf81a30b7e4ba41b592ff0aaa0d14165929b1bd237b494c841505460aa46a98d7108d20374354529b8c6a18cc5738add15b613546f649a584ea09dc6d8475780ca374c6e78757032a4baa26bc12919d902de14f80b725f2135c98d89a525360b7c9a78ceb268f087c6e0529b816e0a7c97c84d726360a6c9b59337255a4ba431a863325360d141a6834f03464d646a58db1268e36fc03282750dfa4d2620a841126914d66101801b037647fc9ac8d07043236b24d2c29b26d618fc31e86350c6605ec9b7806f05be0d3410180bf0346006c0548d9f134a26744c9899b022213546b0536f9a96360c9b6c1231a614dae319819f05c20d3298dc29f25f20a6c319819b25720d34016801905be47fc67581e50432367226bc29f016e4be414d863309ae4c6c0cd92b9069a4a9c00c82df23fe352c6c1812919d54c6e31a8a350c7e18f40bd89790286367c98d936a89af02dc14f92f90c6a28d414d863f0c7a20b426b804d00a64dac0be814312f14dae3198d6b19c6359c16f8129069a067c6a2482d81c24ae226bc29f016e4be48ff933d01da20b44188635146a18cc51f85a5063a0b1438486ff0e5a1f7c3f38713061a0c3c13a81452546135c32e53598436087c6758ce90376079294fc0bf253d367e6cf93591a1a056c688535982ca05746954d9f9a5a359c0b08d12816f02dc9b1829f0c7e18f42ea85e723fe0064025804d009e01449ac92b9256205f422f80d526ce08346cf53679a5e048c6a44d9fa55a367c4bc8a3101ea34ca05bd363255a4cf405b801925624d9c6cf821326b6339c670805926d3048c66e40b7816e4da4958c06d033e4ac29b4d2ad26c64cf49b393691b3d4d9e67693239b0a4a860948d4c9b3f0a6c13b80670c6616fc29c921b260902de9b1829b267a02dc13b81f100ce4ab431a8633005a009c0179367034616fc1fe85392542066c05492e903ca4d6c6cf8635146a28ec95183ed26454a86013802f0c6a0ff4016827703e2019c0a492e903ca4d6c51a8a3b25460fb49505367805e009c016936305364cf405b827703e2019c95686350c660d241a781e526b628d451d8831254a0fb42df83fd0a724a869918dd0816f4d8c14d8277255a18cc0c180b526ce0d341a482cb05c20d3c99b927d005a008400c81e500fa4d6c95080b6a6d3084c10a8d06a66f4cdc6a281851a8d4d9e0c18d85030a061c6b692a71a994d962b0922126454d8e14f9334a6c3) (q (ReplayFast.packedGroup 6 0x9fc13a8ddaa80f344c94c8d2ca7e304ec2ea80d11a264c0c9f88d9290b306ec42c81e4a80b22540ce93f8a807031c319840f0826385471394018aaa16fa9ffc1291b054d2631a93489c27104420c8415253a16fc2aa83f91c254fce1438dd6a7e3160c9fa53e986a20ac29efc1291b254f760948d84a527031c06192929b5b086410f8daca7af0f341dd4895a53606746b093d9033635541f48d4b275e353413f8d4701a2060c031808b017a1a943be87a90d421eec39a869d0f961a2c09d85d5018e030c05f8635112a001c6b285831aba0ff401893a51a5f14e41024007818e018c31985bf0aaa14e46ad8d6307a6001a44ad29b1a5e4a6c0ce8d6127b2066c6aa83e91a964ebc6a6827f1a8e03440c18063011602f4352877d0f52031c06188951a9206ec102853927c24e9632a85b2912b4a6c10e8d6287d304ec2ea819d03364a6c0c180c7017e018c31a93d7274a351c6aa8d6101a20a0c9ec889527ba4f7c05e8d0f0d3a1a7c35080370f961f343dd86930cde1b5c983820f1a924eb46a681b907d205540ac822b013d4c1e06380bf252a07dc9838d4c912b4a6c0cd93a51aaa0a0c6a380d127ae17a42ee81f105f6018c31f83671a9e084c1a8889527d14e9603993f1274a034499e8d86a74b4fc49d282130252361a9d2d3d7033a4a6c0c180bf00c64fcc1418d2b025234b46cb92991a26021c9fe93a50db54ff606380bf252a07dc9fdd3071b094fc60ce93f127f304a46cb53f788324a729f8d3f127e64f5c94d819b0bd217740f882fb0c6604a49fb8a52a5eb4bd40fd53f78caa4fd62e28d9aa7e7066c9ea53f1842e04a46cc53ef8c6a18cc1928b8ca7db364c9108d90a7cb36149d68d80a7af4f5c9f253eb842e38029f2c19b2536018c31f86331a8e3554068828327ca0d9c9e9821306a24fa419788cca7d34a6c6a3819b1aaa0d440ce8d6127b2060c9f3c0bd0d3a1f2c37a82b0a7cb4a6c0ce8d6127b2066c6aa82831a8e034409d85d50306031c05f80630c6a4f7405e869d0f961a4c9ef8d0f006e34ac69480e102aa056404f823b07f24bac6ae93e39a9a160c9f0c5c51ac90fa694d8d47017e18d401780d701c20ff40098d291aba0fa40b280a0a7bf4a6c6a39299025e34a29eec08b010e35349edd3bf1a1d4f6631a8411082a35749108d5aa7af066c16693d5825236329e9cddb059a353a965c633051a4bfa964c013017a4b243374d398bd2177409781291a72354c06f806d023604740cf82f29b4336846e2809325954f46170938ca79f037c9e453cda78e35fa9d6c1bd27594f2e036811ca79301b40d0811aa78f0c2c6eb53c5837a09b29e1c2891b614f0606f92b0877b1a9c1de873b8e461cea9dfc08f04a608d29ded38f277749c4161531da63a02f29dcc05504b24ede0de81e4a76b1a7c05e53b38122035c0aa53b19b8a0c2c6ed4e238c66388a9d7c09317154eb60498251046d34ae0928d2aa7570a642e452e783764b9a4b8cd9512e14e4630e8304a6cf03440658d871b024a3468952d58c664b529aac06f27214b560cd828d069125ce152835890b3024431f863d0c6a006402c805526a91c8619283548d9b0a2411c45d58e264a6c04880a90596216431a85e90bba18cc2ea834f2756031c0c1819b033a0bec96a807726ce25cc9d6812f025234a49bd8d4d01c209fc0aa833302b21c843be86cd03614eb603180911b1a365c6c2827f06661c849d2c77d0d4a02f420893011b254d9e0cd819d274a4a6c0cd819d02524d9c9bd53a59b1a4e946cb53aba70e1c4a9d3c19503264e069c09274a7471f8438ac7d30e294e1e93e80e125361f746948d2b825e351a2eac71301522164039929b012218fc2ea85e90bca177431d8d9512e234ac9d3812f025234a49c393a31a9d4e9e94d80731b2a25c4048863f0baa17a42f285dd0c76361c6a381251a5a20b49d1d29901c20bec14592d5057609bc0dd805903d6041422a852e9a57087c6cc81291ac522ae939938e8e271c4c695934f1156338a9cec2b903c922ae42c939d115602a41718d70a73b4e746a2539780e20dfc1e0532b84ba0aea946c08f04ba4caa5c8c7c10e5122ae6b582171af91c4e4558ce301da216407987131ad2075c5c84b9d843635f25c8c06b0c7e18f40bd807d251a285a389c8ab0e26338a5c5c1c3052208e2389c71323fd22ae0978d668e2703b431f863d0baa179c02e805508be05fc0a9c0f301ee27ea054c63f0c7a18cc3898b8b015234ac0bd8153065e03cc51241538e264e8c0548b8b1a5621645c8812f19c502a638993a317162164054815311562e443ee8cdc915721643898b8b2746048c0a9c63301522e7494d9359063a22ac0a9819d26cf358432a93971ac9054e31f9359063a054c1b348aba53618fc9ac831d06ce35240e982b915a102a694d863f26b20c741b388ab0c660cbc9b380a91a964e449d38d4881534a6c9b393ad065e024431f9359063a0d9c31e8635015205540c093ab012218fc9ac831d06ce015412e80ac81534a6c69480910c6600640a493ab144a0594687825d01514eb694d93670c7e4d6418e8367115649f401693a91a96054c9d5cd490422358a9d4c28b04054dbe311936d8c721efc3e987d0a6cf4a6c166936d0c7e4d6418e836711564e449d4936f03a64d9a9d4c2b926b11b863d686e0a7471c4c4559359063a) (ReplayFast.packedGroup 6 0xfe61f4830b1afd04769ed93d9033e4c1c1f4811d1b7e37f46bd83f9119b0c2c6e946f9a5be386a1fcc3e91af602240c180c7018602fc0318635047200c40d981bd07fa36ac70d820f08264abc29c85490786385208ed3db27b2067c0c180630c7e18d43198419023a0d9c1fc88cd011202f435087bb0e6a373437c8d831b7236f46d993018caa4c0237cc0c727ae1be4109820f1b414f5e31f819f06ce031c05f86350c6606cc0da93770472368432a8d851ba24c061a8849b17c11be620c818300c6022405e86a10f761b5c31f819f06ce4abc0fb854905964f5c32a93010df2364c24d93eea7af14e406380c3017e37e46e4823900620f1a980c6550df20d4498093ee8df3022420c86350c662f8437c93018936377a466c63f27b2067c1b3841907d2060c3198d6b1ae6359c6b7865504260d4446686f887f34f640cf811d08320fa40c1808b07f235ac6b98d671ade084c1a886f8823b10649ed83e9030602fc0318635023a17546b5930125d235b493f80bd0b0648841fe86a1265e35dc1b683810f7635d439a93d6a6030fa40c180c7018602fc0318239277e4eb401881b31a2235a4043820f255e14e42a483c31aed047620c93db27b2060c06380c3017e018c04480bd0d421eec36b83f92602360c6c293e50472083c01693fd05960472980c41927b6060c0318089017a1a843dd873507f2373435187a70ef61a743e5869327b2067c06380bf283a1954a0d849b1ba208d49df823b2602348aa0ec089018e02fc6e48235277e08ec9808d1ea837060c27054198caa126c27054138c6a18cc6e48dd10caa126c6614dcd818e02fc031863507c60ff4018836d070208e46e68db1283219d21fcc41927b6060c0318089017a1a7c3e687450dc61adc9ec819f017e18d41fc9412a83315249eb5413811210640c186350c664f841858db926ee37ec24d85830462331c1f883f30c9e50629f0c30b1b194f6e9ec819f07d2031c06880d30196359c6c694131b0d4f66983807507d2060c06380bf00c635146a58d61011250549ec93e11a9a08e401881bd1a92083ca0d8d65050a507495780d301964f6c6a7541d818614e42a483c71ab5506e03a83e91a8a4c1c6b080bf018e4f846a682391a9606f46a4820f27b25054044818300c618cc2df8539283e4abc13b941ca55f4abc0fc53e180ea4c1c6b093d91a9650541f48d450112060c06380630c6609f4a0d8d650b7e14e49f081f90db61df435280bd283f034ca0ec5c51a9d506e03a8d4b04fa4c1c6b093d9282a0fa46a280890306018c31a863310b2357424d8583198e193c6a380d1017a1a7c3e686b70dc61d1411883f107e650662ce800f06f60df48fc815f028d4c1e03a81a11a964c1c9f0c2171ac54c1e03a81a11a96068c6aa8d470bd2177417d930726ea4fbca0a83e91a8a022414180d10306018c9f086db0efa1a9405e83ed268235729f0c283063e07da983c0750342352ca0a83e91a8a02240d18d550506351c06885e90bba0bec0c180c700c618d4319930703f214e4a0c85bf1a9e35942a48d5b2442357420980bd0d3a1f2c34993e0a83350541f48d450112351c0688d550306018c31f829f06ce4d6435d8d650b521be2a0ac0c7017e06cc0dc82391a994c1e03180750342068c6aa83e91a8a352c6a380d1260e0a0c36987cb0dea505415893d2a82b068403a83e91a8a068c6aa86db0efa1a6c9f0d3e127f70c2c6a653e187d206846a280891a8e034406380bf046a4efc11d93011a1d4c1e04482830306031c05f8635260e1b6c369877d0f961a9437a80bd0616353411c8235006208ec1fe82ab1aba353c20993e080eb4fec03a54139a264efc9ffc30b1b094fee18e810b07d250540d253f5847608d29eac0c70c6616fc29c86ad03f501d603a93d4a433160c6e446f9850a018c06993e68d7709dc06386330b7e14e40fc86ada4320ac203ac1290db2365c35693ff07d2359c35d80750df209dc13e8d871b0a389615c92ac8df30fa46b380890306031c05f80630c66362c1af8d8701a638946cd85bf0a720ac437c87bb0dae07e498293faa6cf08e46c24e259b0e1064417866d1b091ab609483e91c4a1b643568d668db3068c6c646ada7fe04a435686bb842e3662356c1291c4a365c1a780751b191aae3e987b10ba101d69ff81290c660d14165807504ee0a149fa8d8680eb018c06e86ab1b26126c20880890306030c03993fd0db61df435286790d5a1aec05e8115028e4cf403a846902b236449b381b507820db400946ab8306031c05f863524420ff46c8803108d208e408a8d850d5609f436c92949c4b4ffc08585e90bba0c7416682fb2826505471294178c660c945294e25842e3892a0ac10b00e613c44b85413863a042c1f484d103494fbe18f93eea82318d43198b45065e2f82a07c213281b085c6f1540b80b203faa03c2b906cd501634786f8a6ef031c05f81b303724dda9f8c15b02ba34ec68f805301554c0601b9300a7bb14e42df530182ba027a44acdd7275a36ba42cc0bf26010fa61f4889527fe031c05f86350c664ebca028d2d1c262162696c08b010e023468c8d2ba606374242cd3af112a4f7444a819b2536060c05f80630c6a4fc469581291b1a501c696827f006e038405e81550d3a05643e58693013e08ec12188591b014fc603980d1267a032c9f88d86a813)))) (q (q (ReplayFast.packedGroup 6 0x4fc40a3800f27da0c2c6fc8e0324424de46fd53ed8d461e9c3bd93eca7e3060c05f815927da0c2c9f88d8ca7db37246e98dd727b7195427046a78d4e02f2989cd6109363572971d2e304fe0a046fc8d991c054b8e9d78dc91b9e36649894d919b224a84709c1a309a20c2c7098d8ca54301d49d792a11b094b7e3dd8672a58319d42098dd6a51b4c4c9714d91a51a364494fd3f91ac136469468635093636449108d93025235726c8c8591b2204a46ad528d80ea21649d78d2f033e0c2c6ac4dad8c6a17149fb8e1528064a4a6acc6351bf237f4910849b1bf534be33a849b1ba521661f48075275e4ba40c18063261e4b0442c8d7f1ada4f6c14080bc90b336b494f885925824c3c1f48075275e4ba40c180631a5e356405e93ed0c6a18cc0d2928d068d356694f8859000e0fa403a93af25d2060c34f87cd0d6e051c06e92df1aa934be94f885925824c3c1f48075275e4ba40c180631a5e02f46ac93ed83464b8e6e482811c05356603a93af07d206941a38281264534be42c8d2f09a2068c70986d89a5f4a7c003807507d2069495f8d8b02524a7c9608075018e030c05f86351ac2126c6ae83fd1a5e0e046ac529f90b24b0498783e900ea4ebc974818300c6042c0cf811d1b92380c14080bd0d3e1f343a2929f25c637ea94fc3e900ea4ebc97492c10306018c42c930f1c06372414080bd018e030c05f863507fa34bc1c08df69b5b04fc6d6528d850235346e98469193e16b46514dad9b5a067c0038075257e354e6c581291aa536b60ac885925824c3c00383e900ea4ebc974818300c637247018d8d0502056c0ae80bd1a76347c34f928d253e1f346d2823b0cde1b8c6d653dba5824c3c03a83e9018e030c05f863527b20ff469783811ae921661f48075275e4ba4960818300c64c3c98980bd0d461e9c3bd885927b24f6c6eb8dd11b0a4a849f2d4191ba54f6e987885906164f6603a93af07d24f5e2ea927fa4fe35fa9bcc58307e502ae05f80aaa54301d49d781a125414d1e31a86330caa126c50a531384fe4fca697c6a10f761cd41b6803100c60f3469783baa5834c3c20b84151c4e06849608d9aa61f17140035307a57e362a977c6d91b2d4b8695f8deca5bf4afc6a94007800e4b7c6ed819f1b0e04a46a752df80ea4ebc0038dc507d20c2c6b74d998c6650022aac21f07a60ef2003d2df000d0ef6031930e800f4b8403a80c70c6616fc2aa8539000e0fa49d792e90306018c36c8d851b1a36646c88d9704ea067c1e984151a8e02f423483bca5bf01d49d7800707d24b7a970c3e900ea001c05993af1b1a4b7e6c2830b1acd0b3e16791f8a527488470d4dad80ea4ebc6e483e925d202fc0318635007606dc009823106da160c9bc40078c76001c2e444d7a62638642078e1e823b37f40d08d54800f001c08e823b09ae08f411f8dac9c471a7405e4dad80ea388c0d08dab1b5a37b2711c1291a1e4b846a444d780ea001c9d780731ba6068426b8d4c823b18ec03a80c70c6616fc2aa800707d24ebc974818300c618fc711826d260604746e98dd51b9e37440d1821f081e1b3c951411d8c7601d431f93af1c4609b498180c70c6616fc2aa800707d24ba40c1806304ea04740d18e1325260d446bb8d79081e1bf208ec075018e18cc2df855507d24ebc974818300c6047470a8e1b081e4a8a949c0070616384a711c075000e4ebc1f4863f016e0d9c70983511456087c6be830b1ba9384e6fe81a102523552003c075018e02fc31a86331c2618ec2e484d107d201d49d792e90306018c08e8007034a1b3c05e81fb0d3a1f2c37a93e91bce36b617192928d9f502413c8dc883f702f4951869d0f961bd49f48dc9047a3692003c4d100ea04741f493af25d2060c03180071c460d3c0fd827527cd07ee03a819f275e4a82003c07509a2067c08e93af000e09d46e3400787d201d49d792e90306018c05e869d0d421f2c3dd868b0e6a04a4003411d80ea0fa40398dad25de4a4c17182df034901d61f4818300c64c1c9ec819f0d9e01d46b58d831b7236fc9a4808901a202f434e87cb0dea04746d9934727d104762e2811c80eb031c08e9307017e018c03a81fb1b2e034496f85c51bc20d4435d81b3037208e46e941fb8d9e031c319811d0b7e14e41f48183017e018c31a92df03f6359c06892dd26ce08e401881b307fa4abc0468d78a6cf4ba46b681b9255d4b7631a8411082a4b720fdd2df0d9e031c319811d0b7e14e40c180630c6a02240fd936727ae4abc208841527d94f5e06985c51b0d4d9e06380bf036606e49b341fb81124b7c03a86cf018e18cc08e85bf0a72060c05f80630c6a17942ee80d10aba0ebc91093d7036606e411c86750822126c05e86a10d461eec3d386d70ef607ec19784e0a7af4abc0fc84110da61f2c2e286f527d2377a96fc11d0426085c2e28de280eb1b3c0638633023a16fc29c93d9033e4c1c03a818300c64dec6c693771bfa0224068929d27d64aba94ec635082210546fd8dcda44237e2367c11d27b2067c367828304ee17146ed46cf823a4f640cf8db904f217146d9411da7b2067c08e83f987f20a141438db887f3370c1418e02823b4f6c9ec819f260e0fa40c180c7017e018c08e8dc31afe380c713929d011202f434e87cb0d161b3c1fc8dd7047208d40d981bd047636bc107803b255e01ec0ef85651c51) (q (ReplayFast.packedGroup 6 0x32208cc3f105164ebc0a080070c6a18cc08c834d059617141a387450b5a13b41f3474582320fc4003863305160d3417793af028202240318d4d25c60a046ae80bd1b164f8434f45ad811218d431980dd08d2327c65185ad0d5104661f8828b275e0504044800700c6171494680bd0d3e1f343a292e12432022403183f1275e17149468118a5c3372470192e31b1637ea08cc0bd06161a8c3d3877b02824f6c08c5293831e4b8270ace151bf548661f88dcda75e233600386350c6613b44664d8b86ea4de21f3c3e71ba502b615c80ac9a73063c0c88dfc9297001c319828d06920d7c6c543f1800e18cc1f8828d06920d7c69c8d8a8d6f4bd405e43f18282001c31a894b07e2171498d893f1b990fc64a580070c6a18cc1f8864f89da37f21f8c94b1b720504044800700c618d431981910b8a0fe470180bd0d3e1f3435b86e30e8a24fc6fc8071244237ec70a80c9051237240dc858326f2331c11883f1001e0dec1be864f0b3a051c26191f89c2b18d40499219128924fe7018db90c6a17942ee83af0a92158449f8943197e03241448dc9056a08ac592494b8282001c31a8633129613b431a85c527ee389c20b8413252638524a5c3bd12954f0e15c82349297050400386350c6617149fe8dbf1b8619544a5894d01920c2c9e153fd831e022403185c507f202f435187a70ef64ff4a00830b00e2001ca01818f02824f6aa07c15d268d4ff60a080070c6a17942ee86330ac238549fe8549127e330c185865528074a7c6e95401831e022403180bd27fb0c2c08c53f98e664f863e687449c2b18d43198e151c3219544a5830b1b9e4a7e144929e9a2f36c40a28d16a7bf347c0a28dc887f700bc1fd536b9c0618cc14d8007069201cc31f84f106d64dac4b84141877a05029dfc5e50bba18cc1398074a5c304ec3198185266e3634177834c9c270a349714e0d8c6a36b604a83fc9b5709ec1428db29a5701bc14580c89a2736140a28d128cdb17942ee86330cd9225614c8d9890b3018c29c940f255d091e0c78089048d1b6e32891f88cdb0a3c03a41198d421eec36b8dd701262e2c6e1831d07f2001c03188950512083c0da823903ee008c01682cb059a04646b24547875e103c1f48dd08a8b09e41418db287870a5498343bd8c6a18cc00384ec848f037416686a8828318d46d683c30282488470a8247077a0c2c6fe93e107cf389c2a28281082e022403181b907ce152436d92ae877b032c69542479b5a0f0c71386350282488470a8417012a02246e98b8b1b7e0a142a48547048e37f40c783bc8a8f0f0c6e9814101a621641448de0877b02545c58dbf0cda18d49108e150a8e0ef436dc2131bc119b631a92211c2a0f341fa8e0c8a8f001c14492e282830f0c0a080d11b2d051614493be828336b41e18e271c36104c0a08dfd048e374c2c181450a8b36fc97080b2828b36b41e18e27048e374c044813b0c660f9c6f08213157e051433643e7800e18cc14693df0691091e044800700c618cc0498b8b052636fc11c834d050a06cc0de82cb1b56083c0fb86db0efa1a949f080bc82830f0c0a093af119905061e188cd078636fc6d68e27082602240c78063050e02f424a849d028237841098093050e4a8c11d8237036606f49578dab0a8e151412391f88283024c34f87cd0cde1a743e58693078602240318289277e08d411c8d25047606cc01b8e13013e0f9c0a08012a7e714fc6e052f9a5f236da971c0950c6a4b8c1fe53f1812a37aa701c3471c050f0e9a083c290b3025400380cb25422162709c037014537ae11c803107f50f0e24d8dad27ee06440448e1f07864fc46e893f31bf60a5c1468deb1c254fce24d8da927e336b49fb808903220f0c139806309360a246ef80d301822e2c6de8e1f052637ec32a85b30a8238722d9c0bd0d4a1df43d485b29b530c2c6e843c39b5a126c70f83c31ba20a049fb81910112018c6d480bd1bd703446c94da99b5a126c70f83c31ba20a0400386330d421eec36b830b1bf60d341a482cb1bd636a46de43c39b5a126c70f93f7032202241e180d30196377c9df8d229c2736f46ef82130cd936a61778e128787018c0498b8b047236f40118031036606f41428da9041e4abc29c83c3266537ae0319295042637ac1af8ddea7db034c2078554a7c306146cb46ad84261ab494a53df86be37b29ecc0d3082a150c2aa530f84264aba983c093254308e4011929f812603226d6cdad25424a7a971c02501914a8631a933f25414afe11e80b6a543126c6d68e13a7be4c4a6d6c06d1b5a384c6fe829b26d637b2709c0070616384c6e94dad893601b46d68635267e37ec14d936b1bd536b6003830b1b5a34bc709c093052a03226eec093052a08e4018863507f936b6185849b0c6a0ebc1f4933f1ba10fa62f285dd0c66024c5c5829500eb15742df400787d2001c06980cb00ea35bc68893030b8a4f626c8cd990b8a37726a9ce2708d23592695d3031a4921666e98d19093634aa03ac00701a6034403a8d87260e001c0688075275e4f846c2400780ea0fa4063863510b2001c6bb92211b324f62003cd531c26001a6a9d2a1000f01d49d78d53261e031c42c92e3068e0a0400392bf1b8d354e9878075000e21646d68d9107d24ebc974818300c602f49f692bf033e354a9f6c6a30f4e1dec34f87cd0e8a1adc97481830c6a) (ReplayFast.packedGroup 6 0xa642df85391afa4fb40c48d668a8f0db40028d6f000e18d431984ed000a35ac0468279001a35ec9ec8d7c80eb0ebc2f285dd0c6601d21fec64f1ab50db600280070c6a0db46b9937b01221be21b6c5c5000e18d41b693af051619c499f8d9086db0014003863506da151c04a922107fa35dc01781568a8f0db42e280070c6a17a42ee86330e6a4a6c33882fb09da0a2494d80050baa18cc4b38d110cea151c6de8d5d0caa0b3411582b515a5344631a8091000e055c070929b000a17542c18d1292cf18d4048800702ae038494d8d3e8e6b00140038d771b2201c494f436d800e18d431984ed0bba17142f283af0ac20fe4002800700c618d4319800d12ce0f8c04a83fd005e0db41c0927d1aea35fc6bd932f079a105c32a83bb12d21cd43dd86a1017a032c9818d1092cf17742e285e5075e15841fc80050baa001c2f4863309ae259c94d867105f60a24691808b1aa6160c9998e1b1aba19546c54d538c6a0244003815701ae4a6c002800d1aca354c6e182cd0d5203446cd49678bba17941d78561000a001c3198d7f1ad635ec6c886550a92024c1448967019119c631a86709b2300149eb4d8b88d232c2691c5dd0bca0ebc2b08dd31a66348a6a1c0050baa344c69f8583028135062c18d4c9a7f359469ec1251a8505060a08d5c9a7735840928d409a67375c2a48db09a4718cc6eb8db11a9a19541668b9a9a2702ec6a64b8b850636c24a5c5431af91cc69bd8d730c6a024400386f982ae03840928d3a8ce302440ab80210191193e0928d3c8283049469f4119a536353431a8091000e055c07080bb824a34ca03bc7310d1500360c981971ac24a6c6bd4005800a03440698d87001a0014068894a801b001406980d11b0e02ec003814100ee18d4327828b25c604647018dfb0b060034554464f8176050400280cb00ee18d408c8d1f1c0636e49818dfb0b064fac55445559b72380c31a85e50bba15846fc8549197d046618580bb800a034c0688d87000a032c0688d1280ef171400280d31b55003603b80058282001c08c8005017600342aa834701660ac420b934b1bb24b0410986708aab00340028119000e18fc31985a505360d241a6834f0596193c9a092db063a02ec9b586f90aaa4d246df46f99bbe10446f0464f8b4a0c7400383c326823744208936b1ba5003600280070c6a18cc006929d0c9d0036185800c8d9f4fbca08400d800a04640a08007001a4fdc15883f1082e104c97d85468d5b0d44a0845478c6a1be21f8c63f0c6a380c6eb80931716370c1b38d9b04260d4452e42b1a5e63792006c005000e0f0c006867508220ef46e9400da682151a002c1190282362c00282b1068e02cc1f8800d1a4619c603180730c6a17942ee8633155a2aa42d3822b0b064d94553400d8232001415880b307e20d1c6c58141011204ec00380630c6a17942ee86331bb236c41098aad1552169c5538561075e19d433892d7017a003495142b1800a0464003863f0c660a6c1a4834d25b618cc002829b0232001c6c582b104ea1ab41a4834f0b4a0c74044806326d637046df821f03224f9a356cd8b056209d40038633000a16b614d834d05960d241a7855580c61ab2158c0070c66001414d834d0596018c9a08dd91baa0ac46cc82ef25f6373c1e985ac8563362c0038119000a0a6c6ec8dd5043e18cc2df8539268237441a682cb0b4a0c74044813b00c636c49b589a50d6e19c497640059b220ac40448d8b023200149d786cf0c660a646d0830b0b7e225429c8df90aaa38026d0c299275e18cc2df88950a72373c2aa8dd4800b00146c8c11926691d5e0d9823704764a8a002c2b11b1604640448063000a1d5ca0480bd0d3a1f2c345830b1bf236e410981b910b2480c6fb92a71c011d5e0038757078637223abc2b11b1602240318279017a1a743e586f50eae36c410993e91b090ac60c781851b19001600281192812362c0a0808900c602f4158830b1b710ac635087bb0dae1a743e586f500c6084c94a93050596150c15893ef1c0100161d78d8b07d24efc6e4818f000a0f4c6ea4d8b8232050400386351b9a36446f280b31b6636846c58dd91b8a160ca068aa89bb30a4c9834da1816636cc6f2863f0c6a17942ee863b075e15242b08cbf154e083c6d082250b0608ac6ef8b25260609b26d0cdc5052636826c8cdcd063a0464044800700c618cc2d2829b1bc64c1c1a685bf1b8a0b2c29c8dd91b2236cc9b5821704fa37840c886b69bb3001c14d86330b7e0d342f285dd075e157416f8dd89b9b046499a81191b57001c1e193b09b1718d49784d2384264be2466c2351b911e4e35587928eaf001c1e147458caa152466140058112018c05e86a10f761b5c34e87cb0dea1a2c6d88dc9042601ec00281f7063e0ac2357cde108d2353a2d6c3af1ba637446a683750eae11a4357873b07710fc61fc8dab03dd0f9e4d2827d1b6504660a080070c6a18cc14f83f100de4ebc145811907ce36442d68e03019225342d589448b5b4fdc46643e785160ebc97185c509ad04661f8828b000e4a4c1f8828b275e01bc14f81410276001c31f863d0c6a18cc08c83e7069a0bbc6c8834726464b8c064808f128a05f42c188131b26057469143e782320fc414593af00de0a7c0a080071b2216b46e6830b07cd16b670192e31c2a03221f3c6350c66375c6e48655129a))) (q (ReplayFast.packedGroup 6 0xbec2a38347044a4eb40a28235047205f411d81b307fa16b46dd8d4b1b06345c6ce837501ba057402080cd00260fc404f45ad859a356c6a38d491a1e15240668d6304224aba1fec3fd0b5a4fcc6dd45ad9c2e0ff631a8b89028626d21a3c34707fa0c2c6d845478bba17942b0863f0c7a18d46e18d651c320b34714854317124f340a1814502fa26d224bc2fb1aba0b345cd830b064a37449e18b4887fb0b349fd434786160d1a1fdc005061633b205ac00d0cda031c05f81a107f60c2c1fe80b51ba50ff61de823887f717742f28561000a18d43198ceb1a1233ec26c87451a050036006809305124a821f8d2df0d2d0ef6011828f803601f2051d31d01450036006828f0df235ca147d2fb1a71003631a86330b8a055c006828f061637ec701858309da0db60028cf5075e01c431a8d590102013402593151b3e2842147c00d0b8a055c2ee80050bca15841b68cf51bf636e46fc8e0300d615242c1828f0aa90db62e2836d001b17140ab85e90bba003417d86350c6637246e88db11a9a375c1668347075e13b431a86331ba634bc32a8b8c868f375c31a85e50bba18cc6e785611a662e245cd8b970283127424a86510b0215e48fc40bb8ca6125a006c00d0b8a055c1a392fb075e02ec31a836d1bf636346ac8e030b064c640a08a1102ba347a1b6c30b02ad0d1e2ee85e50ac202ec036830b1bf636e46fc8e03127e15242c1828f82864c5c50e4157a4fe1c4a05dc005061633d205acdd70bca17746e785611a66504a006cdd1016a375c2098db100ce00146768d6d00da00349748d85017602f406693288283012c0368080817718d431984ed0d461e9c3bd8dd708264f946e440b580da0a3c03ac0c9004e046a006c00d04fe09f46dc400d97163722003c49b1bd900161de800d07e2001c31a8157012a02ec0ab8095001a001431a80751ada0a4c6f54075828200146b78d6b042618d40ab922107c600342ea85e50bba01d41a38561265e08ac51c930325a101d603a80b50172003400386330b59055e1de814100ea02d405c800d000a001c03186331ad635bc109815701264ab4149823904760d241a681b32585055e0028075016a02e400680070c6636442d68d6c80eb0ef40038157001a0fec1b6807487f700340038e130c9d01d61de8157028218d4910800d000a018c2f285dd1ad635dc6b7821304ee01d41a38561082e15249b38855105d055e1de800d02ae0fc6003836d8c660a5c1a682df000a35c20abc00d0bd217740ab836d2536193c1f3d2d525960d7c17b436d81a200146b34157801a001c31a85e90bba18cc1b6827306920d341f880912536055c17b802d06be08e41f3932287e30034003863304e60d240028d6b04ee4dc46b7436d86da0ef6003938686db0504006831d000a35bc6bc8d6b06da1044209936b1af50db610980051af20234006800700c618cc05e882f0d4236446b687bb05361b5c998834c8283003400280070bd21774319828d06920d341af938505ed003600287312682003205dc3fb02ad01d631a9221000a001c0318ddd1c1a00bc1c0927d1aea35bc6bb8d6b1ada00f41e680d3042601ec34587cb0da6252c982400d801a01d49d78d910c6a0244003815701c24a6c0a0800d00ea4ebc6c886350122001c0ab80e1253600142ea93af017501d600280070c6a18cc33a836d001a01d41fc83bd0c6a0244003815701c24a6c0a0800d07f20db403a83bd000a17542a3822507fa0ac420983ed07e10ff697586350122001c0ab80e10c9e4a6c3578671011a0ff2357cd4f024a34d21dec005000e35fc6c88d6f1af235dc6b5808d08261be410980d30126001403180bd0d3a1a843e587bb0dea1b5c1de8d45059a1d5c0fb43bd8426034c04983bd005a08dc11d82ac877b001c038811a80eb003403a93af0779151e00285d52536046431a8091000e055c07087dc877b364431a8091000e055c070929b1a8502ee08c80bb0b0634f208ccd411ac901d639a8635000e18cc276800d06da01d4048929b0c6a001c0ab80e10ce200341b683f900ea4a6c2a386350122001c0ab80d70bd2177417d864f075e135c08c83bd25d60ff611d83fc8a8f17741d785e50ac2023470f8d5d1c364ccc234892e87fb084c03192a2877b377c9e98d4f0d5e0234354411980ea4a6c32783af09ae018c08c8d2312ce377c04581b926664c3a03ac3af0bba17942b080051afe35ac2a480051ade084c31983bd1af6195455d400d800a001c03a800d00de0a6444a8d7701220322006c735000e18d431984ed06da0034048929b000e18d40ab80e10ce20db403a800d01224a6c003864f0c6a055c01080e10a8e0a5401785451a260ff41e381410372022c42c84111a75151e00380c8801b151400280070c6a18cc6bc8d6b09da001400383c31ada17540468d6f0426034c031800d1af64b7411592a2892f125c24791f880eb001c31a85470122055c01080750532032203ac54725361cd41b6864f0c6a0244003815701c201d414a811902811cd600280070df318d4319867589da0032327c0d101a6361a08cc375081e02342a286350122001c0ab80e12536018c05e869f0d421f343dd866f0dae046432786719a960494698464f8c6a0244003815701c2035c94d80630372004c01c8d351a52084c16692948a8f0db400286331ade35e413c808d0a8e) (q (ReplayFast.packedGroup 6 0x342205ec04f00de003405e80b500f906be01783aa817b013c14593af00de003494d80050c6633f46738ce119da02340c4806504fe171468484130b060ac46818655048e2fbc2d887a90efa1a940d780bc848f104c13f8005253633840328ce70312023412380bd0246033466e929919b10ac6048819d0191091e35187a70e3e09fc0028ce703120b2c1a783330caa340c0ce92fa83f70014679404f801a013c0028157823a33d2027c00d253617a42ee82fb009e04768ff80b5809a024431f863d0c6a4e7a041c06500ce352a027c13b01524a6c04880050c6a18cc6758cfd19ce33840338283011a062416685c51a12104c2c18ced25d64eb40a28289047208ec6748cd9005a033402080a324fa0fac0ce8b8d0caa340a006c00d009e020c6b98d671ade0d4431f8367000a338c6f48d6f275e35b431f863b1ad209a411e8b9d1455020e027800d275e01fe2e28156809f00340378005009e020c67a404f801a01bc04193af07f500360278d6b00ce35e4046800d1ae615146b7863f06ce359c0c480d5023a01fc6bf8413016901fe06a8d7306a235ac033871303f60fb4356807f05964f5497d41fb811a03540c480670169050604991f6823b00340278d731ad615146b78d6701aa35e4046818900ce35ec96e80b5817a1a743e586f527d201fe10a8d7c809f02d40068dfb266a376c6c680d51b7209dc033800519ea18cc03f804f1bd236940da92fb017e031c2df853903f21b4c3e586f5055a08ec11e88cc82330a542df4081818e13b2027c00519ea01ac1068081009e369203fcd8d030a001467a806b011237f4208807f01260a54147823880ff001467a8ddb01aa019c13b806b1c0208540fd804f00fd02d61b6800d0a8a063c044863f0bd217743198367068e02fc06380b51b7a377c70f8d9300ce0d4406a83fd1c36068417d8d5d26b20b345a7830b0b5637449fa86fc816b0d1c06380bf0c7e00341b3836d0bd2177405a84d103420bec08c823507f209640a08d831b0e366c6a38d81059a0834a0b811c828308ec2f485dd05f61b3c24a849d0a8a063c044814106a203549ac83ed048e16042bc82b11a960b3c08e42b180ce1bf2123cdc31b5e019c10692a4828317a42ee82fb0d9e12746d98de527a604749ba91fb0c660c945b6411d8d9e125424e863302824d6208cc5e90bba0bec31f83670a8a4ec49ff86cf092a1274319835101aa4d641f68119278e160c2c085791b620b341238b4f0c0a47e205ac63f001a0d9c1b680b5023a36cc6c382b11bca378403383f0868f18fc006836706da151431a8633068e36f46ef8d9300ce0d4406a83fd09da386a1fecd931c3e063c04486350c664fdc32a80bd17c21a740a19352868f00341b6834707fa4bec08e41418b0215e436d8b4e823b18fc006836706da047495980050c6a18cc6848ce709b2340c1a8865517c1047631f83670c7a18cc0be83f9018a04741a8814109ae019c46586551b7d047631f863d02fa04746cd8d97268e151e68d8d9e828318d4319835109ae104c1f88d2502ba27144e781411395135e31a8e271a4e126c0ae89c4823b00146848ce7023a340a1fec63f06ce36cc6c382b11bca019c1f892fb1bc10fe6049863f0c764b3411a43f18a8a063c04486350c66126c32a8be1035e0f0627080bd27421dea1b6c36d01260a5411c86330b7e00c401185e50bba0f042ae436d801a0db41f88dbd1ba206e40338ddf1b260d4406a86bb042a38721f8c00d06da02d40d0830b0a8a37146d88d851a9a3754033835101aa0b3410a93d486db36a41a3c6350c6613b405a41a58d4602f205ac63f001a0d9c1fd92b30c7e18f40be830b0c6a371468c8d851ba605741a8849b1389003600680bf018e02d42e281570472006c00291ff19c502d600680c7017e00142f285dd016a0d1c67a85c5034a372411c803107e106961a385c52636380c1fc800d1b724ddc6fd800519ea02d40c180c30b060db40d286d92576019c0028cf50112347c06680bd0d3e1f3437180810462013c1218da486db06841b64347868e00149a68cfc868f17141fc80b5001a031c05f863f0c7a17a42f285dd068e0bec1fe93ad028a08e40be803107e20224002863519d633846848ce719d2336403382cd082601040ae80cd136e4c841f589b087fb00341a385c501860fec95d85e90bba0bec31f863d02fa0c2c1fe4497a736367a1fec6350c66375c6d88d191a9a3614166815d136226dc0a089ba87e3156490043478b8a003406380bf03420d1c98c83fd0036012c11c83f087fb030c04043f18616375c68c8d85281e374a1a3c0050c7e18f46848d0319ce0c2c676814502fa0476a078cd8816b02240068183261219b426b83f9016a37ec6dc8e031bf24ddc1ba8549023a355406e83470b0637249ef93ad1b4a0104009866f0f9a1a7c39980bd25fa033497743478bba36e43368e031bf215240028cf50bca158431f863d0aaa050c50e939b02f504766dc866d1c0637e42a485dd0bca158431f863d0c6a042c08e8d8d093615542c18dc927be05140ae817d141d02d62ee800d0cda17942b080c7017e17a431980b51b7a387c99984970cda387c99985dd0bca158431f863d0c6a18cc0d08e1b0caa330c18581431ba228840a2817c816b003433683f90bba17942b084d7261202240c180c7017e18fc31e85e9016a) (ReplayFast.packedGroup 6 0x1eae25f86388f5309dc2a085ae8f4f0b0c38087a18e4e0d52132c26504c6192a3cdd3430f9d1e661bf83a48f2f07b43cac031074d1e462f9864a8f031e041a1478b804607923c4c4c30ea91e0e32886fe8f030a6c2a3477f80964a1a135c29b0191099e135864704cd1df690785268e9309d43a4477b8d9a19923b8c769093d1d9e0cf811e8ecb0154943475d86fe0ea23abc05301611d5631c86d906ad0e161c283830be11d4e16987518e161bfa3a6c275047a06dc3a4d28f04611cd60678041048a1cd23a3c23f055d1d1606f811a8e8712ec3a0c66705f348e416142f185e2178c17c473f88324e9239ac08725b1028e04380a28e63019c95746bb80ce1aea35bc0670d6d1cbe0c693a68e5b09e49f4472b80d24d7a391c41125f91c7e02c921c8e3b01c4064471384fa4c9a26cc00509b11c4602c81e48e1f0014902407b80c601ea0fbc06703ed08c60458230828f02240a343bb80d20eea04fc087013d0ee603483b8877f01a41df41fd80ce07f20fcc06703f10456032811487df02341f740a1810e0282052c08701490fce04683f28e131f0c3d946f98f861e52379c7c30ec91bbe3e1870e8dcf1f0c3c4466b8fa619aa372c7d30e9918b63dd862c8dc71f2c71146db8f961d0a36cc72d0e551b5e396871c8da71cb438446d18e5a1bca361c72d0d851b3e3c087708d9b1e043b346cb8f021d72360c7810ea51ad63c087408d5f1e0436046ad8f5a1e82352c7ad0f2d1a8e3d687508d431eb439f469f8f5a1e2a328c7df0ca11a763ef879a8d2f1f7c3c8468b8e461eaa33ec7230f3119e6391877e8a071df428146778efa1ea233ac77d0da110ae3d3842a8ce71e9c3bd46718f4e1b2a2eac7cd0ba919be3e6872e8c731f6c31c466d8fb218e2335c7d10c7119a63eb86388ccf1f5431c45d18f721742332c7b70ba1194e3da85d08ca31ebc2e845038f06140a215c7550855004e33e80128c9f19e4009462f8cee004a316c6730025175633780128b630a4c11c45ad80de4ea22d5c6330e211616049922e8163023c05845318bea14c2101c06f04050fde04a83f6841701bc105420780de081a102c06f0409082603782088473024c11c4233812608ca11ac093046908de04982368af318cc33545558c66199a2a3c6330cc91516319866888b717dc22d44af8c6a12ba258c635096112ce31a84b2895b18d4256412180da0482057c08f015d046e036811a8a5f17d429745378bea14da299c5f50a6514d62fa853488c317dc230445d8bee117222cc5f708b1117e2fb845e89af17cc31644b58be618ba24ec09123c105460488150829f02440a741558122055224bc63509690f1603883c4800f0f8c0034403800a4d421fec6110c550fee1c3920a87f3001468443f1800a340a1f3c0051a010f1e0028cfc86fb001467d437b800a33e21b6c00519dd0d1e0028cec8667001467542cf800a33a2158c00519cd0aae0028ce0851f001466e4247800a33620f7c00519c505e60028cf482ef001468341578e0a05163d686ee823b0c5413440b582f219240bb40ad84f203541a882aa80ff01c41e3407d8c920d8a027d15b059a4232003c00d0bd21774003929b07cd001e0068633009e0d14712804f000e00349c6807f03f5001e03e8713001a0a34319804f069a068c9c6863f0c7a18d40be80ad000e125c5084007801a18cc1a681a3000d02b600284d9023901fe025800d051a18cc1a680bf015a0d1203ec04f001a4e346e385830b8a07ba027c00d051a17a42ee8633009e0bdc0cf83491c4a02d4027807d001a4a2495d407d801a17742f4804f05ee067c97d807f0c7e18f4006817d016a0a3431985dd0bd2013c17b819f06924a2431a814500fa055c6cb407d8c7e18f40be863500fa055e24d8547102501f66e9807d1a49051600685dd0bd2013c17b819f25120a3406440bb8e461d2205ac04f03f501f60ae82b9258e1fca027c2cb001a0a34046863306be4f441a49337017e030c0d1804f00fa0034146863306be0d2406180b525760034146835f01760aea05ac2cb016a0034146863306be0d240d1800519d6136408e80050c6a2aa49958ce90422341a08ec00519ce1c4c31f863d0c6a05f466c815d142102d6027800d051a18cc1af83490346030c05f93d1266e023405a807da75a051495686cd0476006c03e800519c6339c26c8ce919b20374020815d019a027c0a38693017b1f2c35a40b5801a0a34319835f069202d415d80c3257602ee31f863b1bd209ba05ac005048d013e006828d0c660d7c1a481a327a2020c14f808d063a18d46a58d45282a35849898411057608ec0278d4d27c609f45ee8231198e1b9437383550f761df439386d70e8e1f4c0fe83f30f62180c1bd837d0ba1013e00693d1051a18cc1af8349034635149898d47053e0c7431f863d0c6a05140be8d0f02ba27144f38403080247f2006c00d009e04740fd40a9810e033c1228041013d013e006800502ae003400280b5009e02a49d7863f06ce003408e929b000a33bc6708ce706a24da40028ced19de18fc31a86330c764a640708cd904da49f411f937315ba0674573857f0b0a02ec68140b5823a33f2054c00d253617a42ee82fb0c7e013c1b382fe809f013c00680a9000a33d405a92f681530034027806f017a4ea409d80a9051e013c9d7800519fa091e67685c50b06))))) (q (q (q (ReplayFast.packedGroup 6 0x348e1fa84f3095d345e144823285470a8c3de4d07a3e2188a681c4fb0a4d34069b691de8ed71dac2504cf985fe12d2675c49b07dd338e02c810492d30a3415d496381260a4c064495d852e080a4a7c5a125552506285892f8c3217c248dc4170a7e0eea47ec19901c60482471c26125551ca691c872891830cbc8ef91e70cb5229e146834c910b1edc1b5481b89f2148a3d1c6970f091d3e265864a8cc3132c22c44078c26135a084c0e1029d040e084801902050eb63a783ad0cc21abc0438407103602240b78407103635344b1848901f2246a3a7cd010cda19866a384078cc2101c3d18ce2880f19842c884cd0e9e101c4a08089011a021c36086cf19ba246c6a1845911fa0e3c25d840a8cc313346a689630e9e101c4a085f30cc225a4044808d0c5624bc2ee86130842135432588a7094e491c460474f9a9a258c203894108e6122448d84b901ee34c223ac42d08b1101e23a84c90c6a101a23ac089011a021c0458647063222141898719028a1ab467c824d039a076c4a7853112ba13dc2c6445789123592203cd4d12c617cc32585910b42167c6718885129e1e943688cea875b0eb42038884875b238c22b83ad1a9a258c2f98d071ad1101e3a780ed08ea101c4a744759a9a258c31588e308ae0eb46a689630be617746bd44578996340c48d43ad875a1d3c07688e30c8e19246b385e108b224bc48d841d08ea115c6a48443110a33e46b74d079a9a258c2ee862a90ab1b9c3cf44579a0635344b185f308ae250431a8d491a2e192a22bc089011a348c66e44078b36021c04581db049a1bb491c82c6875b1d3c043808b11fa0eb422b8d07080e12ec2618941103618d46ba88851a761bac42a4d7b8b3e192a6bacd4d12c635ce2f98d71863235a62d0864a99d7021c0458cea880f0e3c043808d11fa341c20586a30cd10eb647e838f11c60234043891b097e101a1d1c3a3003a0eb269ec0571a370e041d24cfb8c56177c298474f91c635a448d8d031a9a258c2f98089011a346c66e89410c6a35243a7864b1a7a33ec68bc089010e1fa418c8d169a7b35a448d8d491a7935be365866c8e9f238c6b4891b011a3524043859111fa0e4c3a7840a9a4735344b18d23071e0e5c4a7859f1add348e25c8d230ed9340e25b8d03098a13343b688fd1282206c3ad8393083e03e42234d6f8a5e177c3154d698996116c2f08d679a9a18ac4b14d65898e10b422d4d638b2633ba6b0c7590f0e14842e784409a8719844b48089011a106c2168d4312813576216845e9ab70c941884d4d9a9a35663df87150fd135560e682c28b17165c3e7869d0b15354e19382d49a9b19844b485fb11c635343124d4f8cd21ab42c643838bd614c4297805d07060e926a6c47b125d352e34e86ea9a9312fc47e4d479036130c47e4d4581da35026a1c4a709aa24ba6a0c7e91a7f1c5c91c82c49a7b1f3c69dd3430fd134e623b92789a6b1abc3364d33871e1162698c089011a337420f876d0eb6110a697c5fb0c4934a628485070065349e21684ac9a4b0ad406446618cc2346e3b98ced8dae1fa6044808b062519860448661083625743f4894123da23f23f4cd1b0cc2340c3f48085086633b41fb84b099db17842a385bb0a8a066c06446619a36340c3f4808501120234676891b1a4a206c66e8941095e19840a58d1f0af1337625c8cdc8cc30c74692881b1a36340c3f480850112022c257814b1a3e151c2e9866106213496676891b011a021c26088e311fa0e4c203c4070e9f1d3c691c75b245224ba68fc5bb019133ce5c8835699db346c6768545063a340c27a8489125e258c68f8cf299db183c4b18617114e24bc681863319da206c6808d2311c61d3c23d87c123bd348e046808711fa130c2044ced8bee021c0458d1f1182192c2c8859f0b42338c4a78ced1109230618b8cf3063e230268fc7170f82478a330cd030c661c643568ce30e2a1c9c18e86611a3d338e2c88ce29a3f192c2e48317053e0d544604d1b8112023426884e7128224bc68cc421094d345e38d881b0d5e344e07c816e9a231b441264d0f88ee33a2684c6ad0cd1340e044808d096e13142658d029a0f16544ae4d039282337448d4d0192ba165447e4cfda6861af267dc88519f3167447e4855849a074c42a4cf5a6da1882679c08901160c42677c08d01163382676c7a50da233ae12681d510a933a69b6862499cf1f043124ce3811a022c2cf894f12ba338627d858c99bb107c2524cd985264bfa004c0670e724c2c94b9311001207e2663c01903c91e4e3c9854c97c3015c9434b9d80b207aa03bc21f06ea0f4c1dd807700f52e5e03284690e46484c08a4b8d82ca027a5c5c5f503d52db62668180969f2d3c75380cb1ef52d3e06880cd1c7d2d260cc80e3029d1276255849c95a7053c96280eb0959271602b92aa9377170c3254895a79622549054967833e046a4a5c66306911dee3bd846e927f133c32548cda56602d2465c6170a8d225616e82e710b30e2c1c485f0809f013c8cf482f870a0e923efc105099e05f23eec15704911f6e90682c68fb301b40cf80c88faf1c443eac02d01fd1f4e1b0864a8fa3014c95547cd803247fa3e5c5c70c951f0e27c85268f77014c94347b580aa1ed23dcc3190b4209ba3dbc28d034603223dac25d25551ece0d1826a8f630dbc1dc47af80ba0e923d6c6a30809) (q (ReplayFast.packedGroup 6 0x221c2df834d1126169c19791a6913722646f58dbf1136203c411822b01260444842489b913236fc44d81430122023c7b2809d0126240c47a822b0222415244dc8991bd636fc44d89130456025404889451266371426284b109662474268841b1ba9244e01380171226132c0808daa91370c744328deb1135244e06080bf01260c3438b875b22fe0d343078dfd096a24a424489131b27130407a8dd680fb37ac03e88991122209c484809d1b2608ac4b74d93811e024c7ce4925863a16ae30a85aa9163075429448a58b2a3742451c60f09ad227e30884d69137009c00b80ff1b0921fe1ba92c890cb03043fbc0290405092e432889910fe37ac3fb81430496219243fcdeb0fee009c00b88a51b8a13140808dfa80fb22646df8095012221fc6f5807d1b261fdc492889f0982226c45284c51bfa12c425988a31162134420d85e10bd617fc23b8ddb0f9e19ac36691e50f7e11ac32b8621075e14fc2d285571151226e44f84c11b26023c04881430c721b0c44d809d1ea205bc091816c924b371445281430497023c0488f731ec901f643f8deb00fa092c6f68dc511ee1e6e31c86d31c39092e6e288131132025404988031faa208a03ec87f113237ac03e8e17049636a43cd88ef898623ba3cdc22b0b2e35d43cd832f028624946fe89129b5308ac2cb808f004e005c04984c10f363e740b081012031368631c86d31ef5092e48e887f113237ac03e8e17012a023c04884c11206167404e8f651b4237f425889751b52092a70bc80b10063dd425f87cf0d3a208c1158d75063a0cbc4158dfd1026107c8fd91f509a216942bc407d913221fc6f58095012613147b1822b00fa204c7de880280fb08ac2cb84b71aea18e43cd831d0da201f470b4f63913237ac26289031b423d8a7eac22b1f7b0fac8c046658cca1b2c2204fb7897e33a27bdc1db05853dd62cb882284971344996407d80fa027414f824a9bdb16746f64f73813a226a6edc7c70cda477c6c9487f9b7e219443f8dda9ecf13146fe4f63812a023c015801701223d9486583ff074a431a43fc865113236fc6e2887f012237ac3f9814320ae044443d4ddb804e005c049809110ea041407b82c50dfe1c2c6ed887a9ebb03dc7144f399c4e21c2714c2c50da61f243124e278b2a222a47bc4c3097a23da6e0c08f002e024c01481eb04dd36166d58d8506163702712c08f012609b413385a31b49388e2918e1f8d3e1c126dcc315011e024c15c8db89c3b03cc1624e1b8cee4e0a70ccfe102ba3ce26e0c08f012237046c24e179006050c47b4e158e020b0a709c1d303b6214a701c4fb0a4537ee6d5822b1bf5226644c83049bfb025404884e7096137ee06080bf012a02444a284b109ce0d346d48d849b57024c6d58dfb02ba05847f24dfb9b56023c0498f3d02b63dca6fbc0c1017e0254319834d0019371e04780930122050c04e8dc71ec608f47b04da19b42208a6f6c5971205226644c8deb862e1f7a6f2c3eb0b0d378e1f5849e921f107c22148999b7e243c44c80f3002e47fc3fb87ed0912203c088924b0ffd2266013801701fe36fc049809111321fdc16286ff0e16376c4074dc5812a02442638dc49bc304446f148999132243c013801701fe115c6f04899921e009c00b80ff23fe36fc0478091106e378c16287070d661abc44c84bd08ae229244ccde5113204a42448e5c913304e403c88989bcb11cc0958d6502d6050c452490f9276243c3fb889f058a1c1c36584c11bae228a49dc0f301ee202a487c90f127613046efc4bf1005243e013801701fe36fc0498091058a1bfc385890f1bb718340888ddf05a924ee013801701fe0304014820323fe36fc049809112761fb416286ff0e0e1c2c3658ddb1bca3914088880e9bcb04a409a8ddf05aa17342214ddb9fc639247d982cd04263fac1af8fe69277009c00b80ff018200a41018dbf1276376a6f1cfb11e6605747d94de19b7e030401482031bb7024c04882c50dfe376c6ef8111059a24a40a18fcc9bbf3edc1858fb09bb71c2c9a1830f028624a46ecc60d24a924ee013801701fe03048ff8dbf017e025404884c5096212cc268841b09ce0d346ea893b058a0cbc3838fbd1caa1b2c09684429baf107423c84429bab1304306811108f203d4236923d0885374e11583eb230e421c16691489ba313ec11583eb0b19373e2218dcd858a3726369875e8fbf023c013801701221f7c05a4dc7811e024c0488f5d216a08fc85b4dc5885a12ca6e1c017005207926e0cdbd059a3ec482981651ea136fe05f8027024136f6047809121523f340b28f5e8f371e6c1894dbb971609ba6dcc5a104d936ce2cb822b062616246d8c6ad0e3136be334869f0a4136ae047809301223d8485581651f9d36a6456832f12e9369600b802903d5342668485889b43050c4a24d85811e02446c1cd831b0936663008d989b07360c7f581611ee9367e38a870c9b3b49043f14d859b0a42b26cdcd9705a9366616a86251b2f1a1c3e44d938b2e22b26c8c601058a36363a882d49b17180418f925e9b0f1c243f14d6f9ade11026c2cfd502ca3d9a6c1c15b02ba3d0a6c0c1611ef90a4614881c3040935f65478a7b072a29aa6bac59704561f3c9a1830c839307240e585f09acf4aac18c92869a9b103c1ba83bf27f20fca6a4c08d08221b8a6a3c05304a64aaa6a1c6030cb1) (ReplayFast.packedGroup 6 0xefc424807100de01ac7668ecb07963b52858c021002a03fa78cc48921613bde010801508a6133408043bf877e0f6477b8f18877f01c44248ef700da0efa97fc59f122542763e286269def0f4c1e6884900da427409490fc9093041c168806d004a005477b83a508aa21241e98fc702523fda424c06b004a00541d2845500da39147308469091224d42ba8848a5fb01b4035818b032a399297dc6d906a9472e11591da9def041c77b807100d601b41e4ce591f7e04a47f74107a39600940108015099a132c1d283c9020e4bea1e4c021002a041c038806b079239641eb903887930f441e48e56a5f701c40358e5d20820f3481d43d5879e0f5478952f99cba0f3c73051d187a60f4482751cb85a2472626884f4a38f472c8e383db2391472e1eb83d923a1428e1e683d307a2472a1bcc1b90e610b461bc82d121460f441e9806d22124bde09490a6a5eb008400a831901fd4b8e2cd81db0592440670f8528a1470de4168807100da428c850812922014a4613e9324a14b096c38850a385a20f6c78cc07100da441409490a490330a8c9c742d186f201b403582d11cde3bf40958e9e85a30b441bc8f1900e201b4035881921460f3c73a812b1d49428e40c806d00d639f40958eaca1373ba411f8876a0ab09149514ee59e460f2478d481980e201ac78f88191e2e0f2c796481980d64b8c2778cff1ad239040128015074e3cb497184ef25ea191c0358ea900de3b4467f80711e3e030c2a18ee5242a0c6482a8e9302ba20648c383fd0c320c02772c06b25c613bc97a86471d5233fc0628ee521460aec9484ee580de01ac76880711e3e0334043806d1cf2061c062802304ee085484d823f04663b9284dc06121364a8a97ac06b19fe01c478f864b1e5a4b741e58f169ad300546b38d6925554bce1a18f06a30308348c0529180e201ac94852e381864bea95fc63509d9428e038806b2146481c1b092919de63bbc1e78ef0a14701ac851836ca2074ce41624f2b804a00542fb85f507513c6603580711e423cac1e78f2e86f30b44038806b06f213c47908f2f07963bdc78c50fba57e0d1a851c06f00d600947068007800e0f1a84dc3b310ed243e25c890e86f30de41e6807100da13c4851812922050de61bc82d09def1154920437980420054948806d06f10efe971909686f313c484d812921f50dde78083cb1ded0b46168806b00e23964821904507b613c482042d185a20f4c1e8904f09e24142168c06b1cbe01ac0368e451c9204ac2788e5c801f1524142931126160efc007837906ee1aa416886210ca21ef2978c7050dc20882977c4fb0b26148a974c5050a6148be9178ed48d6b1ad43e350b1862e0c227bcc4f90a41157e38082c88ab7157c2ef855a9ed73dac85881611ef13dae0b2815b1ed54b8e09490f89af717d46bd52e180e201b483381251fdd4b7e2fd8656a5bb009400a859f074d469e30a91a6a5b74fe41f752d9864a49d296bc02507ed4b5606280c306b60d2a966c1d705854b2e9398626a58f3a047248e2b02ba391a740d2c71c62058474052c782ca056c71752c383b6166c29452c18e060b1295dc3b51e454abe2cf852e9163166c45852a7862a0ae41b5525580da01ac92a527f876a3be2422d27f10894a96087810d25914a862d1864aa53f03dc224505f80de01b4096813520bd41b6232906ca53b445410c914ea5331e0c1615295841a083c77852939c3e0b0a156d40505594a3e18e82faa51b41dc75f812921b14a26037806d00d64a2473481331f694a26037806b025a049c726527f923207d444e48a1925a22840fa8848a4f33bf40958e6ea4ab492c92a8e5300da01ac92fc1231cdd4956036924b00d63a7a925d24b025204bc7dd524b9fd2049483152418042005408250f3825243ca755c06d00d639ec75581231cbd48f636c87e6a45f0834779521d8e020b1290cc5431c99484e32584cf0749481610a8eb2a4033a6c10a8e9ca1bb085c10f90dca3ef132432551f580de01ac7fb8fe3042e3922812d0251ca2085c80451e18426083c89251a780e201bc2db855ea30f01c40378dbb8a0a1572321c6431b75460613b8730a293066408d50e989920602865c28503f1431e2678458a16b0074012802b0062477422e50ada1d2084c8714255838609542c250ab81b205840a350878c2e1552255c4ab23d5415e0e28202822b063406e81149c3702342c181b91c3607e482b86dc9c37386c842c2310dd2415e34585ae9c370a9c70d85aea0ab05cc0845053871a0fda80cc6690d5a161a7eac6ad0edd3ef634e86fe9f3b046c17d4f7581e603dc4fb480781e603dc403407580da01d27b9c06f040a00a40644f658f7e1e1c2904f638c1e18aa7a8c5b70c2a151a70bc5fd0c4125162cc89449bfb0e5c6ed84450b9e37ee2938de19c3e0b126edc75f1bab1b4c1634dd1872e373e27d85209b5317346e74d1b8c2e0ce42a24945872a15bc29049338bf6188248ec6470c8a05f43e8c7d102f5244e282852e9207159427c85990a421014360878c913714c4297805d1a35222e2ce809d081b19a4351840c835f00640d748878b360754152824e90f70c9c1ab487580ae02c225acec722ae0f348ac424b9b7201f644c8dbf049637ac03e889b10f621d425a8887111521d63f9808f004e005c0488489020221d407a8de0910f030405f86110c1e))) (q (ReplayFast.packedGroup 6 0x4bf697e87e2a68f11dc2408c16a673496c32c41518332038c0a85333a776189a998c7bf0c45352e2fd8d4b0f3d4cbe3df8626a65714143088556a6531bfc161532783ea0b5a992c55f0f7d4c8e26a91a2a61f10749875321803a07aa98dc5d30c9534e620e8d38a6330c4c0e382c285470a8c3125317876a152a2c7c4fd0b4e163a98ac4fd0c121942989c7090f3e1632987c0f91a714c261da90409a7317fc69c530799e6477a982c1e30a694bf63e0938ea5c319ac3df938ea5af1b5c18952d5864a4d128e3c66b0f7e24ca8a4c5fb23e5437691d82c8a1af003c3fe50ad9bb61122851c00f11a1400614a85c89f0f183c2a24f83a7461962713c5fb19d137769b686269ba317fc674488b8986222a460c607118101de207807680c3158c03046438c82190a6bfd0dd2159240e1ca8902972f06545cb45d580ce17526bcd0a3238d35de2c98dd08e5b0354396472b85021caa391c0690e45340e2c98d029adb038c8a44d6b864e498a698c4b91a6133be0448635011a35e49108d77011635b49d78d6b1bba35fc2f285dd25a924d631a8155005e4b146d6819b0019030e061806b00e20df431a8633126a13b41f840eb833a03aa47cc59d1c4d12760ce849c9063021c04588210fe233bc40a46f191f21bc4043808d0b42167c41881e71f0d20c62cf85a110613af699f83f7085a0e0422f46f18de223e4043808b0b42167c0f388311f051bc62d081c30de2400414a83f7070e3af2800c23300620fda75ec591011a022c2ad92d7075923e647c85a10b3e4aac0298055009620c40468ebd200204bc86b48f98b422226955801d07ed20c641881d703a62202378c8f90b220234043808b1112167c4a981db049a1bc43608408906321440ed8830a5af13f46a752d58a9215841d648898b42222294ec1db0499352e3e086229a23135c2ac8557052e0b7c9cb8533120306ec10148f98b3e240447c4cef99de076c68887a4920316842c88087011621bc0ed8901049a352c677527781ee375a92ac1d71061490624483fca30f17843155181885a1982865c339210d42ce2b381d50b36206a855c28b04113d96016801903d53cae0dd82069e331f1c70b49e78972279a70dd1b32376160c8c249e7898212fc4f34d819c3636048594ef78996116a755c6090bfe181466a4d718c3214142ab4d69980e03e44ec4cdf87320e5c53444ab99220e6463440eb81d612aa0fbc1b5050607da66dc4c5085a12ba5c6c19d021124b625e92768b0b143401941c38386161243bd29d042621da465c34911960d0a495c0e32561246648c81d303ae267a48cc97903b626223fac5a105751ad62668d70850b0a2c10240bd8b321482030c5fd09f23d9431140258a92432a007c06d001e009435a806107a20f4c853406180da01ac73c83cf1cf9003e01286b5001e01841e9806d025e41aa030c06d00d6009415586b519be018484d8ef71e3238b4036806b004a0aac66f86b500c2426c2788e7b25fa399400780c3004200fc0668e7d079639cc142823b06322e34403814f0d26112c73180bd1a4642ac3c5c49b1ced0a16035802500da01bc73486b50a8610543c58e67042206d485287311cda0a142e28e7e80c34b744954025801e0494012800f0d6a048c03044518972107c22040259ad2336c35a800f01da01bc0359181024a49040128e9b0a8613c449684691d55009696e81251232122422892551e56030c037806b004a008400a864b074e461c30a861925aa0c0c18b8e9b1d424a1c0a782cd1d021fd248cc025002a0ea448c91870c52122a92ac06b05612466037806b248224642a18e9a923303dc48c524180d63ab28c0c123001d42c632b91e70c4942960da9180a13713cc3254f6f83ca14d278cc089010e022c06280c300d600840118ef71c5e38dc1198319029d3bde00a8d669de71d642204e57886e17c26b4c00f024a35a270dc16502b63dba6b4c00f024e01ac00781231d51336e00780ed24a919d60fd864a83bf19d40ef484984b61e2a35ac00f0d6a212407692e091e30c9440c4877841e44a23c5c0150f15212635a812f001d175604581b90ba91ad60358071001e01b41dfce7502463a921bbc62b0bc2116a168c5eb08bd098e2e2855a820f188435a83de801f0efc424807100d6003c752806180d63a8c03583cb1d59003e1df884900e201ac00783771df1003e98283bf020e0b44038806b11e213cc0078e591e4601ac038837d0316018443b864a80c30314038806b00c2008c2e385a10b824b5c77782331e4a3c7413b8ee10832150470d400f820e21241df84f305a24c14038806f19b6003c495854308d224b42e0855a801f041c1df88f1109213cc16889351ad2098c0c5806d00d639f472180cd001d341613b8e5699b721241df810711e20b4449a82630c9524d626880c300da01ac01280210c6a0aac706927d08d2136449348f180d6008400a85f7020a336a007c087020e21241df82d108d223c420a930508e601ac0308d051cc205dc77b864b126a003c2e08f3091e301ac2448f1b121a0e4c4784e5784fa3b62495c06d00d639cc1e58e7c84c701b4035892b04c639f2495c06b0796395c43bd0b11e324902131c469018a01ac011887704c6398472190a525ea3bcc119909a84c70054011826303c921de234864700d63984760853725ea21dc0ed892aa60b) (q (ReplayFast.packedGroup 6 0x541c241847918311a0e3418af8996b30dc23d8cb4aa1b11fc2438aec9a6718046994b0b9616120423b8aec96172c2c23d8aeaa68f4d1c605847b18f12f0e5d1847b1785542e20d86aaaa13107c25c949eaa0f31ec23e8c0ca8a7440416152338c1a10841f584bb09aa48cca29849eaa0b2e940888b40aa072ff425d8c20aa034ff45ab494589f62512a7fc1db277944ee3018caea26b0fdc259511fa23e44ec2c19134a9fb13ec2c354fb87d63142919c4d5246553e625c84bf18b153de25d8ce8a9eb0c9c1aa5233884248caa75c39929d553ce17f84d6a7ff076c9ff54f18fc64d7a3c2c78508a1527ea4f87cea9df48f432c54eda9da12e425d8c44a9db321425f8c5aa9d70e5c5ff48b1872a15cc45854e99a3e151aa14c41f2851510e267845a9fab3f548f64d01a8863402a73c1db2875539691b836aa88711cca21845aa8e712eca3954e3a526148a2c2c50b0b0947ce27d859323e50a8e2fd82a2a13b42742914d3383b6166c94c841b03b6180416187050da61a7c3e485271a661892a70d2931a0547ce2b891f2a9bf0a5c2ad54dd8c0e1c22a6dc59b0b262ceaa6ccb1b165e343aa6bc563256a206a36dc5b71ea21edc2e446938db61a4a84ec69f213949be300926ea9ab166c2c98b129b933724223534ba93e1bfa3c2d34b1a051dc63b88784a8af0b14a2b846c8ed7181421084d50ed6196aa69c2bb0b91534617f88a2a813076ca04543f83ae50faa67c60d0e11533609d817aa4b7496c16154cb812e05f2a64c5a715c1531e27d8588a98b075c70154c38da21e3aa60d45f0d5552fe0ed8e03a526380aa5ec729058952ee7ea8586a973159440d54b787d61012009c679002552d691c82c32967074c53854b181ee495aa57c11116352cbe9f58b2ea95b2dcc0888c74a957216403f54a982f605f4a53c0530209529614c9056a94703dca0751e9a3d21892688c5051a21528607393ca8caf195c630549f8ed21282a4ec1d314fd526e02e9283a5060e92a4cc6031829525e0168031086d4fde07b93f6a92b0e4c914549383a64cca9f8c4d127e1524614c8202a91f1214a094d0f8bfe343aa46c59f25d1522e2688f50a9130e3ca43c59f0a6d5216a42859d0b2a2c4aa42cc430b2e2beaa41c01b00620e92a40cce90b9a35ba497c5f50a0a24baa34d4690b2a165c57f547fa8fe15a42b58a6a9e331b2c78c547f981215d45484b758c0217f45ba547d8c020b4aa3dc2a506a951e6905855a973717ec30085fd173551de08d82f082ff0244047817ea8eb18042ff8b42a8e71f3c3b491eca8e312ec680546fa8de16542cb8b08a8df2cf42ce8c6ea8db51b42ca8597160d51b659d859d18d951ae2398460a8d32c9c2ce8c58a8bf106ca2f54678b3e1e42a32c5e1089618aaa31c4d525bd195e2b4938f25c21ef48f2848f0cad5186905855ca8bf4d9c22f545d839a4ceaa2dc1d3058551662828532966b018459a54578e021d8aa2ac46b28a71bcc3b65325a64a189aa28c0f3270d513e70f881aa89b166c6d0544b942e166c4d053d581e606b49ea544985161722a23c6190a1a17c2a22c1db03ae28f2a21c0ed24ad51062b78a54a86f17eca1b543f83b628d2a1bc5ff19451b9e91c86e7058e50dc29351f1a3e21882a1ec4c7085a11646b283811a97016c1d34c618ad2352c6304f6f8b3e3dbaa1dcdd51a0550e62c98597133d50de1c780ed08bd388e71182c8a86b03548525433898e10b4a18c05d00b2117aa17cc810976310295bc5a718c24adc6a1542d990e12ec623526da4da188aa15c3270f4d341e2c98d071b9d50a62108c7aa84f1a7c85954258b3619aaa11c41d194150860ed81d71455507e25c84bf18a950769078dcea83719dc39c45158a2a47e2a0cc4b9097e3172a0bc5fd19d1195e2d386030cad505620f8d6ea4df1aac9374d61873235828f9c1d523e5504e07b93daa823074c547540f9b9a1122a06c91905854f369e6878ca813075c51f540588e63d8aa01c60b0ca14c5e27e85a7262d50060eb80791c954ffe0eb8a30a7f3186417b466da7f219b29fec1db27f74eec8ef53f98d9649da9fbcdcd24ed4fd63078546a033169480c53f38c16158c9b74f6f9ede0fda9f8c5470b4a161a9d4c5fd27514fbe02a80b0a7db19a43568c60a7d7164c9f54f6f806200747b74c6189fa169c2c34b2f965e166c2cc8b04965f2cbc2ce8c60a7d7165c2ca8b00a00308cc14490009edf0e341c08f6ea7d303e49ed53e793fa130c62253e59766130c4e053e38b4a4f7e14f85c89bab37543c74e178ac6385a9edcda91c514c9e99389c8a7b308341aa53d78bf617fc50553d5864e4b029e9c0f924ad4f462ca859318c54f363658448a78f17fc5eb53c3a4e218829a4d34907ed4efe1c083f6a763075c40d53a98ac6188a9d3c6170a894e961cc85991add4e8627d859320314e7e2ba8569155d4e6e0a189d8a70f4c9431253858c0a13543444ce78e2e17ec673537b862a1e42699c4731a654de618f930691cf003c47348b3801e22ca9bbc327260d491e9238312a6eb050c1895373805e36b29b8c0c727e14dae0cd8348a6d300bc00e8104a6cf03b4162536581ee0b12670c59319c1368e1848da2a6bf181c1938658a66313f42fe86ab26614d660e3830ca6a70c949c79351a48a0c329a5c6cb0f194d261c683810a5d072e0e581bd0a61) (ReplayFast.packedGroup 6 0x56a631387bf0e024ccc2ce8ddd097e516c54b55a7975e2fac2b68a64a9932ebc5f594c905861c1435091d917a9569616186ff23ca4d1432d813b2b47134466d55a1962a2c1c1c98af6ab3f04bc111559d95b2114456e4c6183a63182acdcbc9177e53242ce84bf0e814bde19292f70585566611e8354ab2f34bc3df87012b325546aa884bf2b2d566669787bf0e02471c2ce9597a8b6295a914cad915aa2b5c25f922915b52aee67485fd1576074c3a05333a6662a22acac39f085e117aac9c3252b230d54161958f847a0c32ac6c969001a192aa9ec59d0b2e2ef29ecc22506191be6a9e86f8947b0c9463046f995ca28f459b8b3b064a180c27e85a70cb21f843f187e70e021be436c82c327b21532ab1cabd064a35d2a64c1d314c951ee192947aa2f704ec07680b49f4f460c8c8823f1f4d448694086f69f4728fc2ba8af89f3f5324aaf95629f133e248bd8fa3048644b27c4cf89047a09147cf4f899f1208fc890558b864a0c3a1fcca6314c20fe452a46f786da003437b82ceab13030415d558787ee141c44d55858aea15a455d5583851208d2ac0c22b061955fe2cf92ff29364ba2abcc0c705754ab62cf8530905b02cc2cf85f5062e1334a8a817d030255e44169406816f4ab405b823f068d55e62fa83170c96179499b95790a6955ee0de8236aaf30c5c0be81812ae21c42abbc19b23d553ee1159318998f00b466353dd994253ec65953b980ba14ba99bc0c302fa0604048957101c220b402d800d070200ca834cdad0a0e0e0429a4ea98baa3fcc72e81291f8539e615c82708bab0fa473c812f20d10fa609181251d5107f618292a6816702cc18b92b30b3e17d42ea84cf0c96179431a81fd25d214d402b933f001a55e4167831706be0db437b826926c6480c1f441fd81661754abb957b256602cc2fa859f062e133c32582b127720d1c2f285dd0bce0d3c0ac835f25ce0db419989a5267a06e4abf817127820c1499b82cb066a4d8c0d886c926ba4f740fe557f8b3e117c1cf94612afb49642e4557b80aa55e695392aaaaef17d42cf8317099e192cabac6352ae74cfc00645d58b3e1754a43805721f70e9428385309a7b09a42d883668def4ab487d45d581660c5c959859f0bea015426695150dee07ec97f85d5060a338c01681e505720db41b39363066a16fa37bcd3d138917569dc8055062e0d3c2cf85f50c9618d41bd81fb068e0a3c023957303ca08ec15c933f06da00341e3827525ce0dc4199817b267a4ae415780d70baa1bdaab9c31702f655c6018802d25723836706800c92cf0bdc4b382f2aad7179c3255565965255746625545a556015429b55198bd612ca24cc7150d561264187513b9d5644eaa14c1d32a314bde1aa823d26a5484e14b8204816702cc909859f285201540f285090a5d47a688492f71e5943deaa28b3e9aa7181c6a94b9f863e2e7a785c32506ad3186ab2947a8e573c2c87b812921291b569a3859725c10fe62cb8c608167484c97f92b30b3e17d411d83192ad61334a8a85e50c6a14d46d6825904ba47a41e3800d068e0db41fc8345016609d403f858305960ccc1be81b90e561b54118556f87963c7aab6c309236d50a69099486829b132421a814d2269508ea14942319091d4616187511aa555ae2cf8507242614baab4c14b095d559e1928702aacb38543935563a99228b2ab0c56b0aea2eaaaafc56b15e5366e2fd8d9b1a5d484e02b808f0b3e17d490992e9099a271418c81e104ba099469e85c901860e7c2dc8033019203ec0a44d3d9a7a17d418c8265244a003495c94a8aabb08ac9ac555b8bc25182aacc6192a6e17c25a6c3251699013e5cf8cd718e233241f5804eaaaf311c2ca8c96a5170c949455555986615ac53c4a6794a60c7c53351e1865e0c945204eeb9dd63ad48f09110aaa710b4a90533383a64ccaaa8d45b14b1553e1928bc8aa9b0bdcaa5c0e70be1552654b84511559551e0e9822b157955161158cd6a99353242ba9544a427484c4e255458ad228e2a9ecaf729932cdc2b68a3ca16353248585537857a54f28f4d1e90c952cf658b8b3d083a2c82a64c8f129911a0e3418b3ea99353245714b3d967e2cf49988b389dd754dc7755213a77e484aa9ec2bf0065484e909825d0632167c2fa953caa874654787821322d155065508a6d0ad22a7241fc00f107d54fe14c8204aa7b54542e491e9a4f600328e1c5fb23d146368c691c306164342a9dc0c70b7d42c62fd90b0aa7354549d1c30903f52d361978b4ca427015c9094149829205ea188c3250cb64e8c18855378432083476352138632167c2fa85310bca141c90955359e02464c1099160a4d3108426a9268aa6743d47808129212554c626791dd006603ec22d5333a66631c2a97c5ef05e554b61928658aa570c941864eeba2964784775552985820e12a93c05b020954962668790aa470afc1795517aa2e452c10b8eeaaa431324256535985860c949ac525ba4b64d7a381c7030585186e30d85f0a70b12ec9c2551f8bfe314aa8ec5ff154551de1849476aa3717f4658551994ae29647db8a5aaa2f085410f8ec69f6f11dc7db5515899a192a97ed2fd25bd544e651847d18492c6658c847d15dd50b6a1684832a2550b663e847d181d5066a0c942c978712145e1551388f2306aa88c43307ed543e5d8847b17ad388e0ed8e22aa0f)))) (q (q (ReplayFast.packedGroup 6 0x15cc581957f160156ae244862b0c222c0c517856d15d156a6282948d25fe4a14ad3c05d28c207fc0f24d879b0e196aab7c6352add1dde26f814725a61ddaad2c33706d107660ec82c2ab43130c9705407862a501aacec4c31bb953f623b94fd1a5d1d463038750ab3715242a091ae9b3b181c6ce9262ab2733342cc8c6c814b0dd42078069011a063435393b501761a541f7814301495636049808f04ce20ca06cc0d9030a051aabdc12f02523ee29bfd37f0e4d55be2648790aacb04a483b55638b42485aab0c5ff1c51554e09d830ea1e70c7c1875091a12243cc77f5551801e2352aa3c4cf246155062608448aa7b048c1ab5539824a048c756552d8e02194433584b728bd546e7da806d00d63f1c10b8e44aa270c7c169550f8b420ae42e454fd8f7e1d6491342d185a214d2a64c1c90471531e2c994fca97b164ca63549d8c6635ea6e7c5931b9d07862d181e0a443488400652a580ca4a9239fc2870e7d34463088d10a93712ec333549580b6489408054298c1e151c14d8f86a82b4894a9353b789ea132c2668102a7470c64a8a45bd8c2a16f42aa533982861282999c22504cd49d62cf925f8db616aa925c0f9058948ee25f9494a347016c1d2517f925a45ee91d82c499e733cc311513b81e638a2890c33d0676032287dd4bd1e1543968168efd024a423a858c27104de0acc11c4fa780ae016c05a4fa39af23c5cab78f2c9f3f141c1cf852e9d5743ec29b4cb589725052635cbab0b4e2eb25f8c12f024639b25cfc5ed0bbe0bd259ec47f090e235a2a9c5530be12c8618b8b6c91e3068c1a4482d8c3215723eec42d086247aa33acdad0019078628481e10a61123e9d780b30ab1072e0e58238816716e411c404f905a0c2402783190166167c2fa84cd091e078c8ff86748df306040be80e119c50afe15f91ea8d072e7c5f8448f8b3e091c1fcc50925590c46755951a848f09bc13882b50471013e1fc92ff0df20e7c2cf92e900ba0734282824708e6133441685f5198e07949db81bb277e0c44a3085e10c323bdc180834501da05cc9a793cb096613d426884ed28f255e42d295332a2e1a0c027848f14c91a0e1a2855f0fc24b7c3418cb51512544c6e98a528df355fc1fc4657864a4ce416143f98bea167c41684cd048e11cc32b831107f251b47b787dd0df223c48bd465787f2541c12343f9905a091c23984cd0b3e17d432b83111ede0fe4478c42d1aca05cc25943f9905a091c1fc950f099a11cc65a868309ea0c2411584ed018e55e40d1823522e645fc1a890e48caf0fe4a16824688eb10042c643f9848e11cc266882d0b3e17d4478831107f210b46b2847502e60e7c89a43f98b3e20b4266824708e60fe427a832509a249d43f386d906aa0a7c040c5c9010216fa124c22b04910c46a8a83110bce19821fcc65707f2074cab093bc95bb15ac5d548f1848e11cc266882d17862b748e488f095bb51fc23b84812a822aee2b58c14891f0d141928ef5026a43aa188d2812745091e2cf824725d24bfc02e85050bea133441680b31ede526c0f2839f03760c44a3085e10c320c0424784b302e623f48ff858ba4963a7c92f8e52891f20b4123850525fe167c974949b073e01740f281bb0166518430c85f91ede55ec0e694790b4a1714247946f15761f72247c301068a2b64a368add0b163e9cab2952d064a13c43f0919f2346123c335458b97da2efc5ef822b0b152b76583874316512b662fd8abba7761892188d3372a29091e123946f099a20b47b791210fba0c4456c8add167a2c8425f8aba967b20b4123946f0fba0c447b79121099a3e7a590d47f2b512b667d18b39147e2be45908627167a0ed43e290b10d420e3c1efc07907bd1f765f88b3f158243dc15281d30fba516a188c31115ba2aec25d8ad895bb31ac600856926652b666618c25155a15a4a49431196122ce459585fd29ed091e123859f099a20b40598f6f22420c441c790b115b251b48bd86f895b32b7456c50b1885a12cc0b9845e862320b47b78247099a42c4a3686f922f610b4aa984b309a244ec09d942922f60c94ad29547062150a6ad394c8a5ef08aca2d92299f7a16228bdd17b064a31845438ab9157a2aac1f592b6a2f72fb45f58bbf17be08ac2d3858b87d612ec2c550b1905a3dbc89082470b3e13340598ad915ba3e7e2169553096605cc2788d6495bb34bc3e486d925ee34bc3df870128b60fe61fc8a5714ba0fac5314ad99a5e1efc38a8f9f21621344aa9917b0caf2b545708add15c62b5c2ca8656848f20b4059922915b2091cad04ad99a5e1efc38a8ad9285251a669787c90db21efc38a87012b2550a669787bf0e0254f4aa88e2695b33e7c8bd8ad8a45320b491486f9048f566c1928c61152a2a1c25f9562816f0db405b8246a5ef0c948e193e306a92b6656c8ad507262b5a890c5f50b3e133441691211bd254e2914c5fb0c4a1ef48f287bf0e02167c266882d01663dbc9148f9f07064bdca9084d10cb60c94a9e942905854bde2fd86250f7e1d64a3f84510e0251a471384bf293a0b0a914cf6f2b1a17ec31287c90db21efc38092f70bf618943df87590e2a42c491484d10962565e09d958aa243167c2fa95150bca448429a558d8bf618943e486d90f7e1c04ac692f7a5ee565aac6c5fb0c4a1efc3ac87152b3a45ee455917b2b154486ac691212a29) (q (ReplayFast.packedGroup 6 0xc22a93cf09e900fe18b817c80074a042658003026200fc35484f4807f13c42258003019a4a040b3809716420d3c09180d7010e132c2fb9397007e39ec1558e750b16062c034841503621b1c36292d30dc6036473193bf036639c413c95bf17e106ce0cd8ad281b339ec09d80d91a461e2a01fd3970896000c066928102ce00fc1a780d7010e17dc6b68d23036606140d886c70d8a4b4c34a80d90142027c114825500d21b8c1138efb09363bfa12acf2109363c72114c3e51e4e105478e422784761c3c1398229044e3b9c24d8ee2844f08cc01681c905ce4f2a0d9c0cd250235b400180d7007e059c043834f1d2a3a3c748818b00d20dd40d886c90d8e1b1434a8d49013e09cc11d80ef0c5a06cc11382331d0d035e0978003a502025c59081670006035c12a8331030a062c82c8d6d1fb90cc6066928102ce025c590800301ae132c01b825509ea27549cb844b069e04a4031828f010e17dc0d886c90d8e1b14347869500f6028404f83311ada336c69189d7079e40bc82495bf07ca408c15086e2879f08ec3ff87fd09a6135437189e104e6346c89089a9046a08a4196901a86630a3c7e28fbf0b161054adf86e305423ee212ac12909e210c409a8fc281af0f4426584f51cbe112c9cb89d51cb211a47228d6d1c8e336c6918fd113ad000e0669281012e2c840b3834f071e000c6b6849d08e6122427880d720b206c412a86c90d8a391472f930b0eea105423484e31412137c2fd848d0c4a0fd43e28e5b0d421c8c2b483e084ab035c1e98d6d1f9d035e6b693970e8d000e9cb80cd2502025c5908167069e132c12a818503621b1c36286950eea000c72c80370142027c2ce80d709ea336c821847309120fd481f8411079d035e27881352081000e1a780cd02ce4a0412a818503621b1c34a93e125a60cc418e80d700060f4627884311fa5000e66d8e5f07ea105472d837509360fcc0a383ef000610046ba809e81af0cc41a780cd02ce132c9408255030a06c436287750d8e1a549698097164200dc1e880a1013e412c27a8cdb09120fd40948fc1033e3a2c08d80d7028d3f062ce81851f8a3f0420a83cea0970f4494084f10d5310c47544331869e03340b3928104aa06140d886c725a60cc43544fd39cba360e0958e448d531aa406e8147091a0fd474584f123a24be2354c6a91c890cc6034834f019a059c9408255030a06c436392d30d8a4e5c04b8b21010e10c466d83f51b063a2c50081470766035c37193cb0662346c50a4e8b9d160f4c72f8fd18936396a745d0510936412a218c4cb09e2068422d843102350f3e24d84011426389c2704255a72e3f4a0b3c25502ce0f3c9cb815d02ca3a2c7e850598316061c7e24e8b82ca35b49cb81291f7e1aa61e98fc684ab0f3c940825502b205740b284cb1c8e1274278815903364efc569449d899612721e7c4cb02ce4a040ac815d04aa115427a8b8d079e0d6c9cb8e8b02ba56ac1e890c8879f132c22a84f502b22e342fb928102ba24d412a83cf06d64f047d843cf86ba1f2a12ac1672502132c12a86a908aa13d40ac8b8d08aa05749cb83cf21913f4e7238fd19fb20f4c7ef449d89ea127422d46a984aa4a040ae81651fa50956940815902ba24d426585f72b7e132c82c84f50bee4a040b38455272e09546b6815902ca0d3c1b383151b061aa43a3d5c11cb11aa60c480cd010e01a47e88e451cbe394420a82790dc61aa437a81c30e8e393a7e8c3d31f9f04a47e34d839caa40cc1e990368d5301a40c481a50ce604a472f8e4d08d20b3426f86a9091a4eca12ac15902ba24d40b280cd012e021c7ee8e471b063f640c5841500c601e412a86e30dea56fc3968fd084ab09e4141827f1fa23f347e782550fa541660b3816502ba056494084cb09e2416422d9397093a3f6472383d11fb541660ac8b8d02b217dc26581672502057449a95bf06ce016c18a864709e2416c07f8cc70a6241642829202a0b3037c82c505b80b63a4e1d3802f01fd0f3e74983d1079e3a5a749ce9307a6434282cd059025204ac74950599cc6416c1e89058ab7f0d843e54935926a07baa1ed43d0965059e265816708aa13d402d815925022e340ae815901fe037c7d8d5bf1f6156ae0ac95aaab7f04d40958e629f633a4c094905a82cf059494084cb0bee0a3cae28ef708e612240b3921502ca5724ab095c282cf571477b84f108e63ec42c881670b42389cadf8d1b2b97571c67455c997ea027457655c78c0217fc5aa55c5a50205940ae81590996112c27a849d1c8e04d47ed4fb182ca05740ac928109965714244926709ea116cadd849d1f6157162d095c395ee02745ff55c182523efaadfcaf9013a3002adec0192b6d3f4e2c58d6d1fa556ee0d0811e97e355ec5f88e50ab732a0c04e8a389f633ec40948e469ec3022c0448f60ab6f00bc1d35529806200bca9455b5a19601f2398c5a30a5d0e1e10480c7023d0046026810480170e1c03f400980120eec00580110e6156ce10e8e4cab63019403382d6823b168408e55af898a139c25755ad8532082290ec0f7243956ae0b2815d205a2e348665339897a4ce2a71d33b0b96538a9edc0f909824f6a156c0d3055a01ea438c5b70aad21b6ad695ab160e21b44388a2f0ad615c45818b010b3e523492f81cd15b22c22ad6cafd2b562c1c23d8ae8ab5728bcad58ae90ada) (ReplayFast.packedGroup 6 0x21842b988ea817714e41d58095011e00ac00b80bb032238b473b8193091a371413183a91ce5098e1ba840f07960ffc96d83ba832722648214191822a226405f8095004e024409084ed05de1314a8c882c8177045404a8093012202ec7438ee31cd63b9c24d81928177064405d4193817e009c09080950122186417082ef105a17ac24b84d71291064605f8027023502ee1d58e7b01760a0413a8e7f02c7171473640bb812a39dc1ba80911cc6105424d808f1c5a021405d816307dd02ee0c8841500d202ec35380cd1cc9058e04a8e77011e38b4015801707fe0e9c739411591320eac04980911db6058c6df8d4d172e0454731830b1cd504560b18dbf1a9a024c04881151d2a0c2c7734115812a024c04881151d220c2c77141158a72023c048811504c60c2c71741158e461cdc339921108d210540c9809301223a1c24d8115065e1392131c5390e464c2c20a819300d20214048827f10a64c440678e8910ca098a6a6c539012a023c0428093012238ec7848e8d1dba2e5c73888531e192e5e30884f10c55214e0c680dd06ea103c234849b172e1c8c6a6873325a64f840a383ef045a08bc04c809b2549058e30884d724d6058c429851d802e00a40f5809301220c9445f851d1079214e00b802903d6024c048895b10c614760eb8ed882c7005c01481eb0122024c0478e3b1d1a3b7475b824302c6024c0478eb70182009c00b821104363b2477682e305761fd4738826f1d42048c18c80ff1ca9058e060808f0126214c41e88332b1a147414f87f523fa09bc0b183190fd93b6e4ac8017012600a4048886103d6075c75b8ed99d060c2c75848998b562264451896f012a024c76d8efb0b6e160c7814e3790ba08acac648998b6e030401492e50ab5210671b8eb1048a3b621d5c84111320eac4b75043817e13b2817c30b1e0d3c4e06080bf25790eae04a8f1d12b224241d588eb072a3c4a44cc61109ae0244747808f1c7a030400b80930052226493581eb1d7640bc13387f504de3a9418c815d102e075c3f6502f811e38f40498ee104865624419821b1ddd226644c80931dc2024474780c1017e0c2c9794841a08640bc2b38565108140be0608017005240bc429505192b2159c43043ab8056005c48483ab07d637144a4504b9e4a1504766504390ae030400b8029205f0814766821103d63aea811c0931dc2025478e8f250b0625bc995895ea0374bc41634fdd8b421e427edc4cf1fa70c5ca4e4fd18b2a130c3354fc58b2653126f0cde11b9d3f068f88dce9f7f18dc3c5c5710f153ee6319864a9f63168c1d093049eef0c94a778f0a9ed30e646e74f498b32538a6a4c59918753396300933a98f73524099813101da31ec2f98ce5061237ba672cb212566339277fd36d27511fbe2cd87ee8a434ad42904c7b8bee31ec24280f313e53bc627c8dae9d17303407c89de9ceb164ca0e4c7b8be617dc63d80f9141133ce3008cf28ebb17d42fb875c9bc703dc4fe4d4981ee17cc2fb8d4918f5365e2dc85c89a9317d42fb8c750ae22a2a691c22b0625345e0eb93bc9a23167c35485c88d2f56b485585c88a9b182c0fa945b0a9a1a5c37f493f8982495a43dc5f7063224fa3fbc34102351fce17982f7033e553408d47ef83b6538a296c3af0a591e5600d87948f2f014c01980fb01611e2e0eb94e28eeb168c29847719a22493a3a3c32f0c0215ac9298d97271d1cd639a922f1d811cd639a8213041e44ba39ad11b0432454a032c06300c91c3e31f863b04d21bda032c06500d239d237dc21b041a3b52364c6450c8e05f2363d0db20f204a476046c58bee18d4263864a8d534fd43db924e8d371914324826c8d33012c955468f80aa4aaa338c4b9083e13ec1cc80bd07d61dc2316c05b08b114b6913841d247d138e197830c89a710846f1449d848a033c90d4431899e117a0b2c16502b63d7a200d19d0a8645521f9c5e12a5d0f86065807a87a30a5411c43cf8c1607d4a894331a2421512173c39501790b9691e887a855f12243154255845245bc8e6854923ad08a6114916b0a7e45c2114c5430a82473a0d9c1b302c2056c7bb41b39ed20594857416782ce3d1206bc0d71e7506c67a48fdb02ba3fca0b3cfef02ba3f6206bcfcd02ba3f8a05cc1d703a62b32054c7f7019101061098f9880070d3c26585f7019a4a040b3800308aa035c4b8822700820c5c32581b304520b941af82550152091434c869b0ce219ec0d880b9055d0b96940800308aa035c265804112e217dc18b82272b7e0d9a0d9c05b0b4214b43cb4041a502000c22a80d712e2132c0b3834f0bee06cc11d92150b46010438f8228821306c433886fa80830334020809f0d3219c40d88183030a04247d841b3a502000c22a80d705ca06cc1144227844e49e2172c2e501ae132c001845509ea059c94085f7069e0104173824312e2016cadf80ff005a345c1138eda85cf03343f787f3013e1edc34c8671036206240c38e71026a4252172c0d7000611540b39281069e095417381b304520b9410c821b1cf906ce0d9800285cf0334940800308aa035c02d8167069e061c0d886c70d2a02a43eb822884ab095409a81292111095612a8e6c845308a409a956485cb033405487350d3202e433881b084ab04ac77842299d7e04ac7334227826a04a484741b380b61f5a06cc209040a0b940e240d78996))) (q (ReplayFast.packedGroup 6 0x8b40658037031a0374207887e822b232405d886112de029410f821700c6030404a808f010a024c014811502c60aec448822b228645e48bb8f9b22ea08141e9840f06ea032c19183210a724c320b1c0050182023c00b80930052190c0b187f52745058e18c8e24822b02ec430896f014a087c10b8005011e024c01481150632058c34d826704da05fc2d18b9c82c70c640478017012600a432180c10fea545208ac0c101260aec448822b22860b7c8b940bb904e21844b780a5043a087c10b80c1005202ec10282030c3204546dc8891027f165c12482f90dd9045646482c30dfe1c043b493430e4e045409f830f25aa0c744bb8f670a8a24e44a484d1097a1084250413f86160d5208ad359263225dc0a18f67129102ee4138115027e02ec04780270126024485c8f8d221a0584a059006827f025404780270122445c7cb90c302c2502c8084115811e009c0488f95218244540b0940b201d02ee2bf80a50176023c04881151f1e3d7c18581431f2625241af8dc51192248426091fc822b0dd42078583045e08b403180850122032c01b8115218a171485d4115827a04fc96440bb80c602540478085012602448ad8f91217a45648a280cb006e04f409f840f06ea08b411792c8814b030401480bb014a0454102816312ca20ac05d80a5022a1c8c0b1896510c2167c4b78029018208142fa8095011e024c04884970cbe08ac10a86fb121222441998ecf04520fac34d8db903263b249d189490a3a198c25841638b3e009c00b926b0c26058c31581a5011e009c00b8029012202d439b8711020a115429b47a78a863c92391c115014a030401380170e4649ac0b182bb0e6e069607f87a7103a230c07981a48f4f005c01380ff00520304102882d0ce51cde18c87de8e471c8c1848861053e045439188c901821cdc4b28029040a024442091592192084418587a6908314fc2a185c522c520b604780911d0248640b3482b811e02449a780b5104e059c2a18dbd01ae056c3f5c1611ee11cde08a896500520304102808f0126024424b934f1b5602d44134723822a25944b780290182081400b80931b72224411591ff092d045605d80a51ae2141441681150d7317146b8411582c6186406080bf011e009c04980910b3e4bfca4685b7039a370c6dc826d069218fc18c851d09ae502c16d892f28ca045228ec0c1017e0d2404789771192209c19292d51c760574381411592763954727830b1c8d029605d80a5022a37dc2fa80c1017e007c0548dbb0c2218544b789090a3a167c125948d0b2a03b415d825b0c9612dc92b44979dc2150c76141a5835a392208ac24b0176058c06081a529e6183c08a85bf092e408a0d2c301018202fc1a18029041622bc4648965063e10020b3cf6b02cd02960d280a48cbf3bbc2a18ec4834b030405f824b0685051e42081471c6608f471c4147847e090c75940a58176025404780850126024432f81630e461fac457896f119236fc39b831f1d1a3b7471d8f091dda39c4116822b045e033c2078375031a037405281a525920fac35c809b028d1c8e3918f870f4313c47b147238176030439185bf0e73167c2e44497818216fc014820b092e412a391c0c10b3e1c8a39bc09301223b848178e8e892f150c24b47238a0a18442ae890125d119ce3f6881d0ada1ffa32fc08f012601f42d1831504d916d606080bf00fa0d0a28ec8af018202fc0478091069a36fc05a8d85104d139604a80910bc20eae26284b28323253448588931b8e20aa05dc0bb02c7005c8ff40bb89ca058c05d83ab0a3a0644828422981260244761830b1d09064629f85430182024c0148091114608147618e851dae08a432682e10cc639a40c88ed28a3b030400b8093005202444a8896524d6230c102885703d6075c1618e831d623abc380830b042a1e82272c1630176030405f84e512ca25ac935834911860c9406080170052081442b81eb1d92084475b44e582c602ec1d5854309ca159c43080c1017e00a49358349040a218c28e8ec889cb030405f802912b2256c9358349117e0c941028ec887734814757416381760eac05f8027002e00a40b184970a8622a4090885703d60ee408882111ccd125e06085bf018200a410580951d9e024c2724163818200a410580950126058c24b8ecf09cb064c76b853f12bd125e32680bf012a009c049854312a222a41dc8121092e04447358e771cfe09f420783750b0616d4a0d891a8773150c49841638772150c4a889310a8622a405f8095004e024c0908497022239ac73b840f06ea0eec39c9297252208540b144978ae6215a1dcc027017e0304014820b0772048473443b9818200a410580911d0a024c761864d03223b4c331822986163b220c8c0911d0a063404a8ecf06ea103c015801708d2126c272877926160ee41e583a71d9504560608029041602fc01381150c1e259409089390a8614fc7348ed708d2197c7694115818200a410580bf069a0454456895f12ea150c1978ec8822b36fc06080290416024c2df81150322064c2a188a9065e25aa0c9cec30b063b5a0c8cedd0b063c4208ac0c10052082c04a8f091cee3b3c11482cd115102ee0c881930176045444c83ab018202fc1a6849724d60d2224bc095129225bc49c84691e4e0bbe1f589088323045444c80950122131425985e10bd6157478984d712b2) (q (ReplayFast.packedGroup 6 0x205e2cd85991611204e1928a968ebb0c945f2474d972a0c7c5f3473f864a0cbc5a34735a1e23a7c09690628d072d34341471d825a04cc09a8fb28d4f1a9c121823d1eb11a9e7aa823f20e11a565e480f91399190e07980f713310976264956884a310840d240cb81aa1d3201dc82d0be60ae4184803b04ba17dc15c94a70e3a362201dc2510e6a00ec2f985f7057208ec184873f019637bc10e83e10d1a1a5404f815902061a9c321473f8be60c2468e473585721cd412e82b90be6368c2fb812f19c6190a39ac5f310391c76097864284bb17cc15c830904ba1c7406f8d510252362238ec25d057217cc40946a7857217cc184812f1b11190e2f983091a6d097600c82b904b90ad623b8c1284bb47fc41542519066094440b8e0f1c0a0f4c9a68cf684a320dc9a688330bea17cc2e2825104a609743ae8dcb1b4e33dc70883fb043a381c2c18ab10ade2af2128d34d106609449cb8cf684a320cc9cb83fb2416348470382b504a2190a15ac837056a007c15c87d910450946128883707b60ad42e288330d4e4e5c70846a78ba61554065808700c6007c38e81830bea17dc209883d0d4e1a2c1d18e091b4e37d4278821d1c161cfc32a8734907b0a1c9cb8df4906f20cc2fa85f70746383a419c5f305720c2441683d91bdd20b615c934d105717cc1848cf08c8700c400e8642904717cc41183091aa1208e2f98129103b0c246c4475d80ae1d7240bc5f50bee0e8a409c3091b1204bc69b480f901e44e48b0820f1e01203e407821704223ad2407d111043a3b1a405c0f713f10106020880b1c72085471a480b842e087c7c740419f4a01047214803aa2e54d2254c19d09524b123fdcd7f24023ab23dcd34d01b91cd655a856514f10ee61dc90d3042e3a621dcc21d04223a6a090d02502423984109901481d303a40a741218242085472640dd8e6a1ee406e83b88feb2e1418f8bd68fdb0bfc31847b98e6a086c10e82111d891cde2cc8bf48e471814a4c47118b322ba237dc5990cd519fe18b81028753006c01883a88cfb13042618c408ce71654a39465f8a0a16dc30a817f82fe155a2bfc4fb0c024a6228ec5ff1f6d13962f585e110e1125e20e847708850d4e07c893e8697477c92291da836336040d842e591ee204c25d8802845308a426088ee8453377c405401f85ca007c047809106a60dd446c8229016a0d2c3ff43758976233a1a9c2e5003e15d41a980ed04522cf41ba84bb2ac224a21bad56111e90d4e0478091016a1fb41a5c08f012202d430e88f71b8a24ec59e848b03610b9600b80270696056407f80f323fe02fc08d858b24ae007c30e82e51b720c221a5c01f06960d4c047809106e90d4e23f880e8697007c047809106960d4c05a8823100616543a09417039a523440e4353804e005c07680ff0e6e0d4a1a5c08f01220d2c1bac0b50e6e03b41a9c2e524ad0d2e00f88170ae21fb21a1c59524ad0c8e2668fb88643023c04987b885cb37b447c886c84df0b946b542299b8a009c00b8104834b0fac2ca94bb093d05fe9cb92fe82c700ac01384368243085c10f9008803f007c015920a822b178c2f68556817700dc2bb83e1015319f434840a5a1d604a484540858c1a04446c6401f814a03040478027002e024c01480bb022a007c3098121042e058c0428e250fea09bc26b81eb0fbe03fc054817f034a24ec8038fe30616403409482e11f6906960908217003e184c08a80c102c6021471287df002e009c07f87f50052024c047826f03d602a40bf8dbb01223714339816702860f4c46c417f812242a40978fcc8153030401486b904090216090801f022a030415d821d043e018c04a808f010a005c0498029012207940549125225642dc8948f85223a081417182df081e0dd41e980cb0a7241c489383bb031a09fc33f41638242087410f801f0c2604540608017012600a404884d702c60aec0f280a9216e447416f830b224d058e30984d7043e085c18c816304b6069410f817f002e009c07f81ad01e63f9a0d2c017004e03fc04780910ff603cc06b8fe705c655ea0b1c017004e03fc10e808f0122058c3fd819381e638647e54163843a058c0bfc0790ffd058e00b802701fe06b40798fe0824300142f98115003e184c090840705be058c18e883d059602540478085004e005c048817f06321fb407f81ad01e6059c6d58fc91e6e3fc47f1840f027a032c2a1827d0d6d05fe32380c1002e00a415d883303ca064c1578eaa82c70c7406080bf002e00a41a481630c8a1fd40bf883303ca52740c9ce1305861bfc9a18e37061905fe0478017012600a42d181eb04cd058e41e808f0126192c0b1826f0d36073414f82c30fbe1c043f68727035a0d4a0b1c64b096e20cc6ba885c8243045400f8613004e005c09082af0209048641e808f0122048405a87ec8243024c04881ad01e63f247f2830b1fd5007e00f811505fd02a6060801700520aec0f280dc803f007c05f80c10152045404a808f010a009c04980911146227c26b84e5024213b42df8163042e45148af907d22b63e4485e915922c614fc4294163817e13b4060834b107a20dc431884d10960c7c9914115a4d6092a06ec217043e087488740bb817637ac430896f014a085c03180c1017e007c04a808f010a024c04888c9022a02a44578dbf06860c7c8a390bf1f26459c83f9165045e) (ReplayFast.packedGroup 6 0x39c61928b909cd727ec2ca89e28d4f03543534e6393b615ac4bf4e41a6fe0d5a4a6cbe1129938ee047826697230d5c5c8938e9c730814148828b04cd38de07b80f313fd38be71785710aea2ea2717d44114bd256e0a180f912b50a76795829c9c5b050c9a582c49c57050c9c04e25897a050c079816ba2f605aa70cc0f70199243e16287070d6604e403c8aaa819b373448740a3819a028a6f1c0f31bc5384e8f28d429c233fdc724821f1fcd382e7fb8e07aa7241aa702c5ed00e1380e0749235029d37e60d690fa97672ecc9ed89be99cf339cac5496b92d634ba4add17b12b537de82984ac8e9b056c785473f8e7e1d326efc5e30bb617a42f794c8891f17b42f185e90bde072424748af915e12ca235c42109aa11aa5c2c6010bf62e126e5c42109aa51542694bc98b322f22124c5970491134e25d84d29a2f15c468b44338bd610ca36dc6db0b55344e2608d1299bf132c66f4d618bae358205bd2d1016d047615c811c87c300dc1f043118c3a0c426c4c5a11b11349e2638d269b8f021c7b04dc383324aa26dfcdf91b7b18d49104db9862a42c26d8c5931c0510ce219955a9b5718fc99b4da78b2e52fa6d1c59b25391b6e8d386da80ef034c03b43e9824e0fa2188c5fb0621362618a8e789b0b24fca834d81857a511a6bfc56f273d0e261bf838908bd070602c81c09afb03fc081805b2301195606790548b67065c32a85b29ac3177c2f685e52955354607e80fb0b09082614b82089a9b158c617487b8b4221ea69fc31f1bb134de18e8dd89a6b182c9294d218b924d5468ed3970ab534362db90ca9a17168415c88ed1cf133c6308932b1b764ba414c890099d718141928721247a196a66fc48908b5221618b88850e69327e25e8143293d2f5e07694cc979312fc6b04b9d899a13d25a6c5f525412d0e9ca85789383168490a49778aca13e42cc920f05cd25d6260930e8e9f17dc3a7496b97223c2a4b1c4f90aca152a4afc0f92a81256e07c84c102d50186030838f27521efca9687bc814b029477a449d841a12724a8c5930b362b8a127c09d098647bc12747f78c2e0bcc3fb82f68a1b143411c42c181ca0b024a6c3d104cd252e2428c7c927f121c23f848518051a9e0459360848b09143538f56927707d408882d69263016c22a92250209206e6ea881a925b184c157407185ea0bdc14b80709253437c83e81291d8d249e244863092430fac7ea8586923b497416942218dbe088248dc1d70e81242e0ed8e1491f315cc52d48f78276348a47ad23701c523b60f381eb0b424f121a4c34911ea198c0d1829b11da49ac1a648ed8cc60c74268800f11ce23b4151847f11a923d614d81a3129523be094812b1c810d2633181a305361ecc6f58348919303cc07b89c0918713e430485d0917f158c2fe933a915f053c0aa819d095922b645688af1501091604b86a720de0914841485990b2482a457cd7d115a0e4c53848ad99be35f2405c0f3101522a630a85448f031e042a24899863e0cbc5d84895882233aa449c17d00a605ea43fc5891b620c32438c5990b2a333a135c31504d521b669a892c90cb3dfc1ff90fc90c729e42b88c2c90bb0c945a144e989d20972292c1d70a4a0b2242bc5a112390e361c68dac90a7075c99d484d8b32164c62c483da86e17fc2fe8927193a24a441e9275193520f62ff883d0f16164c64f4789835a1e22292ce1f0a49212e8d291850616433a41ec5ff153120de26089d6905700bc00e80fe904703dc07989f4804b00947d28f8b047a3e8240ed0e5103a3eec0998e6e903b04b40938e528e6b0c5c1b2437984fa0de2113c2270e691ea621685fb1aca117c239838f1f811b7609d830b09660f8c95b46b7898203e4a07467b8b4614d22a9c0d52545154616a846324c5105e197811108fe366a1a8c22b09c50bb623b8294859b4aac05a4295883a0e6425f844085133554a464273a43a1efc8f1426b8b421b12121c5ed0bbe0bca0fcd2310575038e18b8366804b00948be8243225d0096122823f22450026012800902361b72038c1c50409009600c883d03f20b340128f4f052a3cf414d8f4301c620da012c0e31e6a0b340128f3f051a3d0c1448550804b009479d8f4105c60bb2012c82b005e009420b826a804b019c40e8351059a038c79a808904e64e0c33d929710460a4c79e81b9004a01c47a2435181c60d4479a4071801201c47a6455186163cf2176c009023d09ce13982cd8042009c00480c8850715442a9400980124d34715426ba4163d12004cf4d0012034479b400984d60bb479d821703060b347a2854307a6002414187a91e850b361768f3b042e09ac0c18d0d1a160fec7a3808d0f523d0c1668f33241600bc44a8f40859b0a0c16686b7108314e41e247a9833e07e2135c7a91e961054208826a8f5306840fcc1f91e650bb636e80c705da3d0236ecf33269a07e4715468b8996117a176c2e305d909ae4208f4483f304a479b407180e2007c064896304e60a5c1468f3d1e763cfc0dc826b03f21b7434587a90b0621061fd8f46907b47fc71542ed840600b49e540e780de0bb42f8838501ce477421b426b803e15041358f4e906f0c2c79a483381ca552a371c18904f21b8a416c28121090de60458378905708547a648239e861cb479b481d81aa3cda1a8c1851e6d042669f830e815b02b41a881890211)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b407992c08a2f1adc4bf451595a612c2289c5ff083a145c28a85130a36199228bc5ff083a33d431087bf0eb21aac28b9226996b1694a634c9f8e2a554c0bd4bc996a20bb45aa4897890a225a468c1d709f221a6a01932890ab12f43e79343028622842d54849a916327a41bc23907a20a4c2aa478f9a1e304a388c59b0e211dbe25c88368da327749f48c348c3f187c977467189f608ac18987170e1218345d2443f9a0e10fc881465388ee2d5224fc49f17ee2fcc5fc8bfd14d2164c25c891a8c3f1b443c7449f893e194c6028c071816187c74483eb097621549fa4653801e127c25f86530ce22364610876f183e497c2d585a1063a35d4577476f8ce230841cc84bf14de159c73a4671873216644344653983a107c3298f5109a247ec6144653983a107c25f8c27185213f43298e8927e9194e1f585952031127e24f8bf317ee12e45fc8bff17fa164c46888490ae229a230fc421180514f62b8856314e5127e24f8c1d180a308c2cc84bf0cce1d6c1768c10893f12ec5e48599093e302c4698c0d07d613ec6a7822b15d63bfc2d086db1811127e29e8f5109a2107c1cc85990976194c1f5861f093e23ac3b786db0d5a16844528af68ca730d49a38cb48a7b107c3298671186a30c427d83eb0b3212ec9d0853d23f121562d293a08ce3166430f8d4c8ca7107c1cc8599097635bc27d86711b9e2154268869f0b4a151c2fc86529adf3bc4617485587d621525e4c4bb180e30ac20f8c290b2a47ec2688f51184e17f427e91f891a317fc5fa461f89f6107c1cc84bf1ade39d430f91f891430c74187489797924cba424c84919e921a6a028cb4909311dc5fa483f870612b2419c4771835201e60694eb1855030e0ed89d880df27549258c0280db11cc6b28bc280d7139c2a3402389ce13d2010c4e717610056419811a801f003c01188691e6e0bf401080150c5618440368105100e01ac45080f7109101b6434800f004618ac2f080c3004200543308ef701fe0c5c96e952480d7003c036806b0042005421c84791c0d003e79b800f004621a417e806f00da008400a848911a220fcaa88897020a03dc088951a9e6f3cdc43484890c6221a2473c47f2ac123762cc949a90d321a441f48d5862e0daa434c8e7001e008c0618f4711aa478c3df870109960b0ca2d81d710d223747a5c31516993d1e8518485091601b40358021002a381e0828ea89bcb13445ce4d5d8b2a3792087c10f032e36625c5c0f3220524362fb88b389963ee244ec11128ad21162d89406900f211448688071139212603792892025201e037806d02224204037806d00d6044482f8e68857711e49134101898e3572062c20f20f5008e0118015020220fc037806b018a0aec0f280dc8ffb0abc24485e11ded0ee61dc90db1d5a083c871410190921ff401d85a10186545406188490b421d3c459883f00420054080880723e9212645987fd107e01bc036806b25ea21248fa83b91c0d22ce45981ad17160c6486b4b8b916606b43fe803b0b42030ca8a90d68ffb168441f800f1166030c037806b002a008c06e8b8b0ff606b49d187fc9e8b4df416a4f43835a4c1a7a0c31f2b32476a79fc17b1ace02d279ec31904d13cee2ca936e8a2b14546b74f3780da01ac0108015020a162a79ac4552a4d3cce09d95ae9e5703b42304f2784323b42792cf251e4e332c2b98c309e4f15b42b38c2a9e4b29dc5598565157117a62f685e30bd217bc2ae94a50229377e1498dde9e2717ac22c4f118b4a496a786c1110ea13c2631b90ac9e07133c2304ee78a1206ec2984ee38e020b0c35581cd09ee4ab242acdcf10aa531a368c6d104913b864de8143174d3b764af80f91bb53b6e043808d1ed93b665138a1309aa28225c2c5ff17093b4e26584609d9f278c4f789e513ce343a765d10b220a152487143e180aa07aa156c455020508c60dc827d046100e603d83e100720022074c19b01d1000613b80d300020ab262fcbfb18820e5c62f4ec5a7761882759d1df23ce4d7a758d3c905f53abe26184bf13a53a865fc84c313b13a7e8dd959b22c13a669f384c1097e27ba6e1c19f06ca55e25c6c0b521d2370a254c1db117d03ae0758b8d0952116a74ac5e30bda1562748d4db1662165c6664e8d83ae4b342b3944e937320ac75e474b8842050c490429186320a444f744d389ce3d42148c31914120a444fe840b897e4fda148c3190c920a44269845f085a27bc50984bb1412288c2ca840a89a70c644f78315139a282407682c50dfe288c26989b91425102e26987ce85230c6418a898f13de28244ef8e8d14260fd4148825b14460fac26986ff259a28641cf948d00fe287c1da830923590a4618c8a23063227bc18a8e8d142612ec1fa89df131e0e3c504859507d6134c37f874b259a0b0c2058a19039a025c1cf948d04ce01fc50f8291076a45ac106919689a710843b484d309a213545138f51262a287a746c9cd14123a4437f89b993723a32748c9df131e282496682c3143207341cf948d00fe287c1da8309250249224dcc31f1d2226e2173c56509f20b9a748c31d064a289c747c61709ce1512746d34323ca10b4187813b2b5e336c51384d10c0a196a744c4d123f5158642c8560923b24741ab4e878c5611cc0664e85858a071c8794e83863e49848794e81a7860b1273dc3091fd139e62fe856b0c45) (ReplayFast.packedGroup 6 0x2d540ed842110922d6c27c94d683db571c4ca8aed158a10844248af309f2158c0f6940308e622d224ac4fb0456125245ac7bd0c4117460a184210ba11c4603785f70042132cab18375087e1c4445a8aef1186540245ac8b51b4212ec5fa8b5108fe4ff245acaed15d22b1423f94708e230c5c6f583391eaa346a1bac3750e2121562fb95468e231c444ec8c130bfe3dfc89d471180de304c2ff80210c6610fc43d831717f230745788f7f084230a411583eb262613f461385b71ea2432c2688f5716b203b444e452187d610840a19247094910d669c837591a62fe20f6c5ff09f2158c290406189f217f4030416b8ad6309a0a3c593186900860a3802109862ffc0a38021098610d2010c14700de00845d781ad01e63edc0b54021804216840f6814706ea22d45d2847f0bfe03cc42a8e8086eb0dd42cc843597ea03cc4734375835a19ac3aa87bf063a478c9d485ab182900860f6837500de051c7db8c1915ee05642fb86330e2210b4ad784e700423d445af861708691c4603781471f6e306457b8c23084230d42e88bfe886b10d42a24375828e07b4388837490ab158c36d8baa8ba33f544524495a5ae17421bac66b0f7e478c9d48c1510aa18542db806b182107b60a381591efe3eea0a3c14703da277c80789d883db0dd416581ed00de17dc31986b5092a2bdc7cd8c19010a3dea24ac37503da01bc2fb86330d6a12dc24a847f15da305c27d8d32892b0dd40f6806f0bee18cc35a91df0f7e1ef438a870b092a4ff456a44959a7e476c576822b182d0dd60f6806f0bee18cc35a83750ce2343c27388d915ee3d6461a8c23058608ac38293190d5a125467048d980de17dc31986b506ea3d7c47043759b8a0dd446c4f5f9a1e139ca81822b1ebe1efc8f18c1109762fd27afc7150f3a52f46e8c5a5210e0c7418648e190d62bb457a8d0f0bfe478c27d84e70f7a19442108aee8ce32b1480381db277507b64708f7f0c6e2ea46158c1323c63dc43de84e70e16343c69f8b58828f07b4165814713be27644ea95c72029051e03785f70c661ad40a38dd10e2219c26e8c5f70c661ad46e8847f175e2bdc7bd86ff0e1634fa6e8d44d15d919c631986b505963744ae58c1880433d7c3268bad09f619c41158db308420c4c2d28ba70e2e00843778d370af107b60f689df13b227542ff901588fe33a42cc89d083db01bc2fb86330d6a051c38881ec848b2d7c23f8b5483db07b45af8b5508fe09120f6c14700de17dc31986b50c2e40542a2855509d616ec0f65015867e0d040f6c1ed01922cf447541ed83da37466d08dd115ed051e03785f70c661ad47bf8af1028e16745fc4245ab962d7a0a3cc2b1ba2304a096c245025a051a807cfbf12fd403627388d89f6f04ec0a18fb7184540261c780ed28d5401e5af91e316a93fae21093389fcb132c0114fcd828647b27e5c4bd09862fda7e0c4bb13a13eee61589d9182617fc89d4fb7885a56ba7d9c22b19c13e6e5d7831f16bd16d619c85b51c2d3e5eabb91eb1f2b13ac2a24f939eb24d127c7d1eb007d3d5e2758f569f1b13ac19d80c89f0b0e3c7814f7f985611fc6094f719856304c60e8bf90bfe53da7b6c38f28be49ba795c47f17e9230e611847f1821148646185210da60e3c79582c49ec3076c516489d8c1a22727afc31f21e6367c6ec45618bd617bc2b04f57899e3d5c3ee817a9eb3076c57b4b6da5662db27abc4cf08be2db40bd80572b6e47aa7aac4eb1a9e0d9a7a7c5c50af13d364ef847713a93d1e5ce8f3789d6032277fc5ff26dd07062b393b0801f003c0e04d51801e3542442c00f11091616007858491eb003c47a4d15801e3452778c00f2ab134a60078d288663003c1984e89801e49d2354c00f0d5134460078d108f2f003c3cb4e17801e4482703c00f2a61380e00794e89adf003ca9b4d69801e5392692c00f1a49347e0078d1e8f67003c3d947b7801e1eda6a7c00f246d032600780c88067003c0194d4d801e47725e4c5a10db5234e2ca8c288a2f376c93b4359835a0d6224fc4bf17f101be24f84c5093e01bc28b860f0be618cc27385451ea2082c21ac19b029e10d4701420b89ce082cad7451780de145c24f478f94e231845784517801e132430784e71ece1514a74819b09d2082ea8884b083db3684576406f893e01bc60381ed001e234c31984e7098a3d4460484f922420cc42bc85e10ba6302c2d285c12b5e485409d8db315d507b65f98599181a07b4757866b0f7e139c2628f511812385c239802283db30345d18c0b11a618cc2738bc91ea2343c35a8c0916a62bac18f93a904564d42037c00f0f1e01bc24f863309ce3d9c2628f511a36448419885790bc2174c2dd85c50b8212b490a83f709ea00c400e8473041607b43dc88ad0a2d1e3e24f806f087f003c18b84c91ece2f247dc85c72242490a037c43f0cca1e3c0378d398b32164c5fe406f887e19943c7866724721d6c1a9806f13be0bb44e8478f9856304c6b48d388ccb130425f89d0887f127c31984e71ece3d443328bc90d6a343c597878f097e2ffc5fa8bfd17f617fc2b1843e9a1f003c30b8545068253a25e4c00f1ece139c2ec85d309d253a23c7c78f0cce1f3c3ad934317922e845d782ed17492f26687822b23b62f245af4d0f97fa30d41768c168f1f2bdc57993f3158919966158bf9185212fc2ca878e8a37)) (q (ReplayFast.packedGroup 6 0xc5431a85a10c961764197924b0dfe4d0c6f9830d02760894259811d07c607340618c34828f181c0a1841f1be61c5c38484fb1869044e0758021021f0c1414a410d8972107c6e482c481d701b45d7802118722d7c07593d513bd03ae0368021187230ac5af832f068a051c5d780eb0606379c43d8f591e1a3062075c06d181a52c404bc4bf17fd01b6089809700da1c0c075810d021e26e42398231116a359437f93668463230c1978e2b09aa1cdc4354113812e03ac4ec8d1712fd043e69787bf0f7a1c54087832f061e22d40a181130edd065618e9406821f105c4ea410d81d61c0c04b810d0e220ad40878eaf09822fca087c32f0c021214087870d0fc21544601410f8cd616645f9410d81d61c0c0368097021a34bc3df871509c637cc0a1813b0f7a1c2c300832f05a607c446091c3083236640ca84d1021e08c426284b1095e0fec20d85e10bd61aac2ae84f909f630ba118c6010dce301467494250a26164c11884df0cf21ba2087c7012496301a086cd2f0f7e276419791c30b4a543c4e989950cca5092075c703012e0432036c09707220e6c086839b0c0200842e8810f08e603ac4de815f09a238ac32d8ba70fc201b4380936682bf132c27a40eb88e6132c30080eb04de160427a84d11032196c2b185710fc21f8c38a86ef09c60c3c169815f093250942c9871284df11cc13784f509a204ac6ce426f84de362c23189d481d7132c4ec84f509a203ac7158c1d085a50f2087cd2f0f7e1ef438a88b5061e1dbc7709377035a043a086c021185a27843008c010b32130c086936e873700842e88b6116b226a45a0839b08e617ec26584f516a213442cc84c30d110e6e0d6896a8723025c1c8839b081200842e88503056a2f0c239861f17e6166475784988c3f11cc23b84c10e6e12622c0c60106ae2e441378f771b163a0c48e87270ac615c420c84630e5e050c38a84df09c61de49ae9290856b0ad4603450388e6274c4ec89bd13a219942cc84998cd647f499687e1053e13449af84f50b4a125e32285c888130e440108833181d0e6e1c8865316a50e4604b8391004218042e8839b1a5e1ef438582d52a0a4ddc0d688e513a50e6e4f08f4317610e460108b6116b226a45a985fb098223646744295862e133446a8735254e229c0cd81f38fa200fa089c32f1a5e1efc38a8ad927fa0c340e6811315dd04362b88a78812f19c404b81f3065e0434122c473060a2122086cd2f0f7a1c2c3df860102b20a8c8e1841905aa26e40ca87150c02105c0868c1709f60c3c24c877683e700846168c37048a0c740f9424581c6501c14f8af914f207542b8861e83e70c5c2668c1b022237646c8870d01da327a04bc671012e00845b08b5916ba17ec14a831d048a07ca14ad407158a47cc52141f3862e13342fb8b5d0546470c26885a50b4e2d6c5aa84d516ae18d42168d270d8a1f2c27483fb1a2a537c92140978ce21c0c470832f012e07cc23987ff173a15c42688a6b14d2166425f932c83e707cc68b8a6a83e734bc3df87591a2e29b414a8a688227089408e4097980e0ad4538874711be236c19786011a5e470c6cd87bf0f7a1b943ac870b17f20b4c60984bf03e61074a7e849702261aac1cd839101da193c5908503012e16542c084088e0700845b0888516b119c633880210ba21d4447383450e06105c5d2470382b226e408783031bce21ec20b8aed03b61c0a087d1df11823acc6cc87bf0f82043c20c8417021a1c54ac58bf511ba1dda4dcc4171825239e0108bb111ce11fc60d48e78c0236649bc81231c51239630091df11823acc4b58d990f7e10640c58123082e043438a93930eee562a3a8c67111ca2382381c75102561c0a472c4cd1b0a2304268848b09e923860108c2d181e23842cc8c0091c3306c28e8c0091a712147ae467180422d641a285d111a617dc1818de70d6a19c2469c8d311b316645a848d396a62d5428e8b50919f044419788cf1bb122d619791e5268622d493148cf8e1a367438a88b589a20c3c09d8cda90d7050c25e886a913303e488148859a2e290a1bcc32f0bf63acc8ef93790f7e1ef43e488c103161c5438586d90832138c169872101aa0de2435c7cf268637ca424cdeb110a2e723ffcde510311dbe9cd8c1c8dcf1dbc37389d28e233d344e946e7898212f460245d18ba222645a045d1863e0c945b0449593720fda037c1c9046d0086037802103db183c15740c385861c143568cb52a1d00860618c2b11d6008403785f7099607b4ab18c1916be2bdc2cd85d113be3edc7ac87110b5630c427c8495184610b437387171a4630d224ac60d0842125461a47118bee132cab1831d1f251746061802111d607b45af806f183218342fb84cb2ac630ac21f8c231eb2108461a82c309f61e0a1bac5a10e9d030e1ba8d39018515fe19c940681870dd40108711018615fc68d900d03d915fe037857f03b60b0c45f86ff2686174430a85b70b5601ac18e9581184117466178c1f1a4610b4799457fab8e17dc2659563132a2bbc2738fe51ea211cc5798563095303cc74040c38e2201bc2fb80210996558c1ba80c303da1ffc43588d7119e174447241eda19616ec79b8d1a81870dd4388806f0bee008426595632b8e07b445a80c3028612a42108c1703b653ea254c143109212542548c2e8187275406189dd084215fa45ad5c71352) (q (ReplayFast.packedGroup 6 0x4964184952285ef07844a68536822f014430e8035009e02cc384947f01ce167c0f087ff0bea007c14f8d2505ee078c6f4825b2b0e001c84d83c50b7e045ca4a83090e5d045e01a801f0a5e17b42ef8d29022e4a3c22445bfa8fe20cc3298477157511268e18d2f1f461f2497d8c6a85ef007c0288d250c3a00d402780b30e1251fc073859f03c21ffc298830905eb090c0cf82f681cf00d42cf92a7090a1d1ca0340b3806a167c1c181e10bea187400f861925fe52342829225292a01743bb889b06fe36ec6b880b31bd20bd45f0869b04da22bc31f80e7125e0b6c245881c85eb00d497f837f0d71014601a859f10920142127c5750ad228e44c5888b1505014601a859f0c3a013cabf87770a121ffc17a80510b9216fc06387950e12093c1c7852b2502112406e88330ca5093e01a8703290d014614f80350c3a013cabf87770b3e14243ff87950e121de41c783a5234601442248833049e1c44329856b043a084460480f91c991e5608985750ad219f44c54449862233a43ca8449290a107407c899b0b2e281a3bcc29f006a1874027957f00fe1c24a4381cd1bd2093c2458778849f18749a388330e22194c2b58af317f6165c12748338aea15a423d8a9c8ef33e8c0898e271066521407c877885eb167c28487ff0bbe17b417a82fb2afa0d7c4b44849806200740f28eaa889311243df8d2f28de495a1c8cd6d072120ce2fd938688931d64335844929091ffe102953f28911f46284820504851ebe641859518791a16342841f083a3b7450046858d0a11023cacd2f1c4e1efc77994848ef326542ce89d08eef167c95787af0a611dbe06f80ff00b21cd23b5c76504d91d4656e8a548e8f0c741af938923850bde2f682f68e6b007c29b8531074234a2397cefd205a04bc87847299bd24a0429b4703998e046a17bc5df05eb0bdc38182f48e270a2c06c4709ab0a5552381cee7242519e630b83411f29199623f848518e9175e25f89ea8b5f16541f593ec8abb11fc2fe913a84a312ec27d82508aaf130c540453d898a192a01ac03500c907a6018801d03d10a8e2618c3e83f30064955416b862e13240a581f280ef36b4018823280cb35fc29e8d7f02d629c201ac065006a343430c80770e06187c9a783a30546031c19b85fb0206038c18b84cd26d217142e38e0d0cf207e445685d719ee363c2ac81290b5e355a03bc619006a3434032801f0bee132c30f82a30e060cdc03b83171aa2038c2e287cb1b7a155a03bcb2f0bf6132c415855d07ee11cc373866509ea134490585570b4a4b7c03b87e08e07007c0648d4f07c20cd4921455d965e20ac2ae86e987ee1b9e21684c70dcb22bc07084b287c3007c6a78d97019101961f080351a1a019430f46798ae215d44698c068547007ca8785b901920cdca0340658c3a007c24582b50d122cbc0328317099a2e740bd84d1033a19e415140659c4e044c2ba80648d13543c2d28195238519e618e88f48cef12ec4fa45af85c6370a1f0c5af020200d4686861f0bf617dc30c84cb08be11842f385eb0bde10bc239885928c2155c0ff85c107c22154597855c8ce70c5468545af806a343430f85fb0c321e542d784d109e20f846b28665272e27142ab8b21165e16942ae92df0fc219ac0a385750ade19c623d8a9a8b5f1e5401a8d0d0c3e17ec26593bf1a4e0f844e28b2f16424e2c2ae43e18572543c18a85a101660f822aecce9028e15d42b7913b131102de00380b68a1b050c339450b8bee3534778420190e231920c1c33f0191057e32385c8822b046c2c540778cd6121c0a34065822615bc54084bf151d00d6717815f006a16dc30f84730b4a0c948e1403582be13c42ae815f08e6132c7a8861f1a5e1efc3808035022a482c9b38388806b057c2398f510c3e186431682010c3a157418485f7003e16040c1934d03f621642ab850b0a1a0fdc01a831d0fb24dac032858b0546470c20c8d2f0f921b6430e83091c5e14e400f8d510e3e1eec1ab83551b8e0a7c06a827b2706099c33b85af223e06b448c40358c3215742fb861d02be0c2431682011ea216049a681fb10b2155c28583f708e6187c69787c90db2007c17a81170b0a00d47178539064a3bd48ce919f00ee0d520afc55d0cca19c40af85b70c3d057e2ae86650ce216e42d2861d02be1344265864d25be1f8438086790bde4d9c22d467991e219942fb861906120bd40d092bf002919c630c8557241610bc1bf86608ccb132c2f5850b0aa20e9c33043e184d20f8413642b58a26194c2b882b48ca729b423b8a6a8c5b156c74a85590bca175c42c455d8c3a3614245855c8c3f218c2ba856f156917669a781fa8b03007c06445639fa2526c4fa455d8746187418491a9115a15c42ba8bf90a06301a2a8c62d08b5144e2ba856f09022a3a281c4bf291d137e007845e8963121c60d449988fe252a231c4d525b1110e2108416886716741274417897a38b2204c4c5086622ba1fdc4c1097228321cdc2c30e521c821c8c0df03610c0e19b80c8852b107407c8ddb088509be4de84c3174108c64d484c316a1051e7e58fc113ad044e3328eaf17e503ae60e84bb17f1030e0368b5f01d6044c4ef802118720cbc3038c2b0186051c611826b15ee30640888d8d1ef5051e19784bd02861dac60c40c393be30342608e8b01862bdc7ac859b0fb5030e0a38c23098a) (ReplayFast.packedGroup 6 0x165c645437986f22d8c26189ac86f3130425f89aa8697147426084de82332ee426189c6822726cc2618b6680db155c4c440018226000430e8119099e19c408981190b7e000430e85d1009e3f6c03683790ad629d4516875114da11fc1a5437986f211fc60a406d800201b208cc5bf022600042e88e6300da046426186db0b2a132c34d46db800229d42b58c2e8d37199c68092390bd60b0c0e692ac8b7f044c000861d0b7e133c34d8671863219c234dc1130b7e18742e8804f1fb6121c2b48575000200d4344cab7149a28e41a58a608b7f15a42ba8001006a2adc526898b150618042ca84c3090e33a2089c1130b7e0c64000861d099a19c60dd80648b7f0004a3f85bf000219c42b58e6314ea0d4c2ca8a688ce316fc0008c2f13b60d4c2ca8bfa8c83131434d462d8ed609a22dfc113000218742df8319099a06ec2e8c00100c916fea3f8001006a15d42b48481149a180431287bf0e02492c4c545138726317a1bccc2f15e60d2c5d541bba93a013a089c0010b7e0004089806d28fe01949fd81cd255a13dc937841d15da074c5364113800251fc03280350c3a15d42b4848114722adc526834b14c2044c4c584cd1fa6013a089c4810d6e0e4c541406d806a290c2b58b5a800306ec036861d006a18b418085050eea044c0f0801f1f6235342d18f9f0bee37a40fd80010c2a17c490585e8800306ec03685050eea044c2d181e11bd2187401a862d06020de42e883451dea07ec11d85390e9e144c12d9155100600048c7462d8f2a06ea0fec61d03f906ee30e801f00da3a240278379022618b4a4681cd1ede06ec2398741028e10263738d6483770de4036801f1d12044c97f948d039a18740278f6f0c5a0e840f28cc7037610240a38e2713c22be461b8c250456050c98c462d8c5a2ba42ca8af48c5b165c2ce8bfc80db0de401a806c8c3f12ec60e40e989ce03a21f0ce290c4a03b43df817b0e2a23da074c0e90a890de62ba8113006a187400f862d0eee1684265837925fe52340f08117039a35343948305254e34840fd85a50e9e190422a8487068a46848f086da86f318b43bb856f0a720f842b785750e06187c717867106f10f8608984cb0b421ddc2fb801f04d60ae4a879215267e0f8400687b325a2066c27a92b309b211cc3448cbc8c83192422d84730c8118b631692ff071e187400f8e89009e15d43a3847b146626144458a7c8e8f523400f8e890c3a013c0e687468ef3130c25e8b648e8f00d45c293fb227625ea384cee703c91b4650684bb13d11b3625e8c548d73132c24ac42d092a12ca316c4870c5a180431287bf0e2a15bc2ba8a3715621ae4115861f124a0c32316c56f0e05052e7cb814b09ce1e02272c10300110ad64e28b2082270ad401a801f1d1252340e684e502261b343168ba3181e2d4c53582c30da250aa316c5750c591b3601a8ad90d99044e15a84e5291a073497f801f1d12167c01a8113090211dc6908bc316aa3c4460d46d1842a1bfc385922a822700d427282b5291a073497f838f0c3a007c744804f0b3e34842d287090aea044c36894810b2a2fd4a7e8c008e1300d4320cb850c4a1ef48f286410db74fec52946cda7f62dea320d1e10cb113963ca84e48c5b11ec545452d898a22ba289d3551b2e080a272d57f056b0ad400f86db0c820084289856f0aea00d43818a8f0c0216ac7a886150b6e18b414b84d10c662a6c4568a8120ae12fc29684e4856b0ad401a8b850d9a16843bc8709185a2d643448ba90c4a1f2436c87468e13187c36687790fa214e438185750e111f46344861e80db18740364795a54e00d49c846cd806a1de43668b5915e229c40e993fa8e131c24717434b84560d2a366c035170a1b323bcc0350c3a15bc0364777803e2f223a3ceb30b4a4f7ca7a47358c02234a384cd2f0f7a47946b58eb308320c9c3e486d90e161efc38088510586354ca3e937706aa061ca1a4703806a292c2ba8b588d9b15d42b785131eba2a3a35cc0350c3a01b42ba856f0d722ac451b832f04564d4469746b9806a290c2b78a4a857f35b415f82fa8d3717ac2738df68d0b12fc25d8b0c8ca70c645a6405580aa01640c04015818e00521bfc5051b760dfca304581867e19e40644035806a19e42c0833f867e16ec8434051873e01422aec4cd2461147653d84c31305137e25f89808893295c52c851d14b501c62ef85ed0bca17ac2fa807101be046c063819f0fa10bd62fe8b3885e31b343f2865a81cf0d6c32540518a0a0e842854035806a0144073859f0996045c30e804f250e137c2fa8f9f0892007c0f08d4d0ffe47fc1888033061207ec3a782f50b92200c17b81cd2a76032414d82f101be3bdc23986530ad2398c2ae8a6c8ca751444c542f58b3e007c692825b05ea14c226fc59f0996045c00f81e11a9a3e7c6b7892f1c1a4b442e2920b1ae1112615c921525a2383208bc0190742045c39a424f897a130c62b40e78c3a00d4027859f00a2132c073824f071e521c6638116849f093c73181191116557c516411994d215ac5fd41179f3e17d400f852f0bd617942ef84de81cf167c7cf861925fe523428295a681670b74417405180a2187401a804f01661c24a3f80e70b3e07843ff8383022e172417b81cd03c61d94224838f244a4efc38485fb0f2a51fc08c869b115e16fc34244498b3e007c29785df1a52)))) (q (q (ReplayFast.packedGroup 6 0x180431087bf0e02004c531837328b62b8a1b9c0130002180431087bf0e0218741b98be30bb64d945e343738026298c00086010c421efc118c7012599041e0d6835901e618bc16440138462004c237810683b3189c3e486d90f8a1b841e74107876e000408381d90c4e1f2436c87c50dc20dcc1e7c2a512e6074c111812f26490dce1b98ac883b30dcc5234107800207641db83cf0c4e1efc38082c30c4e1ef43df81cd03a652345678ac50bfa13f403c952d15960e3c1da8106879f000431387bf0e2a1c043e08a29058651a469181cd14a604eca468a450d12526c9988a49083656ba1dbca4115860004a4942738f7e1c04a2d41d983b2189c3df87c50f921e1c38086e10db209cc05c92ef159a0a944b9959f059109ce52587ef1451076652081d9168d08c61188001076e189c3e486d90f8e1acc1398013079e18dca4789ad1072291a1e7c00104e6004c1bc8ddc8463004c1db82730c3a0c1c24980010c4e1efc38083cf0e0608c44d580f3259508c60008ddd0c4e1efc38083cf09961f04ace8779135e0b14161823101da073403c95950202523403f928124fe26d2381c0010c4e1f2436c87c70d661c0c41cc0f3035a0d64992862f843204e2249c01304e6000431387bf0e020f3c0ec8e1d13650f3e70e897a876f09cc0098001134e03cca3a8e8084e709cc000861d05130c1c435427380260004139842b03b22dcc2818b6684e7189c3df8787149629144a28a4283b313ec2c981d72139073e30082c324da0834a3e4049a5664d3c0c040138026012400081cf0c0218843de870b0f7e1c0416286010c5e048c9bc41cf8c0218843de87bf0e02073c144870b11ca38740889326839f38744be40138c02000431087bf0e023554024861d00020c1c43586010c421ef438587bf0e2a1c04a4681cf00260edc24581d9226e09cc152915d215646421dbd365239628c2009c61d00920004183886b009e1934a468012839f18740248001060e21ac027864d291a180431087bd0e161efc3808013039e516c0ecc3cf1a7e2c720e7c0490c3a0004183886b291a1a2427e84cd0002180431087bf0e020b1424980ed07424a04166858a8027000430086210f7a1c2c3df87010026516c56d893b15c1004e30086210f7a1d8438587c50d4a1efc3808839107628ac5308a5514b60b0c0e781d909fa500c1da83b70846004a435c5f51be21ad239fc0fd01f634a22edc3190893133c0dd42d7839a3392139c20f269a3bf2024c001009209cc30086210f7e1c043de870b1c3a176a139c00104e60b5c02484490002180431087bd0e164fac674886b0c5f0c7c16a44498c3a0c1c6f88def0d690b5e02482730002180431087bd0e161efc380842b0892516c58d94af1bb2354c16b831d166607d42d58b2c889309cc02480010856180431087bf0e2a472c51b442b8c3a0c1c06dc3190b4210ac3a7928103f5012613980010c0218843df878725de373c3ce85930f7a1c2c38a870119d2036c69f80488857133c18c85a1085509ce00086010c421efc380827311e2000430086210f7e1c04139844911920b12249c701298111260008449096e226a224c0010b263772139c0010c0218843df87870e0209cc224867114bd1126a1092ee84e7000430086210f7a1c2c30e830708922f3c139811111c21cfc16a4449899a168418c80010c421efc3c3859325de373c1c7842b03ae1122215c74f0bce07ec9a7845e84e709cc5e7437381ee4b2a06dc59323be1ef4300884919d101260248d6309f6180416281d124de56c41b980db0c5e10ac24990f291ef4d3c1e68f0091e338744e348e7872e1112270c021181d11be2cb8595158d10968278f2d025e4422166c8fd27320b32139c2731789065e04e822b1f41004e0888dd908de11c42128421032e004c27047798ef226aca4d89b091cb38744e143b789fa16a41db854a91c318cc43d4149a796052408f48df876a462a46cc595132d176e5018d3f138d01960328f2488d71814235448f8bb6123a074c5e301d10536017814c918718f46d54853804230b2123c0891db5013631f863b048d012e31f863d009601340c0449d84ee1272418c57110a5147628e88309183165449048a78c0244ea371c0d50dc502b606a80ac834b12ec0d24797811e1e5a44dc6270f7e1c043c384fb1eda373a445c0f3140e34fc4e5488580023772438d1c11e1e0f348df40e98bde03a4ad7486ba95a12fc5b381111895218e4e784c3178119560438654909313ec683843b0ca120ce09290a6903b0cbc6ec47eb8fd6284425d89ec8fd712f42618c588fcb133459080e1007d1b4663284c314351b3636686d08d7335943ca86b88d9b130c366467793ce19dc2618751897a30f233ec4c3097a29fa2ebc7510cfa175a3e8c7d113f612fc4f647d18982130c621467793ce19dc767479581c235f23b5c6010bfa2e3a2f4c3150b421dac08e45c38bb617a20b2c33d10ae038c0ce85c30af1035e06b81650fd642a22d9d41f187e12ec63f42a38b660a8a3c0c6631ea912162428c8e85470a8c4fb47518cfa27e23a3c9810b2a2632381c9ab0b2a26da373c41f1f991b6e94094868d37167c2fa92308ce3516c56f4363860a0d8a2e8c5d113fe12fc4f845d18982130c62345bfa7ca130425f89be8b67130425f89e88aaf10642d9451da872512a26fd4d5161e) (q (ReplayFast.packedGroup 6 0x1efc3ac89fa932b00047c48643204239748018219115628fa4c9c4c3090e11fc4ea48ef890e3caa395d5a506d20cd406441f7907223bc395800321c243640fb90e6927f0ce41b24899862e11221bcc37909020c5c0094711860a44e2240c59f0bea54542f292ac86f32bcc000948d09022dd4388837916c63cec5bb47118e222bcc49f471195e612041fc80130e2236243bf8993291a004c44c898293270004a468af309022dd425448998572081c30e8b4a8e230004a468af309022dd431087bf0e021c444c984c31131264e4cc898291330004310948526d91c4653d8b4315f5120644c847709021c445aa489995e61c441bc948d07f2081c00980010c3a226415c8d890efe257c5a5897a92bf03e446c48998e2252340009489113123666d48e80913322643df86210bfa1adc4da48998e021d644af897b28b6264a422c8d913411c4657980130e22000430086210f7e1c04925875907f222645a18995108a047244cc981130a48ec4bf47118c3a120438880010c0222625a5c3051dd52d0e30093c328b52d06a2d92711cf12bce265801315e60c542d18b4d0bca14c2579c0af0026000430e83050ea31d44a434aef9a9e13ac7a747518ea23ea256ec82b0dd1124e261849295b34a7c4ff4999a8b6266256ac1d319c9186e225861a95a32f846dc49fb937227eca42845115fe16545934813902629621efcbbb176a0f7c5d04acf941628841efc3b507bd2b262cc859b145d044e9c787bd0bf6044c597936e82271b3415188b502252b1e2fd938f26de1efc55d94250b3228ba561c4c5095d2aee51b859d1501203e8ff880e950702fc04980c11ee647fc01241c5a92e0712012c01f011e0092287c6171d624e9a012c02501ba56321a0c0290056143a0c1c341030522be1fb88ae933720e47c4958d0191265e43b8ecd041a3bba4cac999132e266c91d899494c3318c65d83eb1999294e5df8bed07d62f7a41bd0ab01c516f69e89592839318cc0e4883686770cec2de4a15942a284c25d89ee942b130c25e8c5a93e728544f9842113e923060a184211181290627d84fd155d28ae3b39406942b107c20e8a00942311fc58d44b3896612f42608a8c93f752142ce859708a231624fccc950982288a4f5d2511b2521b625e886c91ef46bc47b91aa93cf287c2618c6892e70fdc372454b876a152a4a5cebd2b7a14b2403c94b100d12764b98ccc83ef12740fb49d7801238c40928f5293a3059c1e992c693934b140cd819d0a8926f65f88fe71d3a049483049b999ea18841e7c7d113ce1efc3e083ce870b0e1472b49ab8cf2347a4bbc4c312ed205e40b89aa936f17fc2fe8ca4936350bc25c84bf18ad154e20c8552935b166431c49ab98ca167459949a7986a2ffc1f58c22929b12fc9d249218916482c1ea47c78f8e24847304871929a21c24ced58302bd25364a68f0507a646f24a6c3d907963c1a289c94b129a15a4289497384562cc23d1d1b721ea04ac849454b89f2152c3d1852292d7150429f916490bb18d48fb47f58fea0cbc42e49638f46258a4a6c5690ade32224a5c94b129a32324aecded1e7125361c9839718c5252e1ca8397188925061158890927746248ca823f1f5514f631a853c925f04d487a492580f229fa0f7c395072e2bea0c3c185030e07bc94d82aa9067413c4198f2c85170a2c82b419383264b1a3e3ce0b025e3f3a1eacfa31af20f543e341b382ce4b1c1e681b3001224940ae8fd6924b3fb41e68fee91df3d6c4778f7c924354e473e491da6b60cca478ce171685064e0c9820f01ad23966288c7109aa316a154c2a9167d226e26592149117222c2a085432361222e8ac853f22c51e9e3d38ecd0a7e3b5a435c5ad12ba0d9a41cc839252a3afc109912c9073454479391188f4f15043d345839e523ba42c18f308f8f35e477240418ff6000c0204779a3a647342c1918a8ea3000c87a474d995232ec26a8cd08e072a1c1f58aaa8dbf01e409b4689948e0444545420b898a082a342c397279a35da33bc6df044518be31a84c91699093e0a385850c5e093c3428677262e12f44f84685989212f44f2462f8976130c50a8a01262e283a127c24f13d509be431826f0c5e130c4e19317139119de62e8bf7262e315a317cbc1176a2e8498b8bba879f0f3c3a889e28bb7176c26184bb1339176e4cb84bd15fd16162ff883d097a12ec4f245158cf21314273851507ee082c0a7c02f029d12ce4c384b913050e0608383810965158e4a085851de1140eac5874d0589052e7b7820b2a4217840a5449389762842237c4c51f71008e26280228857173c22343cf8b2a158a1dbc5a11b810dce2ca8bb886430c8406442d18c6e19da144c6490c8e0b42074c0e90be1041e21691348027004c083847f090e2d520e7c68515f5041e00981cf0002041a0e7c013090e11fc5d241078c02188c3de870b063e0b540958cf28027000400981cf149e2d2c08381d915a1041e0008013039e293c5a586270f921b643e386b30f7e1c041448107136d0a2600981cf08562ddc2818b68839f073c00980010c0218843de870b0f7e1c0444582c4839f0a241b980010c0218843e486d90f7a1c2c3df87150e02004c1618001076e0c7c0e743b79e8228ea183ca8529362aa2144c0010c3a0a2400086010c421efc38093650026187418380db19164b3454943738002) (ReplayFast.packedGroup 6 0x9411481070b3e17d430e8679116601c41d083092502160401380ff0229093e19f80c8820f041c11a810711de0094000938f0f7e1ef48f287c90db21c543808229020e093c4c992e0849f11cc2ca86b9049e11ec5d684631841093e20482f4820f041c114859f004a0de4000861d049e14d403885e50e9d093e18886210f7e1c041278e1d13e1093e127838f062218843e286a12b3a27845678990849f0c442ca913b1449041e12785e50452167c01283790c3a041c3a78071861201c2127c59f0a6a041e114839f071e009400083110c421ef43b087c50d4a0a24970824f09960c4431087c50d4a1a843df8715020e04ec13784c32b160f7a1e7c7c90db21efc38a87010a0509be188958b04de272a144c229073e0e3c00086210f921b643de876123ca1f1435286a10f7e1c543808025079e0fe41ef8289092612642d3931728c62fda24cc46318ad124e28189e485130a245fe43f9871e18843e486d90f7a1d843e286a10f7e1c54380859507f2102424991d922762772249c7c90db21efc38a87010a062872204c503140d0fe617a8be9175a49a45ee43cf899618843e286a1020e04ec1e7859519ce0f7e1ef8a56879f339c89d89ca849f0f3c1278289028d0f3e12784928513319c62c9269189d02c618480b0846b11fc258422986f2187411482d1046a0de4114800105120f3c1fc84210a2a1eba1fcc3cf0bfe188c77187be879f30ec2ca8c78846b08a41bc861d046a0b4628a82d0846b0de41148001046a0a2423b8515079e1bfc36987690f92188c2fe883d195a28143738c4c879f0f3c2ca924b13c90f3e9258a06846b00046ee83cf0b46000431387bf0f7a1d6411a85ff083a489c1c7853509ee194211ac2350b2a257c4f2423592be281a114c311004a000430e82290c461efc3de871523ca143c1fc82d1046a1ebc204853308c62f0a204c7af081231f464b857d0bb50fe623984c509320fe45e1450f845211dc1888001004a188c3e486d90f7a47943df870108e60f3c28785d707f219242b045d7a496282a2b0c5a300021c8414f8269044a4d4a287c5bf05ea19aa1fcd1c925b10bd65e98595176908a61e783110b460094000861d04520b4417a850f0f5e0fe40a18e6a8a1f000430e82d10c421efc3ac850f071e14d427b86210f7a257c4f98650845308a4a4343f999ea0fe467395568903107432842298622000431087c90db2009411485610b7e12042e845618622000431087c90db2009467a83f92aae12061e78721053e2f84999848084530c4411485bf0fa2175c2e885a7251508a61c786210f7e1d6438a8cf50882489c1fc841b0ac2565c11445db884219422b0d3db141514ce63b8c73187616bc63c450f88a2489c4af8a00890300049a94409990e4dd44ff43f9976616544e5895f178d0f3e30e8d850b3e00942fa861d079e0b4418d853c879f00046ee86372826521217ac627079e2212144d36f0bfe17f450293d318ed08d611a85fb0bfa174451093d3192508d631183cf26dd07de1da8877132e3aea0c8c5eb0e7e10c2058c5eb0bca3812012c379004a02c433c833f025b2cf406440b18c3a013c09682b903ee02c4096c61d009e07dc0c8802503ee11cca8684cb015e0a240638235269a13d40d0812c851300940fb847309963dbc20484ed09e907de30e8d85004b18740fb83170892009415c837903ee0a2430b8339062e167ca4683f90ffe521c95689c5282a17b45c682fa851307dc121c61d009d07e60fc805e846f133418b81f283ef523401282b9004a07dc058c0b1015e00043a840b186be0d8405841f7804a0ae40fb948684534efc1d541f784524894a419495004a0de415b9281040a07dc1ae8243255907de2cf838f015e0de400085f506ca14f419c8155126617440fb4229a44a520ca4a838f004a0d7c1b09281015e0de400085f50b3e14f499f82b702aa003410289331af612dc0fb850f0bda4ab20fbc00113423c644cc4025a91a00920e1cadd020101be07b88d8806718640e181410ac201ba012c61d0066226401980250323168c18a82710bea226c2f28be10cf500961bc802503220ce41b4419186f200cc01281f70622000431081910f7e1f143e087010d4a08a2038c53300e20a220fbcdc50e5506460fb85fb05e900961bc8191067e19e411a80c9269a3dcc01241918b3e00cc26585f51ede4d3437b80e70322000418886210f8a1a943df87010f8208dc11481f78bb607dc9b742379ede13c4693422984520c449b7824f28b60c1a114c5970b3a516c54241f7a27621120c8c379269a02bc01980b10c7e17d426582cb09ea3dbc20484ed018e068475481911e2614ca0c8c1f7089e0362058c59f0e9e1b14834800c80671204019405f899a1f947c740338b3e26d429a850900660c5469e4033936a18741bc85350a1208dc0818033003202c48ff848b132a0cfc33c8205133500ce45789b506f214d42f6850900660cfc19c82050a1d00ce08185350a0e142400080af269a017c019822912ba471c0c848af936a0de429a8509046e141c2f58515098a22bc4b980af003247fc4ca48af898a22ba4dac9b509030c5c24049b58b3e520c568948306f2000430e89b5067e0ce430b8515139208cc245918c936b21d4a4a9483250208dc4cac61d091626524d0c80b11b2324a4ccd54903262b62499c5fb1266))) (q (ReplayFast.packedGroup 6 0x11dc01a806d271e1efc3e487010e2a1b64254938f0f7e1ef42fd839f00fb01f44f644a98b262ef428189ec873f03cc45542d188ee18741cf84a905a21742254c39f028e11dc30e84a913e227b428a85931d9d12a6254878b24ae03e453d44a98b26310c4ba8c4e873f051c23b8035095218dc1cf44a9a71e1efc38092e10b26310c249d24b13d912160108c008623075412641478b3211dc0a38311090a12ec1b2c0350a2a20f43f586231a0e13ec1b244858622166423b80350f16495c22d80ed071e04049b785cd0bfe2a7c4c2850d15310c460a384770622130c25d84bf0a2a27d2188c477006a1664a71878b028e116c1cc851926de1f3c34e8a930503173430b8515107a0fac9f891fa828f166423b803500da121424983110fde538c26181d1028e0a049eb8d06850300d4512881f0bf64d4c1928e71140e2064340926d0316136c14086a6892701b423b8485006a124c2618863139617ec0a38d068927166401a92e1278e4dba242c599006a12143c583110fde130c25f87d10ba2201440485fb26a60c94738822d10321a04936818b0aa512162cc85bf25c2273c5e58bef1ed2387c92540e98bee10b432080e8828f130c1c78395028e4604080847301da55844ea43118b321e2c01a92e1062111de036801288b74dbc2e58dae87f302741f58fae87c311fc45343a182be16d41b3437988b61544749845886c703dc28b43398122032217bc5a305ed0c863b78102860f0a1c2ab42fb898e1ea2176c2b90bd10a56260829484df37ac7a3425182b2208a0a7c14f07ed04b638982fa810b005c541406f83020384abb406d80de00040368deb010a0ce433c88f4810b01bc000806d0c3a04b46f583170f020212096cdeb025a0cf418b83051ad102166f5831711e101f627d83211a0d01b6036806f0afe07f4036c06f00fa0ce47478d1b09a2432c2d2806d010a076c0eb943f145e28cc1288a3a810b343419c8e8f1a3613446d888bf195a287465f80f3088501f603e806f05da0d8c036826f063a02140ed8da7117e2ada042ca29146602141bc426f86c601c4137807d00da01bc30e812d060e16940ed8919147628cc51784c309f64c3c3a58a31038650fa1b1c06d03ae0c1e30e8710825b15e42758d4f02be0d8a036c071165e01bc03690cb0a2a34342d289b7025a2a04558898915362a94520874a825b0cfc33c830703a604b4762433b89fa069621081a480db01bc03e806d05db0cec2d5833d019101b6038806f05da28dc5408ab100da262411583a1153614840e18aa485db1dac176830703a6516c76286ff08e64d0c7f2847f1406329c64d81431a450c1e4cf8a1109510bb6151830705da0f843328b4287c32c6c9878b0e8743262454d930f151d0c1e4d98b73261e2df2176c99f13ee280c23b8b4280df0004037416b88e63e12037c16b060e0bb40378a89157e166427d8aa30bfe478c68383658f7e1ef4190c38f2a590bb6183816b00de2a2454b8abf1ed21e3436582ed154501be190806e862354749b7430782d601bc038861d06222ad217ac4bf0df505ae037816b05e9070e265842d15ba252c0e142f580de0c542d08d890efe0d9418383a10e9e09ac17a893514fe050c4c043a18bf6234c68b8a7a860f0d940378d890efe16849c787c10f7e0c542cc83a10e9e09ac17a933f060e0f1c7e883eb130d0e862cc839f8f160d2c970436580de36243bf85a1062a01c41b2874f04d60bd449a8aa5028626221b2cf7511550cde66c86c886431874188c2b91b124a9ca0392b3060a0b7c06e42f5862a168415c811d1b121d3c9d7877f123a0db2149c30511a905ae08e82b903fa038c14983370641044e1f583c680df01c4089806f02d6205c01a87ef0f1628fa0b5c06f022600d4a7f938f0f7e1e1c0b58a2f03ae4bbc582416b806a53fc9c787bf0f0e345c5168945147501be038811302d6319455a82f500de133c18b8b3303a6205c667945b04561c1498c81450276532c126406f806a323c25f8c8f090a01ba17ac07102d61b4450d88170f3505ae089807102d60c4403882f5006a4e3c3df87010bf6133c18b807128b629c424383e115610bd601a938f0f7e1c0417a431182d600d49c787bf0e0217ec597831082d70d941cf8b0f006a4e3c3df87150e021f0418b84cf165e220c580949b058a2c8c076816b02f604ec45088f4873f2c0425f94d886cb2c0401a8b2f07410c469b7945b00d90bd6a2d83f882270004089807105ea0e7c30e830506ca0c4217ac493152e28fc55a8a8907320bd424cce1f2585124e137938f0f7e0fe4a7f8a2f146212fc33543f995022a3c25f8ac68227187408981d70e21044e0898071172a2b545994273803621aa089c2730c3a044c182836587f22352089c36500e253fc08944099d6a0f3489943f9a69a07ec2e3885486cb4e3c3df870100e24b349c787bd0e1618745668b01165e0e8418b8305163634dc1b243a1ab42267a139c071074209cc9c743a1a71e1efc38092cd07410f7e1cc852887432c3c39a8acc873f28fc3f78ab486f338744bc4311a71e1efc3808e1d28190bd651f8f7b15690a267ba81db0c8509be5648aba8487075c114c1db147102c618b885c80eb0c643174071a91a00961bc80710cf2185c01285f50c3a0cfc9568075016104567b384e71c0501c61218070820f0494833407186f2) (q (ReplayFast.packedGroup 6 0x29b44ea817f18361c8c60a926b16aa07d470e86ff0e16065416942fb842a2e941098c130b3e17d40bf8c15009e49ac5aa82fb14da1a5c0fa872906661ad217dc213182608545d2804f24d62d5460d817f182a2bb460b84fd0b4e165c115832f10fd0b4614c8bd71b65085610a8c1b069e235c2c0801329a2306214cc597045648a41624219854a055a10ac17f0e46084c6098325042a195c32c81cd0fc21f9c38a86d903fe54ac39089d5044a0a7c11e8aed0b463cf210ac17f182a169c60b42138426075c536421382fe305427c82c30e0a1a7c53685670e6e148a0bfc299042a008460d8c1302fe169460b8219183217ec00082130d02188c0e687bf0f3a52f4112811d064a2e9210cc2151826305c2c9861117ea08643339239259a29b214cc2150042306c6098aed05322d547bd86ff26860d4460b4299853229b2160c03529fd0a6657682151826008460d8299174a0b44a7f82c085a315c4160d26b18310a6657682151826076c0108a3d183508560bf85b70a0a306c14c8aed0eea07345fa82150c320b0460c82190e82165460b42c1842a00d49de4299842a08ec2f44219897e0abc601421596aa05fc2dc92ff291a073410a81e104060dfc3088c190002339210acb5502fe16dc60d8607182e16945768351065e3e0a0bfc17f14d9084e60b851109f6164c0108215183505fe109817f1826305c27d859303ae008460d8215183249ac5d2839b053e0a942e485a115d90856000914882ff084c30c850502fd084e46b82131d124bfc2cf948d183601740e682152a1e1c2468e421596aa2e949ef942a8427304c3688c190c2253cc6098b550042306c60b950f15da3dec37f934306a1055e0e9824902ae516a0ffc6d90da61b5c28141bfa342460c18590cc836f0bfc3098308825b177c2f6812d173d0606a5084ae82d706fc1604115822a05ac79182151d9905ae10f821322d904568cc8eef042e453a06dd54301b6087c10b914c81b73bb410a8ec881b329941928ac081a70a6406c828305b6170a008c18102fa03840084033a8222c3a007c0010da2186428880330632003c069806d05720174476887b256605da069c0330c3a0c2406d400f80660c642d0800f099e17dcab5845e80671444597800f006606dc069816b097650fc21682fb09d20454a04416b88b605ac6ee41b78fde1e2c51740d38f16154a019c511165e538a007c00f0c7e0c6418b81730da2187418485f7269e54cc0198745033e212a007c0fd0da217dc288861d03fe113c007830901a617646c081eb277e1b4429c9139036e123c28a41b7a37646cc20991851c3606dc3f7882c81a7187428886d103fe113c00783090bee03f41c780ed099e16e46f88d81137653240f582d1227246148c98f01047a06dc06982191bc21d22168c0fd23fd003e07d85f705a216e400741ff8da2133c288861d0dce11642f381ff00da21ec0f341ff899e116421785e701fa17dc184852903fe1f7c70346e788e603b496542d185a201b2007c06d1b4a003c28683031c191b4614980128d9b075c7b046a98d520f2c1ec8ea48b5f12ec2d746b983b61f0a232c3f108d20aaa106c7cd2795031606286b90d9a08344cb84651cd11b3675d84651ccd1ae643b8219042641b21f4cea90e3a1ae41f481311cc91ae638e8d831c91031635c846520e2031473646c9a3c2299a354d0f907a63a8a099c5c50d51049e4198127026639f22b0c56114bd1ae64cb91288d4b0824ad6924e8d4329a45368a7512fe2304537467b937a1f1c09087fb043e08540918e688ccb26344c389791302374c4bd4389871201fa204c409226114a62f08528882b456420a915e8c8300d43404093805601fc00f809312ca24e447588df128225ba317c3b5013a3eb2219c2a50865025e04b8c0c8c0355e427645ef89fa34222f4c6192b51176e18b893e8baf3584901852e8ba355c4a5445178c32145a2e6c1d71571171e4c78567143d16169a18dd08afb00845d8456194b20e5c52a455783ae154e0ed8a3a871320ac1c4454b8912499a299c0f70d0914a62f585ef0fe514862b2854a8a2f4fe406f89668a2b16c49d782f28a1f024c71d44b18e021c54254400f8a1a003a159c5dd263509be25882b304dd14360189320896337ac5ce8f8d01c512a61628bd7061d11de13286f8888f4f04495817a83f308dc0fc91ea852718741f082b9052604621f0c511073f079c0364365a38215248b442d1aa1e079a140c60128ba01f208cc001023201f40e694e30b2633945b44119800201f40e68f4880fb0b4408c807100fa0a04632867911f6093a168c11900e201f44f48b6707c2312a140c06d00e201f408c8bb913d24f545b38035079e4e3a08cc07d00e2046423b803505020a8c36684c30a2a286c168938e850311dc01a83651dfe00d41b292e100fa01c46558ca70f9e4dbc34e85cb050104661cf803500da01c403e8bcf0bfe04641b2936e873f01c4036807d179e271c1f08b4686cb01c403e859508ee00d46538a170bfe2e2a168c7bd23ca1efc38a8a032b16118c96c813b2b4628320a3c4d5034903a61cc844680fb0e7c16884cb028e11dc01a806d09621434319861701d212a42c283650c4612f43df807d0f79143601a89f12a3e2e2a258c593177a27b463786330c2e03a442681ad1c4912a66ee845b2012495a1cfc2d1028e) (ReplayFast.packedGroup 6 0x17e403b9369294e3e4403dc0a11b5a456a03bc03d02b2067c8aa80c7217a10548af80d108a601ec7c8817d01420c64289807722b501ee21c8159033e4554063915900e605d407284670a2602b41b7803d033e4554044818b01a2018c03981bd03320eec119868d00f63bac1298dc2846706f4888803106de4554337839d0a32147c6d68d470f26456c8a5836926010666985931104f2351c8a540e5887245641b7803d22aa034403987b10a261ccc39d80ad0cde1a440de839d00f6075c888409f80e611ba01bc0731ada24a200ac073026a4574250915f025e402c49480df01a236d46db85e30bda03947c8803703320bac15e91551e6a455c2a68415002a12ac8af818b01a205748aa803700c6144c043823307a208ec8b1809f050e4c722a6cd6d217a0574050915b001615641e88512833301cc097900b273224a2072c073025e402c49480e52732066485e819f22aa031c02980df057a03fc0ac80ad0a270c2c8a240ada2aa08cc11d825304b2452c77580ac81cb24a4072811a8943437c2508ec6895735b485e44a1925204bc9e7900a88df24a40978745201511267739490828305044ce444183a628f2217c293065b00d43f742bb885e0b0a122c325096e18dc30185a709fa350c43f87e10e2a1aacac5841b0db9061e774830b1d2d044e0798982816f003405b92e703f504360c382b080874dc493e403b8076010a074c6390dae1d040e691fd061a0a7c112851480872cdc0218beb15720864669403b888200ec0218beb12ca0c7c1928b991356335201dc5a1065a112493d810d0226133435a8653199600ec64880f7058a1bfc38393430d960c341128515039a31a425584bf0b320aec0744113821a11bc648410d889217dc08685a524f61ad42898a1e821b17dc224810d18d2044c35a8244822718d4968930319a6330495981128893110422484a11922287c2d285138a2614a637f8e1c8a2747949a1830f0276050c6608cdb085a56bc268865d19a91286224846f943e13042e14449863213340dd8c31089217dc6ff83a30a2637d2224c6b500ca3802220c5a1065b04342e4424580862fac28d8a1e821b010c0868beb19aa0c9414f87210e4e1c0438a82450522287c26684a8848b00ec021810d17d63354192829f0e421c9c1228cc10e2a050cac542458b42010c5f5853d0a360a420e3d5730c95043601d804317d6259431986b5143e349433c84eb173215e42a3819b0bc22b0c66080a3828603cc7424043814611042d185f5062a15ac0e38b99048a028c220810d19aa0cbc50f85a30bea050c02193451922073444d8d89256624d2086c0a30882168c18a810d121a3242086c0a30882168c2fa8315008611bc6604043848a287c0e38b990146110492587070d5e1bfc9a1876901f2168c2fa83150ae208ec4b0814312b6107c086855319ba1284187816f031610441968042848b028c2208315048a11246484245814611042d185f50b72071c1228e18888314a46608ccb18d216642204529814614a41358c908a53332c6348599097e16ea220d49b24724b3455c42c7858e3754383852708571b2c21540a3966e334c2cb80a313ce1532074c4bf0e0a1c1c34f86cb0a4e173c0748c7b0881028e59b8cd30a521c5c051459d8b3a199a2dcc0b1198115363338529a47214a20e3c1c7192232bc9fb84bf18d1071e2a681c71996334c55c81d700ca36c20e3c5cd099e17dc66981c7166e168c90b804e838f173416281c7014515362e680ed01ee324426785f7062e2c840bd8d6d0a9a16e4660885d0202015c5b68ab911c6162c33d82df01c516e62e684cf062e05ec09d8caf084216e425084bb18d1153607b8c910b9a133c18b876d0ee648e436b84a9063a2ae4a2d854c8b73134426a85b88b9b31a42e68b370b3a279c90685cd0a522cda2e6c9e718d2287c07982c50dfe1c1c9a186af0aa6050c660826b1922170e9fb8cae8aa722842a945bb8b9a1d022dccd1b19a915c625e856b8a7a33022a9c16f013a1536a038b368a53516c55c40a38456348c186813b063a028a02ac4cd062e362402a86728147038c266831702fa224c15c92aa8087010c05144779eca015423b85d103d5148e07b8f091bf911de23b81e686e303dc07989d2818b031441c40a186e20ffc44a8693014114562d08f3c8a07006c3ea44afa88a019e55981d31661001e00e802f005600c43198635000a47fc257833300ce4d0400683c7000e0d142d89577011a0db41a78d050e1e4a1411d933505361ecc3ec83f125da4cf420886fc895f18ec2d693ab0405123e67e8d1288b7563c936444f89aa009217dcdd90049085608891c91b39084e088802482ff0bf42ed4025804a235c10a8ba504262d54536817f182a305c27e8d1b2196169416b8aed062a1e0216bc59725ed084e536821318320b5c576817f16823052109c2131826167c16b8aed059600940bf8c1511ae34442d285bb2b5a072c5368c1703ea13f411581570e52153410f8ec285af0bec60c8215174a05fc60a8a6d0ad60b5c036442f839a01b217dc215174a00941098c1311ae0bec19e8d1f1a210bee10a940717490096536802515da306c10a8ba502fe30540e982c30dfe1b4c38587c905f62d549358e7918310bee1978d34804b306c17d8c190426304c536817f182a15ac9de81cd00490bee10a8ba505f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5603885f500f600040bb80950d6a1d942cf80c1002600540f180270b92496497f861901a2192427a837f0916112c174828281a3167c2fa874f04da377c41740c1862a501c15c8765259d005604a81e10bea01ec00081770d6a009c2cf865f0ffe4d2400a92a7017f346c18240158c9a00042cf80130612185c19f8f0121ea46e400a91b31392072c031818b01a2104404690cf230a126c13e83c0812b01c40e68001004e025432f80bf0026185c2a389ab12ba0eec2fe80c1099a13d42398ec481830b949b740bf800202540138d1b0b6a151412585f911e2192427a84730c421efc3808d5500e102de7fb80a38006002204ac071009e02dc04a80a3173601ec000817700e2009c3e380bf018213d411a84248183013c03881cd000211cc31087bf0e02030416440bf8b3e17d4265815d09ea14bc0b5861a814702540388001039a009c05184cb09ea2e1423986210f7e1c041648cc7060a4f2c87a81232125028e2cf850501024bfc9418070812b17a4027807100f6009c05180b7012a000405f40c1937203dca4240bf8916109204ac07100f600040bb804f012a02dc2cf81bd0bea132c3a78cc702aa02fc2e4835d018102fe000953b02361f1a05bc0590fad0256027807b000205dc01380a3012a0c6c6bd40958c920254ab640a3800211cc1f984f4812b167c2fa909a812332142418c2281034ee4298407b9bd21b6a02ec2111c6901067c58f99041e390a015ced90552027447240278056009c2cf804109da349468f85c88083017499f81a3001a00aca038041004e02dc03d405d8bea00ac99f81a3001a1ad4a0384eb033a078402080270b3e1724a9d84f105ee481c28281e31bd2095c18481bf1b0a028c7cf850a808300ac3d084ed0082068ca0340418056009c99f859f09da068c00680412a7610542e440418b3e17d4a4692ff07fa184444f818103c60dfc24482db105d00ae0158b970082167c01587a10c020202015c02700ba13ac68f802b0082024499f809527ba0c248da409589a20244015804100ba197c01d8095017e13f40d081a51556086459441a1950e086458340bf80ba197c1e280910056010401d8c35076a0c248d8409597da2f7c5ea833b177d01760208601009e009c2cf85f50b921ecc27780948083010405f8027267e167c2fa84ef0b9213b43db81a109e200341134041817e13b40ce953b291a4bfc02e838f039a08dc05780c7005613c42e2928107fa4a142f4946d142a24041d282c300821c145438abd0e061eb205fc02709d6100468f83a0805713bc0388027012213442cf80bf005613b4063819d034208dc9f784f11bd2071ca9d80b70b91071e038928500024bfc2f4805d12020e94a3c85c523d2010497e8a7908f62a8a060c7d3109500ae2cf81bd0cbe13ac200802a817f009c009824f0b3e187401385f50c02172402787b3012b0c6c0e3402b9a3e16d406490cb0539009e05f84ed004e00ac865824a805702fc276825f0cbe005c014802b2b1207940fb402b84be009c2cf85c9017e00ac2764027817e13b412f80c10052197c1028027002e13441b4866303ca501ca3b809484bf02fc3d084ec8123097c05f84ed0f42097c05f84ed07f2169404895b52b11024612f80bf09da0fe4015c65f0c6613442cf85f5240e096c038802b2416023c0488965129224e4475829108420ed47b5841683ef030401482050056482c00b91ff00e2259449c886103ee23aa12fc5a507f202dc20482b7082a1edc03d8d2b09da197c127803b078a0c0415e407b89de17d43e5859f034213acabc825b04be1dd40f0948d06de17ac0968e3900f510562cf85f51a2213bc27887cb09da33ec12d9578856f0fe42fa859f08120adc06484f109de0684113c7d30e52089a204d33f0f6e003205bd33f00e210243da8de9016d1026038859f0bea102412d920688131024009861d0bea13bc3e5824f009e0c6a204c2b70002167c2fa84ef019213c43e981a10f4510062758d4e87f3169439c424f89d6093a1f9c4cb046b12dc11a86d516150b5e27e82d68777250c3a188fe873b007c448882712de24241fc89488147004c22482911006294453280a315550dbe03f920306dd0e2e1f5901086df0e2c29a4369a91a169468f8071007625bc4848949067624e21a6d349107d0bce261859c85df2c142d38b0285d72cfc1928ae4857b222c74f41bd837a4002145d05705164eaa05cc0b91452076c52542bba8122ad40e98b328537288c50c8fc5131d09e60098301095e3bac2048a7682934e640a4425d9bc61392129cfc70a863ed20bec17d1126253a119c1a30699004634c801083334acc00841818a0a14bc9cb8cf082eb28241da89de82bb17ac295845e8273244c9748cf100ba1e62072c3250c8102b69c787bf0e020aea050cd3f1b3e472a04fc8fd2b760602035c4e700d60a6c2a24095803e0254180801323662524177896e80f70c0401d86830802469203bc72d0dc61bd2039cbd10ace2f3a029c8570f2100f686e8168802b005486f40378d6204e200ac015269a3b1a00ac073025e24a480580df002a00dc9e58517078900de00a8073026a4574250915f025e402c49480df01a200dc85e809f00ee040c22a8cdb22ae00f407f882b00a63e440ae807a80ef067c0ac90bd22be037c06880731e6a455c25a803d27961fdc1f982f304ba) (q (ReplayFast.packedGroup 6 0xe408d8d6d25624f2c0638fa704723e1c171953b00c6059c04980951fb240cc185901c812b0dc440581531c6e15b42d3801681271de40a9809280c7018c049880b02a63b2c097858281273f7c81b830b203d018e2cf80630a86202c00480931c964b1c051898a80c7035c031880b13b60f4c72640638a7e1e9c80b83d306e100e601c8015000a48b42fa85e50bda177c41780570a0e468c2828d610a56142430e807b004e167c3e3806300120f240498e5f1c8a11a40548543012902a66568c9d07d63132051c211012b1ffc72640938b3e14441e980bb043a085c3ff8ff8812305544e8406380f614146b08063077e04bc08340638a2201ec002861d002a14ac9168507234617d42f285ed0bbe20bc02b87c700c604bc09283d313ae417410e80ba80c7167c03d80050a12141400a922d0a0e468c3e380630a8614fc03b81230ffe3a6a03bce7f2a7e39a2031c0050bbe005491685f50bca17b44178057244a141c8d185050b3e202c2668b211ae63e9c8f58f97018e54eca694039800a177c26b8015245a17d42f285ed105e015c9128507234614146b0852b0a120fd430e807b004e167c288806300721f1a031c057169e046c6b692b127963e9c1238f8705c654ec12a880b2092396c81a904d00c60c1a01ccb4f00ee00e410b821d0ffe445a01cc09107a600e40548576812343fc094909e80ef3a9c72d81231ced005e4c28991130e051c4c040158b3e17d4002853725fe14bc2ef84d70c56179484d80150b921694279922d071a13dc2f583c500f6005c9bd926b0aba039c33f81bd0d1e0a2c6638155279619ec3e386a113a2199200bc59f0bea001429b92ff0a5e177c26b862b0bca426c00a85c90b4a13cc916850909ee0f140e6807b004e005c35a826504ae1ffca79810300ee4964a9d82bf01220d2c35088710366204c1b189848123040c3fd812101b604bc40583710ada061a03bcf8713560b8400f87c6802f167c29b8cc7002d016625f802b9bae4a7c1c98024802f167c2fa80050a6e4bfc29785df09ae18ac2f2909b002a172428485ed0b3e1ffca7981e5002e26ac92c953b1f3900562ef85e50bd6096c1b08cc72af225a4a79811b0259001600a807b004e167c9a48077003e0014266804f03760c5c18c8d0f09ea0c240488efb21de00ac0948931211a14dc29780df00b234a2048c1bb0632167c4d3802b126214bc2838191124100ae2c588fd1e7e02d47d39544800b005404980d101e6005404989a700ee167c04884cb022e4a1c0138f9f241613d403d80050056392415686a8805701dc0498091004e167c7cf920b0996045c943800509ea005406881ad14a600ac15680a28057005404989a7004e02449ee80770b3e132c08b92871f3e482c00f807b0bea4bfc297803b0bca177c1da889b066238f40158f20800b00544d38027099613d403d859f000a0c8449883d907a61aa40949096800b0054068807b0b3e17d42888009000a294c0d68e7a800b001426580951fd23fbc3e983d31c2202ea04ac005016e000c1ec83d32071024600a809301a201ec01381031bc60254048848b1fe61cbc1f481ad02a24d5c52981b1280e02ba048c0910e3a04d40a88ff509363f2204ac0151bc6040c04980d1011a01ec0138e491cbe06b40d381ab0822294c04a8e5d07d202440a8849b1c8d02560818de31ca60a3c2cf85f509e6426c7a580e70fa602bc0a08e551ca20974727827f047e223437e40938b3e4d2400a80931bc6361404a409380f6167c9a480931d4e3bec1e38077002a17d42658f9f022e482c9438f1d1c7e02dc1e58f1500060c2205bc9df17fe06b404e8baf11362bda049c0770b3e4d2400a8027012602dc88380bf1f3e482c87f83d31846113c61c40bf8206378c7f840b7804e005403b859f2692024c0978135016e308c61c89df004a135422140b787b20f4c04a84cb1f3e13d490591c5055a40fa04ac1030916411a049c0770b3e4d2404990ef025e04a481583212119024e01380bf061101de0138093012a02fc04a80930b3e4d2403b80c1004e475400a80b703c2501c2d882ec816f02bc0158fae812b0c240494077812601ec0bb859f0bea025403d802700ee3cbc756801502ee167c2fa80d1035a294c0ae8e6102061eec265889b1c8613d405b802a82bb3ab4076815b0f8e054474b4077802a024c03b80c101e6034203bc093018201dc7fb8015004e040c3dd84cb09ea0ab497f886521fa0f145ff83cd220901de00a809300f605dc09a80c100ee132c2798103209d01de06881ad14a6167c2fa8d7b06b61f4c18a80d100c60234057814102ba2c1c6368c5b17fe08ac49d83ed00f201dc8be415d80c602340ae8cc5167630d41f2809d127601e403b8fa482bb0fac0cb8b2881a3288c50983eb13dd02de0498309002a02bc2cf9349073a009c19885df091614bc15680b6818301ec0bb859f0bea02562ae8308812701ec0bb859f269200540138f0121ea46cca99892f025e46dc81884f31262025406f853725fe14bc3298ce30126064204ac82b02061eec2658fa909ea24c490591ab11ee0ffc5ff401580f6167c2fa8071000205dc04a86b503c603041848f01002a0344818810301fe1d3c07082571095034609790f4802b01c404a859f0bea01ec00081770d6a03041849349002a4eb412d85c50e9e426c70d9347236d) (ReplayFast.packedGroup 6 0x4059801300e200840518a7909f617ec0568d070f7e1ef41c7952d115902ee7a480b5800a028a059ca7700da0734161923914d229d40008595277a526c53c800b14dd02be0028020815b00d49c740a3815e02b45ac80a324d62ea2051ca710166028c429832518c22bc421a80e8815b214c19780ad175202ec37f82c3039a02fc3868715061a089408e80b4817f02ec37f82c3039a02b45d48853065e181c16981f114e2074c57882b91b124acc06e40bb90a60cbc38582fa815b214c19786070146236c05686591ad6106405d8639017e1bfc380870b26861c9c16a82d323b6562c3908f0b031a06e413b82410af61a9a05fc0ad10a635ac9b28c07004a13544678c1c81770cbc30386d90da61a1c7a28f0a815b214c05987e10fce1c0438a86d90586476c39081cd1e8202b2059c85313b202cc5d480b7864a146a059c9d9015e214c05b82c30dfe1c2c059926b16b2181c19782d303e237a453881e70e3e0ae40798120816702bc05b82c30dfe4d0c4ec80b324ce11cc2a58c07052a0092059c85316b2138c112811d01662bc205bc9d9016a214c9358b59065e073408e8225061a1c5c91c8e1c815f214c61580c3006a4ef40e6807d10a630ac0618035277a0734057806d175102d6a598af0815f214c61585fb018600d431187c90db21efc38a93bd039a0c949a9872108b602b6112829f015d028e42980a317520c940568c2b018617ec01a8623277a4d4c93683cf039a089414f823d13b202be28a8af0815b214c0518ba9064a1e3c75085a106322fe4ab7861e814712dc0518315015a3f7431a80ea815b028c4298c2b018617ec01a8623277a02b43df81cd0e2a4f6408e40a390a62bc40518af1015e2d64059cc2910a60d44a5a8716815f127c2a58c06815b214c1978b59006a02b2051cc2b018600d4a5993bc813713f46ae409984123a6c7688131025639349e08e68812b0fac2ca814322fe042416281890e0a1bfc38386ad0ed24d0c35791ed09460c4c0b785cf084e10a4116822f013602642c384192591011e0ed84fb0b2e08ac161931929c21c1437f8047028a1ab49a18da3049216242c6830d019e05841ff82870826063c98f409384560b1414c85850dfd02460e6807c8103075c152890b0ced01ae1ca85990ae6075c88092cc8073131c18e8d6501da10b422c810902760e02011c45709121e52005c4d31ece139c0058f87285203240cd820a8017002c01184e70916349c9df81008017002c03584e7098a1784256882b07ed002e9a784e7098a01ac2f0860f0c2e12b4ad784e9001605cc15993bf07ee02040028038810317842748f671a3d00e601c84e70af2232c14682970b4207a413c406b80d6139c2a2820b03360ce203dcddb088900e6002843f0386131421f803880ef13ec3be405f9fca2e7427592ab00bd018e15a8f0280af096c2e4404f8c1e0abc45185f30c6614143b8804f00ae51641bf922505b60e1202bccc7250a10dc90580d328c1013e3b8860f055e228c2f986330b46244c9cb837f0706034a01cc4e7041600e40cd8f870916008a01cc14f15a5009e0ff8638802f040c1f44005800a13142cf8017004e4d2425683ab0a5a1b942788b49003247fc1f440278b3e00142628015004e013c309862b055e13c41a640278bea167c00a80050a7a0c5c03a804f1ede005ca9084f10fd9005e2168382802b167c002814d0bea14f418b8075098a139c7b38d0f02950016013859f000a00541fa8039255a020400b83af00ae018c265848909e9015e44f861100ae36ec973800c80c7167c0028039002a520c3ff80770bea0fd404080910126005c03d802700c6025405180af07a629cc6178c1f17f6085c1c540af9cbe11a472240a38a86094c7f181291c99025601283d31cb639342a180a880ef17d4002801507ea167c01c80810122520c912807b004e028c05780570ffe001400a859f00720204013807b07ea48942fa8091014602bc02b8093002e00941e99483012a150c29f807702463a6a057c0ed0c7a18fc00692b909b205ec1288a008123489408d8091033e0032051c01700f6009c232801701460ed404ac005002a167c01c808100ae520c95680951015028e00280150b3e00e40409483255a0dc404ac4cd1ae60792049c59f0072020400a800500f617d40bb80630ffa1f1c048d2252796101c30980b2802f167c01c8081002a001403d801702ee015c1e28063220a3c8c097904480af167c2fa889f07fa1844244837f105e0b6c09c40178b3e00e40408005255a00541fa85f5003e005c44f83fd0c2212241bf83830272489497382db001a158a00bc005002a01ec01383c500c61ff402b9225002e13d47b184cd17c20dc40488153101613f404a40178b3e0f1403d837d0bea426c01c85f50b3e001403d83c506fa018c3fe838300ae005491280930c5217c4a418081255a009c6b380a305b20b6c0f28f870d6a096c71b81551016054c08a85a71ed613f400b40a38b3e00e404085f5000a01ec1e2837d00c61ff402b8015012618a4a9483a4812701ec876812f1df1018e00a802712624eda02bc07b000a167c1e2837d007200543fe8e591fde40a41c1922500ae4f2cae040579fde17d430985f105ba570201cc01507ea001430e807b004e17d427b85e50bda177c28385090a0a14ac9168d61105e135c8d1922500ae))) (q (ReplayFast.packedGroup 6 0x18c400e8023062e012400485f3006225c49b4855d2b7e482c0be80e119c6041413980c4802f002431892670206005c9ab88fd2796047c1068023005a00640179225018e1924101928724160d9c0028a2b273a064c1ea891906e2026200bd34d002d000e1dc80030082017471982171f01017610e805c80b70844ad94023ab7613d2008c1c510d5002600e806300ea0074933802300b6002407680a70cfa004420d85e7089a4dec37880ab106a29245228095149d0046004934f07ce01d402d801109963d2c1bc40098046004404f802300ea03cc1f48ff3256600240018ed280b7008c03a801d24ce01fc09380f307fa293400a805b2611049e933801d002201d4011807f024e04440798fc2824f52849e5839110ea117203fd2670022007403a80232732140c41580ed07fa005403f8797024e2914514862f1499049e08881472b723d6a053c01110561ba403a4023802201d426580a7130e008c24a40a780ea132c05380ed0022499c4bd801d084202ae8e4889c814f1ff403ac01d24ce004403a80a7069649dc3af86d301d60b1204fd267013d029e075810313061a247e1809fa796047c1c88019015501d6031801c80230074008806388fa0052018d267062e13340a48b2125660fa2008c31700620044267814b0d35004600e926700c6004452382c50dfe3d8c385881d152d0046933831700620ff40a880ed0256029c03a84c9013e00442ea40a780c6499c1fe8a91003a1a240538317151a108409390a7099a0522095c12b21c1049e2a1853b0ef5018e00e840b00c5029e304860d1499018e00e9267148a29ec3068111083a48743b18de508d900c609383a30062499c00e80391abe0ff4053887b03ce018c83b80ed002a051c1148aae824f00c49338039213222b48c390c680734f2c515803881ff3764258870c814f00c4933801d062e03fc6af80a7021717cc35a40ffa9424e640a49443096e4fdc52340a783ce02e483b93cb00730064166403180623d940f3810b1bd20f9c1f4887b19c500c600e9267173a03fc13794070c62499c085831706be068c01884ed2566029c0a68039020a0fa207fc111021602e494690d9269e048c0f38fc32006044405c401d803a03fc5458a7d153e12fc07b8342822f12647bd40ff81fe133c00e83fd153a2a7c00a814f1ae61a6c5198a9b0aca369a07fc01d130a03cc0028a9b14fa130c2cc925681b7387c7bc401d87fa0072054c1d703a62c0204cce4b200604d47f0405b80fe480c85a401d804a016c2b6801d24ce01e404c80a903ea4d34076926701b6081c01693cb024d036e76881311d3502a607989ae81334d34012807900b600749338099020639742418b6f0c1607d408b8e4d0d4a0cbca164099804a016c2b69267013202a456581d305920014382942716f902a6265801d24ce2e0406d82c90e0a1a7c97780a881b7132c00e926703ae02a65be80db1e95026693386310996009403c805b03ea026405480bb028102a6012856d00f207d480d80050271016e00e815b09960574012801d02b60e241bb801d189a01ac652807910560f5402d80ff02c20c542d18b4d0d8a02a46d683c682c331345028757163a331c0e9809d1c650576940934f08c1056e5028e1d0e0e1b2c079802518ee120c02c8c4c82ab00146524153897e075c2cc8399058d007600e83fd189a00949a6814f00f2054c267869b00d632920a9c025189a31dc07b848307263974a0a8f168273075c09c4151841220da018c271066e099a00ec53902a2210400e91ff24ce00c4103814f004a0c5c2f981530d3614343e580dc82a700748ff84cf07aa00141d141518a7200940a7807f099a0c5c34d80491ae60f541d18d4b00c5053e18b92670c7a052c02481491b29052e31e804907cd051e08883b508fa0f1485093992081050618a8fdc81a7034c036413983a62c6a096c47f090e0092095d013024604bc8408ed111fa2332092d0651d4604947f64121872e148a08dc30f02b60b1208bc7530589045617e81fa822703e40eb82c90a4a10ac3834107a3fa1d0431c829f039a1b5c9ec826881d703dc08940df81e6278a06dc4890996179c3308cdf0aa24a0490f897081af00141bc85e1055d034619f8cf88183375406040438c6a010a060c59b0d7102ce25d80b2817f14143ba40b38b2a52da00ac0b3017e29e400a8020817f02cc2668025015a17cc05f80c1000a0ff453a8a6914e629042d3814705a229bc51680cf8c6a1ad2060c0ad0182009205fc0b3099a02b401280bf09a213d4060c48914d64fdc25f8a68817f02cc18b8a55064a0c6401286050cb61f84002870101463d8416140bb8c6a001c33a40b3815e29e405d8a5512fe02cc0688a6b125a02b205dc97f0176033c53540bb817e02b49338a4312fe387437f93430e0a1a7c00283fd014629cc27c94030836030405d8a2d0d720e3c33088ac817702bc53c80bb023a089427140c1800a028c2cc8a68817702bc05d897f015a29e40608a4305fa02dc52a40c1800a009406880d714e6073416186ff014613e4a01841b0a1a29ac21080c114de1984a1983a681af02b406083fc81a700140f340d192fe033e26080c3a7ee0092060ca6b017f122405640bb800a079c05688a314f225fc26b92a70c262954059d3d5148502b605681cd14d229dc00080ba815b29a453a859514ee) (q (ReplayFast.packedGroup 6 0x2ea03fc7a700fd00763048480803718b41e8801b250e0072067c155029a033c0998c76819f24b46268131019e32c40058c9d293648e49668a9c819f2dfc626813517a20c9c06787e10fc61f9c38086ef0db20b14a9e8d52819f04c409a8bd1028e03d43d5863918ee130c25d8a05193a17dc06740f5a6be35ac20c83270db21b4c343835506ae0b0c91580d5031603d20a3c005194a2c7409a8bd1153a051c04080790049051e0028ca50ae6009209ac155028e04d2099c0f702662a720a3c0250ae62a7209aca9d195a051c09a800308e6122463b802501ee1a140aa4147826a000c25b814703a6075c58e8ca5062a2d3431a84891361051e6d88154826b00146528135007600146528293005e1efc3c38035028d053601d86d1005e1efc3c38035153a075c0a3d2ef195904d60eb8a9c8267054c62641318b320552095c96b06c9049e3df802f0da1047e5d18005178a29642b981d7023d024e0238092823f2f1c0028db11789042e6f49140820b0b1444e86ff09a21c2c69b854481fb4db401740fb83ce01f2016c02d259103d601690a481c300b49da40d7805a193a063c02d2545031601686fc817f02ac0eb8014815738543df802e814f074ca7d40098156029c0049589026502ae326808f017e15940558009287e4a4c06240bf815602fc05380090a222f6c59281db03ce2a9c152912e817f193404780bf0157183c055862a814f002432680a6818b4bbc65f8b2721662aa205fc5730aca2a9a004c7a10a2207b47c388a3017e0bfc33c82d905be0cfc30786330be6002442c85b70ab5002630785f3019236940b18008817f1934a038003010e17cc319835b017e168484d40bf810e029e001808f287e4a4c05380ab89e23d42053c84d2972029c1ca8c56814f340ca5c8cbe813f000c67c40998906048204ac4890005023e05780868117000499d4089855e06dc4934087984a2ab40438cc90aea001465e81d71e923172043c08b010e02240478c8701ee328c20e8095017e168c0e68913071e01ea04acca3190e2ab459581d328320d8a047d2410115021e65e808b0c22021c1578c86811b07d42b6823103ae0882045c08b197a2ab40eb808b197a330c16187050d3e0b9c62e408b955a01e42cf8729155a330c2b68ca30bae4aea044c47d1945021e21c9419155a075c1b18ca280ff3b5479185491e6101d60eb8ccc80c733145118feb1965017e0058cd0809b00142de4047805a011a021c5990e8101061618fbd114900f6a3d8bae80632b74081402d9ab200b2017c035005d00b60168001005f04b4313402d805e00f4018802d1172122441d804310ce001402683fd117a0eb402094c32165013601e8031009900b6018803d005a022404384c101ea05bc35f875b1b2622ea01ec03d00860014440802d0112021c0d680f302d21afc91c9255059100f6002803d03b6074c428405da4ca1c8201ec02d0112021c0d680f3007900b60168043000a1472021c043005a017402f8063102212e44044063897a1304488405f805e017425b848909ea1344021802f005a022404687e91a821c6c07686cf19be106c25380f3102101760178043005a0224046805d0996122427a84d119da1dcc25180631021017602e8d3b0d790176021802d0112021c02f805d1022344c488405f805a00c404480870ff2344c45c405d805a0224043805d035a05b202ec80901ee34c423c880c809b23140188595116d010e0168043009a002c414404d805e01346a28456809b002c0218089010e248c24787e8808700c4044808b008623146ad8717247200144a992cd10b5010e3f48043011a022c38c871b0d5a1abc6b1858f075a00bc3088089010e344c02682af12290136044808b0b460132021c02d0112023404588210086168438c86ad1ac6163c40a83ad009b4ba40e69318808700b401880890116356c3fc402d80860134375869d000a00b2026c043009a223c01888c7010e00144ab888710bd01360218907008624dc02187e90e2e1d6c026891f247623a2026c0430fd21c6c367804d128e18d40ac829106e901360218089011a24dc21084a50976241a021c4cd008635cc67795710c6a34b42d895728087013402e84cd0086017c044808d10f21fa46a0871b01da1b3c22b887d2392346202fc08901164c640ed81d3000a2142026c48900ba010e044808b10e64c640e98846806300bc001848900be00c418b84cd0332010c439804d2a4a1bc425f886e80870234045810b0c6a33bc1a383c726e6010a018c02f00ea017c001847300fe0c54018808e80ff022404387f100fe21e2018c5f3097e1bc429e8089010e03dc6988059102200c43af408f8112021c40088f300ff27ac6894075805e000c244880900c703cc6a0405f8006122402e805f000a245202fc0890116076c98c405d81ee3502026c08b19de4bac1a34041810e022c18840318d86344a017c96d000a255c6b18ced0f4900b64ab8d6312d900a6217832d0025008e19a8302803b4f141384017a86207aa004c029011e0d0402685f08007000c00b84cb01ad000e00b84cb0be60c5c5ce803101fa000c01f817d255602c41918725280d000e00b803101fa000c137805e8007001418b85f30c62005c2658b9d033a00c407d927d2b7e0d9c0b880fd02ba002493384ed0466460414b88ed0005005e00b84cd24ce) (ReplayFast.packedGroup 6 0xbc2d587bf0f920c7438087150db25642027c06b022a013a038c11500d6004c0358071058201ac0388035022a00145ec812d03b22a92038c121012202b418c806b005e1efc38a8701022a0b0c0e6807117b2133404b4121812202b418c812100d600bc3df8787006a373c1c7859309f61c5438087bd0bf60244335952d096e025c09140ad80d600140568b228243001465c812100d60244007802f0f7e1e1c62c8cbf05ce0052090c00500d600bc3df8cb902423162091c11500d6047c44b8bb682430bd464140ad805e1efc3c380350a2250fc97780ac822b0014035806f010e024418b84cd022a00049c787bf280e0c742584115873e01aa085c3950029032e2b9945281871bfc8f291c91ad502c61cb801481471f2436c87bf0e2a3c2c39080cb2a55024600a8091014602c407980c317be06b4650847d121d030e058883d090e44ea058c9870146284c41e84870c4a1efc3808005259a2832051c0c3014602c40618a0108fa04541e28a0f076a15944c3807903ae042c791411581620ff2061c0c301220222061c10301e602c4002811500f2030c1fe848318fe32044bb8c3c822b001408180f301622a345528483072e0e8c81d40c3a69a3972058c09108e6122405880c3035a047c52e8105816a03760028bd881871224239898713ea02d405140b18912030c03c80b0818712240818823269a3922056cb27058232e2048c0ad00d601bc043808b8bf6024404540ada4d602b2058c4b315324fdc546406b955600140358cba815b00140568119170e000414040ad800a02b465d80ad155601ae00a806b18b502b60018489002a11cc0568a0118e6001435b8397193502b60568003002a11cc05840b583ae0482058c005016102b60018489002a11cc4fa8b7104a2044470e8707015a2a32058c0f7083a4d949fb870707f61b2c47340af800a31fa056c6b30dbd028e0028a0c809f0b2c009403d877a0a12012d34d0146013c2fa85f70746005401e8024814717cc2fb848a809f17cc2fb804f091633fa027c5f30bee361201ec3db07ae383a012ce0907b23882010c1d50865005601e80ad0be600540018489004a0084266855d062e02c42ee8199022a0ac40a482ab0222048c5ab8e8716a5008600a803d000612241b882c50e0e1b2c01080250dfe1c2c40e926b007a00942448b531b2626a200ac04f015e005401080250c0a02b405180be815f013c01e8611002a028c16187070d960abc0128ba324ee12fc5d040a3815a07340eb92e90145013e05a8bab009e302406180b5097e2fea027c021007a02d424484cb009e184c0128b5b064e0852027c2af0079008605a80af009e02b401e8181007a184401080a3002a037401e404f816a013c057c0af1865013e0128015009e028c010803d0c26037615784e101ee054c600404f807a184c05692e912260ff40e682af071e11cc0278c0f01ee107403d404f8016013a05fc39b27c6195a05ac0050146005405a8435123502d600a80b50c6e3a32056c6470c8a18ec01e80ad01ba1444010810515f202fc2be8c3704320052082c0bf020a2e8408280dd15d2076caae8bfc820b041400a85911235041625f80dd0d9a02fc08280890079041605f8aeb023e557460540bf8c8e00f431d86451fba191c322863b007a02b40828af5026214440108105017e2d7461b8f7b0c0e1bfc385821305a904c62888021020a02fc5ae832f186d041605f86450c76164401e80050282028c36680a309f60b0ca7082f90dfe1bb438b879f0e1604145628b510456368c23a859c820b028c27d8021020a08ac1a88da30b1a0ffc242410595f20cbc17d40dd8c8e00f431d86451fb902fe935803c815b519c051403d807a001405180bf0da1025e19284a8807b0014051803d184601345ff84bb01b900f60828af7000a028c0ed859b0e820b0c38087270dfe4d0c0108c390262025c01e80ac812f041457b88eb012e10b42748c3511ea058618e9580826300144ef810515ee028ca2684c317fd04165ff85a10c6a04c4264831903760414051859901b904c65ff89df098630d4002859500420d4c31c8c39181a07fc1358bae81bb03743a041058e9e025a06ec1d7015900460a68c8d122e2a3c08285f30c661ad40f38011023e2c3c10c8c8a802317cc31984cd0266002c0bf8317026200440248d4f01b90416099814d191a002c63f8161023e000c23981031eea31d421081630066079c0828ffd05fa2dca0b1c0030be618cc2d08315213505864fb800b18fe3dd40d6917e82b7001463a415586e62f8a0a6c151028e00bc3df814d067e19e40028319076e03220a6c155006a1e1c002800b165e19aca7c941f029a4bba0aac0050016137c33585b31216073a06bc50109fe077c06b4151828e053e03e80ab839a02aa0a6c5b3097e12e40ed8afe826705443078617028e00140998b93029e075c52841338c66174c35a860f0c2e051c0058615007600140999423029a500c37f924b1432171c14d41518c1e185c0a3861500760014099800b284612bc434814f8c1e185c0a3800b29da05341b18b82829b0014005860f0c2e18540a6803b28462de464688d11529053630b814780de004a09ac0d5005904ce27c84fd199903d68fd8ccc80df001407a403f862e01bc01f41319bd60cf457780e281eb0e7c18a83b71c2e501a05dc1fb271a)))) (q (q (ReplayFast.packedGroup 6 0x184368802f0f8223740528b0905de0392035cdcf16690186368802f0f82144459780a30a222cbc0a6800f0da200d4030806a8147526c0a040838e02144416192cd0146205c0418061001e2ce2041c817010619aa052c12715ae254436880350fde0bd408f800f00c22b82050c51101f502762cc83de81072c2425f8b1680cf002401787c1293603f42d984b91f7e29ea02fc393002900fe01f863b062e0ae413892b3007e18ec18b82b904d24ebc1a7836d059e0ccc9ad81b5267a4d8c35d83c2807f37a40fd95750c7a18d411d8317069e00fc1af92e7088e043412c836d010626949b1933d06920fc499f80c508220f1a02ac005099a0c5c024805500be019c17e809d04c202ec3c8409d862e13340338095004a0e8c024809d06da05dc1bd82cf043622b204ec4cd0261019e26683170092015402f8deb060a0ae401180e280bf133446a81fb04c2029200ec01d01ce286402f8c8d01f213042de925680bf00745f28067001209ac02f8b3080cf286407985bd097a495a02fca1901e60b1491c82f318c5007600e80cf001232a4210874d022a333200ec05f143203cc00e8be5035a002c2de886d0011017e02f800902b2193403380f501b9019e02f800919521084598801d17ca256466680a11726343c2688114803b00745988ccd1d2232a424e809d14322acca2d80670dfe00ec9a181610b55027600e810480cf182427e8b3112aa2acc033945b02ae0b5c05387050dfe0a8415385a9027a050c0a286ad0ca20384126858d08464f8404e83ee803b15fc5c980c312b233346548bc9007613f42658c8d0266007408e86ff1aa9047608e82250246106ca678717032a0c3208ad1fb18c5033e0678cd080bf017c08a80cf17c904561a780e6813f056404f40f5943223846318ca9084212343a680f481cf2f940ac8115013e039a08ac11517c9039e53084cd0262015499f92b3078d03766688c8d00be04cc31980e717ca02d431980dd0b2200240a584d1026d052e2da8544826f0c5c2669509027607ca073ccd1191a017c00484b9069e04dc07380c119a104de31980b5166235d46664115999a2cc4115823702760452082c317020a059400581f8822b12bc98c40e79d22318c25f8be5063e2e4c30b831d0aaa16942d58ccd093a17bc01d40cf95660d3c3ae8c61166218d405a851b1431027e14880858b42045202ec05d2b15007e00f86790c1e3d8c27893f50b8a00147a88e031b4a021200fc60f1ec613c400f94f31bd60cc200fc8a31ec613c49fa860f0a8a13cc00f86330b821e44073831a81233ae411e8ede803f3d8c04f8de9000a122404f84f30c66024406783a3003d033e18c86f8803f13c42448015003e3dd406785651ea2202a067c4890206183c278854511464d5c3e3401f8912040c04f84f1026e005400f8e61207a0f34822401f89e2183c2a2801f02c6033a09bd3f5078a4e5c905854f0e62143204fcf63013e13c42e293f481a31684047409f81a24824001809f0a1e183c277854503060bfa04fc09f01a3143c307816309e21514067c18329e5030631980b4813f143c27a84eb0192000c30780d080e703040028bcf00e604dc30883fd17a60abc2398015013e14cc08f40c1800a2f3c09b84b7176a130c25f84bb1386047c004842d08ae18d4244845901da02d41fe838f15b6033c0ed80c0826f2f540028bcf002600045e9802f0f7e1e1c09b92ee80e701cc52d409f91f20052039cbcf03ae033c03988bf17a901ce5e7809f023e01cc07687fc80e72f3c03981d7019e2ed42cc881a813f075c04f41418016002209bc1d714b500960128476826300944e04123804a0722090c0250a790456012885c820b009419140e7804a039a06ec0250ab9030e0129562816b009435a40af804a1c4a056c0251b0102960129214813300943e54091804a0992047c0250c9502360238298810f4ffc019406b8fde2c0a032c00500c9013e36480a480130014043800917b200240438a5d0012021c00a807900d62d1402782ff011a227c5ed4087809e0244266831700d6000c0a48489033200540438b71151a31cc03c81111cfa15cc0574087809e000c0438473002a12fc1c994a2810f013c001847300d612245b28c3d189203dc088921d0d62021c09b406b809e49ac0354087924a0052035c00914ba005403c806b17b6013c04884cd010e12240ae8bcd08fa0ed41e28f1e810f002452e8015023e120c082406b801203740048015009e0ff452e8473016a022408f400980d6023c04381db0012005404c955d1905027e04c8014811f013c04884cd010e076c2cd80090912023c496804f09120ff4048809f1712178427c8cdf218e03b41c78dfa811f030c7bd4087800a021c59181e7002a28d403c943f009e2c649a680b51d7e12245864087809e02442668005069e0c64035801500923f740448177074615cc1bd8397151900260278087001201aa038c325020d01ae0028c9b004a013c048806b164632e462a8595063201c424486b5002a11f40a5407198fe16cc336406b800a2a9410c8cb8809f01c40438005009e01ac49e8581170d01ae0568071011e01ac2fe85690c461efc3c382e70122021c0a688e10fde2bfa056c09100e2021c035814d11c2023c056856f001e1fbc59240ad809e0244038808700d605344708005022a2f645c38b23196e) (q (ReplayFast.packedGroup 6 0x39c071831d0336008c66c80c911fa0a5c3dc88ad137a02cc092812f0121039e07684cb0036039c590831702f6271434585e70fba02640cd80e281cf03cc04a801b0156039c0028001008e004a099c00b0cd2048c35184050149048e00587408243075c000406580ca0254044401587ba005208cc3b10029043e1d9801482030f3400a40ff87a6005203cc079002903762b68014818b15cc00a40bd87960052056c3d9002901462418014807711f400a4031876a0052004c4c50011005e31a800880230044647400b823218d4087842d0076002c05680bd0986371425b803102020144940801501e601f40008017280100c60188118801702f4261800b021e046406e88b50a5102f606280bc8197538400940c5823218d408780a70156001400081d5017618dc00a8395019500ee002803b0002002c06285a70025031600a803b0016180c062863701fe034c067852103aa01f207fc0150076002c30184c305ce048c4b140c5818a00ea005c1190016020c261809a818b046431a810f0c6e0014053800109863a3403e40c19c96085c7fc40b3945203fc5194093818a007c0028001002613ec059800b0012030406980cf012610840ed84fb01ba183494c40c58c6602d4005801f023202cc05d80050002004c2c9879a8167007c00980c50016002400f8005000200541ca811d1a061e3436080b2818b002c004801f00260fac25d80050002005406283950eee39d2062c03b000a00044818014814f04141ba40a583b6034a036c0a30136054c04b406183ae01aa00dc5a1062a015415c801b2a1d012e0eb80a28027001406280010096004c03080a700da16640528133020a1684192938502420022099c061014e004c03684c303fe26b2042c085001104b66d08000803b1f3c31c93430da612a2000c0010039049e00082ea824700040ba403b800200ea08ec001095d036600080d88233000450a41158002201a087c0011d3104360008e90820b000414840fd80021a5207dc0012a9d03d600090f681cf000441240e580022232070c001188903760008b6a81a7000458340cf80023142062c00118d9030e0008bbe8183000448240bd8002263a05dc00113dd02ae00089a2814f00045f640a5800232ca051c001158102860008b14813f0004572409d80022cfa04dc00118e1025e0008c98811700044e640838002289a03ec001150d01d60008b1e80df0004550406d8002335a035c00114c9019e0008a9480c700044fe40618002012c030800900aa288c0798143032a0422026c00100990186000806100c627e45118c95000a16f49e940638002027c025406184d6012e0008b3b000a00740ed82c30e0a1a7c55e8c6d11620052009c005002500d62b280148027000400e8abd00ea0134000800b0012004c51182c302861c1437f93450d3e1da4031831d03821344454803a805f00042de4013800a00040608b3b003a076c16186d30016002463684bb1359003e6328b0108822ee2000c00500d6004c0178001025a003c65585ff0c421efc50d8ccf1fa23192017c08b0027012c007806b002601b401a806f063200bc3df87150e0213340308201012e0552030c00f00d6002401787bd23ca1efc38a87c10cd6526c0338bb900c23192037c00f001200bc3e486d90f7a47943df870100fa01bc231947b163501b6007803500d618d405a806d062e01f4009802f0f7e1334597866b005e1ef48f287bf0e2a1c0430e806f25b2134427a8061091501f66678b3304322f9a036c635016a004c01787bf0e2a1c04266806b006a003c1cf806f00da025c037c00f0ce1004e035861d021e004a036cccf04322cca035c06f000a05340a888e1028e00bc3e08001006a002c0968009165e526c0078bb903b22c0201ac00500d6003c4c48035005e1efc5408fd1156101ae01a800f000a01ac52f800f005e1efc3ce8715156201b418c8a3704565604a95831d156a421c00585ab0b4a0024557809b150101b60078ab1099a00bc3df87150e021f045408595293600240058097156901ae002804b80aa0e7a01ac03503fa004a01ac0d30025003e03586d1005e1f04025800f085a00d2007c00f0da100d646e8008801f003c0769273005d003e041804b001e04b4055807d099e0c64036802f0f7e1c543808787006a01ac2cc8431071e373c05e85cb03ae298c67484bb0012002c04b8abe8107020c035406d815601b2035c06b0142027462985ff10622a22050c14f0231027600788e1009501ae32680a100024e3c3df87010f0e012c0078dcf25de0e3c0e6807d016a179c9b3843080971b440358035005e1efc3c3804b039a4bbc6218083806a3d22035c035005e1efc3c3804b039a4bbc035814d001e02740518319099a020a051c035005e1efc3c381cd013a4bbc38084928097003c03e806b0c3a02d418481fb009647fa050cc6f1a2e2a12042c3190109020e01787bf0e2a1c045de809718dd01ae036800f062a168401787bf0f0e00d428881cd25de01ac62185990242019a035c1cd005e1efc07b855e801f0f840074061ab164b6409d84d1092200a666d8008801f028409386d1006a00bc3de8061001e00a40358787002a07bc6e7808280d725445738ae3023e19ac2fd8848801f049c3c386d1006a003c2888b2f00c200a403580a3001219ac052810b16122c141228b028147) (ReplayFast.packedGroup 6 0x8c89f402d8052002408180071c96008c7604003800200240018473007e1adc48c40098002001c01b82fd00520c5c02a84cd0292012403c80050746079c0048e7301be02e408881388013000401b8055000a079c003807900120c5c266804905fa052402f80b101522d9c62581111ccd00260008055000a00fc01b81e700520e8c18b84cd00920bf40a4800d000e01e40168e4b26d2482a003c001006e0014003800915020c5c17e80290036133401c8049074622b40f38a2f03b6037a004c007005229ec1a593f714f9001e000800701ee000c2398dcd00b1001e0148a93000200a401b8005151e024c54b82fd148e000c0038473001a2a2c456923329ce00240988a30807f00a40434037804200dc014800d020602ca01bc31706d64d340fd84cd013100be02d80c0804703140028f74800f4d340bb8023007e001c1be80bd06f6271446140238052040c002802900460a3a003c0010bca18ec935863d0bba135c9cb852f075e001c31f803f0092079c20183e31c1a4e3437b402d8d8e037c05680bd1d7500a604a8000804f03dc90e80368043227c000401d87fa0002009c593150900060028000801701e411140018026024c00580270002036400ac0c51f89002e026800b012600b400a809b003a12ec3a080e900c5007604980150042002c0ac802d002e029c04e8c6101450056010800b02b200b400a80cf003a12ec00b80a700ea3184037401d819e00b4000804301d201d200ac00b02b20074302803b002a00a426a82f108d500a60008021002e010405380a4802b0084005802d00ba00ec00e800102164e14017804103b60394014813b2b161c5400a40298c0a00a403384d10fc21f8c3f387010de61b64162953d08e1010602093448017002c049802d0002012c041809b0b3201b2025c00b005a000405b8061017616840828599020d010617c813b0fc6019a00ac60500760c94393873d0fc23c2c00a86590cb603540d480c504f6136c063402d804e00b4035402f8c0a02d400b8dcb002500b601380c30002042c2cc802e803b024c0258021003a01a40168431071e000404d859901260004051802f82420314a29402d81260084025802d003a056400080ed058a48e404d88dd0081007600e802d004e012c0178073018601f403b8016805f012c016802102b20104192801d009600b418c8001011618ec009802f00e213ec25d80cf0c0a10846c3408b809600b403ec02102b2029a034c04b00fa00b200ec02d009600840ac8001003a1354020401d863200842678159004e01cc067859900d2007203ec02102b2179c05340778842038a034c4bb0083005c053402d80ee024c04d8001005a076c16187050d5a0514034801301ea13eca708db1011a3ecc0208da30a7e098a03bc001005a076c16186ff23ca008403b802d0002076c2cd807d0216009c061407d804e514c062806a80ef0c9496a8c61027601bc033c6050cb6134426a8028805b009c04980010042049c04f8075013a01743028069021e0464033865b0cb2134426a84dd04f600a409d92d51c8204240e881dd01aa00b202ecceb00ba134426a813b0051019e3f087e70e021c5436c82c3058a0c341878f0b03a201140778275030a04d2025c02700160004025808b018616643cd404b80ce024c2d0800b0002012c04180bb020a1664038404b8016024c00080b701361664025874080db18e436b86672472046c3aa406780c20434013800100ce01b404f83290656009c00586390db202ac069809f0246042c1ac81d701a6002c034840d0266103c32a406d821a002c096404383b6010a033c10d0016000403180770126026c085800080c7024c04e81db00010186030800b289a0002030c10d004e027c06987890155009e00d8061000a000400680d3002604740134061800a0034009811d000a000427d859b2876388c085807c804f042ca1d402180260014010801b023a0004006811528750076192801c80430184049804d0042025c03180a10122002c01340638126008404b806101f6019a010c021009a4d94369800500021eac31c800b0972005c05a80cb01a5018608f8061097e030a030c04d0c721b4c002800100c20b0a010c021009a018c07e80c880c70084031809f023e013403640638042047c02680630da61eac0614063a8b601aa010c0930042018c04b83250122019c05040918126025c192804d01d2038425d808480cf3184033406380420134031806d816a005c25c94b080c70e3c031800500020e6407b801301a6024caae806c80c70734a43811c80430084031800500020e64002811d0016040402687da8043018c033800500420002031c00b012601340488097004f009c031409181261684005804d0192024407c8325020a041a010c0e10142047c0108062805b03bc016410181c203e405d40918122025a03bc077002503fe8cd81012339039e70986fe8197076c06540e3a3f6004a06fd0d51d7204a483a407d818a01f2015c4bf00a200aa064c00b24ad02ce81880b3204e480c81480ff2502394a059c0bd078a40a2048c0f90105003600d800d01ce03ac0028f75018a0a240f38f75074644fc058810b01bd008e0758f75018a05da006c4cd01da0c5c0bd805516424aac44480190046026495c800c804713340768b2100aa1a644e2868f000a024c18b817b1bd6))) (q (ReplayFast.packedGroup 6 0x2c0138019002200bc01982a5027d004600c800700120c6404284cd016a4d34012803b02ee0b3c26a821b19d5002e00480070016031403c8081002a005c9a681770169002e014800b0022021425d80388023006caae80108017164c005866724720104162804701d20042000c009000200ac0108007003e075c06280790102008c01687410b3200d2016c085000212ec01a402b805602c4003800100a203dc0168085058a503c38287070c6e1a7c36584450b9e090c293402d81ee0144066402b800e014407b8031000203dc557807903ce2cb40e982c9005a1c1c9a7803d0d963ae4015803e8037006c9ff4033803600ca012c01b0049010600d808a807f006c62f403d8036488a01dc01b18e900e600d8a7a806b006c620402f80362c3a014c01b1525009e00d8c8a8047006c58840218036322200fc01b1521006600d8a8e802f006c5894011803628c2007c01b192d003600d80108017006c42140078036002c1d180090206003c00380b10036001c07c800c801f006c00583a30036003c4f180410216031403c934d1e35003e00d8103003602c407b903d018a1d1c1a594b08017006c02182a3001600644f4400b8036040c7ba80430016006c0818f7507460024006c1ad1fd9002e0048051035a008c0134009803601a4028801b001201a4058800b00ea00340308063018a044a006c01b001201a40438153003d002e00d80690162003400d8069097e1664005400d803601a407b806729ce012c00d8069010a01840eb87848017006ca5880688013006c036806901ee017425f83428003006c004800b000201a400680050126012407b8603016a006c034801700da107c16284fd0f05003600d800100d20034004800500b203e408180dd0036003c1d1903c8003006c002809300420034005800900523dd450d8001064a039c1624029816a03749a6817680430034010803f003605640038079004d00360058009001a00dc002802f149601cc01f80f7005203dc018c0cd010900be002884f00d6000411d935f24b61f84380924b058a262402280f1010a035c20f80308017006c004802f006e024c0028b330022012415d80f7054a0b2438286e101ba002a017c0090c060004017803500720014192806a806b00d401783250002180c01cc659243a1f8201ac0050012013400082d700d9003600d8009001900be01a801b001200140194009803600bc03480090c06000401c81d70cad00e600d802f0012010453d803527fe02142d78a92806b006c03480010c06195a004c02f0012006c0498a968013006c0498009188d00be01080f7007e00e431b803501623de43c686cb005d00e607b80b100a2503a018c00129ba53c2017c0b1088a00bca07402980d637e44c44027835a009a011c0ad1fed006602f8051294500262cc8e8c8003169c30185a5006200ec004831d000a2ac428d898d0032155c04180bf25aa057c24b863b0276000200cc31d0a3626340028ab10b420c642e48a85053e16641aa80710e4e12dc25840098b4a169c0188009007600640028ab100460a7c192851b07361c84095898d0aae1b641d783190b4236fc0478a85096e26b2011c5a50b4e00c4004803b0032001455885c9092e18ec2d080390aae0c9489e8541222500660028ab1004600a400c85c9092e4d3431d85a10072155c19295671d6e04a483940198a72001455884f9007a0a7c3018539064a1c840bc87272a16006201dc0790b4a00c40048539269a03741e2807f00460c947874039800a079c2d0805701a100c601885a700a900c601d803101ba14e403c83c5269a3c8a017c637087a10ec06d82c4803302bc00c402985c60062011c2df003100860398008803f016c04686b68013002400cc029000a008c9e58f65003200841c38767041a0f14049880f003e01f40108005234a00bc03281ae80474d34011402f81fe3bd2011c04f004600bc04984f100a600e404480790b164244737936908d2482c77c4039812600e477a919b015a4692029c58b1262008a027c0530126013a029c0930071003e03480b100be0172001c003001d013e001804e8003014c000408d80061582045c0031025022600187f4810f000c4644083800625a203ec00323c101de743800080eb000c2df40738c260002037c611000101b60018be280d7000c52f40698006047a033c0031779018e00189be80c3000c52b405d80062ee202dc00312f9016600189c680ab000c531404d80062b7a025c00315ad01260018be68087001c4fb4041800e260a01fc4730c56000201dc00300e500e60018344806f024c00f402f89120002014c4070001008e3188000803f006c54b8005156a2a2425f85992961006e00180890001002600182fe800f000c08f800701262a5c0758df8800f000c08f81ad0002001400f80090046006c0038e368047000c08f80111eea43ea00dc1d7007601e492682c8801300242618c3a801300240ad400d800a2a3a004ca8b03ae03cc6a487da800f000c08f8f0b04621c9a001c01b000a001c0018009007e017c05440098006079c01480090206001c0068023015a00b69a68e4a801b079c014800902060034802400383ce00a40048103000600e494083a9005a40147ba81170c8500b6000802d006e00a40048103000e0bf4011802f043e16b47fd40398052002408180071ffe) (q (ReplayFast.packedGroup 2 0x240588001003a11cc003800b010a11443af86d3259a1d6c20f84b90cce2534009400b8012000400e8473001603dc0ed80b125c650ec03d80c5083a2a7a005c001003a11cc00480b1001612fc07b82c50e0e1b2c222841d15f9002e000801d08e6002405894a28013024c004800d006e005400740098012) (ReplayFast.packedGroup 1 0xa0024049800b0002000c25f8b2f2961000e0018a8080030004004806f000e021407b80768017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39954 : (runProg 6 (evenMask 217) (s39954,get4 s39954 0) p39954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4079 u102 102),Z7089,(R u1 Z3 1)⟩,⟨Z961,(R Z5021 u107 107),Z961,Z961⟩,⟨Z1933,(R (R Z5662 u100 100) u102 102),Z1933,Z1933⟩,⟨(R u57 Z3022 57),(R Z6596 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4231,Z7223,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5142 u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z5763,Z2256,Z2256⟩,⟨Z3331,(R Z6764 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4539 u102 102) u117 117),(R Z7470 u80 80),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5262 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2522 57),Z6016,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R (R Z6846 u28 28) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4910 u84 84) u102 102),(R Z7646 u28 28),(R Z704 u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z6296 u80 80),Z2731,Z2731⟩,⟨Z3763,Z6946,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4107 u117 117),Z7124,(R u65 Z25 65)⟩,⟨(R Z994 u28 28),Z5050,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5683 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6694 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z269,(R Z4334 u107 107),Z7274,Z269⟩,⟨Z1183,(R (R Z5163 u84 84) u107 107),Z1183,Z1183⟩,⟨(R Z2318 u61 61),(R Z5794 u107 107),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,(R Z6784 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),Z4584,Z7508,(R Z545 u107 107)⟩,⟨(R u29 Z1555 29),(R Z5284 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2581 u58 58),Z6070,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3611,Z6866,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R Z4933 u117 117),(R Z7737 u28 28),(R u71 Z749 71)⟩,⟨Z1758,(R (R Z5587 u100 100) u102 102),Z1758,Z1758⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6360,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3806,(R Z6980 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4144 u84 84) u100 100),Z7154,(R u1 Z41 1)⟩,⟨Z1080,(R Z5089 u84 84),Z1080,Z1080⟩,⟨(R Z2157 u58 58),(R Z5712 u102 102),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3204 126),Z6727,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4451,Z7325,(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5192 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2367 62),Z5830,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3456,(R Z6804 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z606,Z4631,Z7548,Z606⟩,⟨Z1598,(R Z5431 u100 100),Z1598,Z1598⟩,⟨Z2620,Z6160,Z2620,Z2620⟩,⟨Z3658,(R Z6891 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),Z4981,(R Z7780 u116 116),(R u65 Z847 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5607 u102 102),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6444 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3860,Z7047,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4184 u84 84),(R Z7191 u80 80),Z88⟩,⟨Z1118,(R Z5122 u84 84),Z1118,Z1118⟩,⟨Z2188,(R (R Z5739 u102 102) u117 117),Z2188,Z2188⟩,⟨Z3255,(R Z6746 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z418 65),(R Z4492 u100 100),(R Z7419 u80 80),(R u65 Z418 65)⟩,⟨Z1373,Z5242,Z1373,Z1373⟩,⟨(R Z2425 u48 48),Z5964,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3512,Z6822,Z3512,Z3512⟩⟩,⟨⟨Z657,Z4701,(R (R Z7595 u28 28) u116 116),Z657⟩,⟨Z1643,(R Z5453 u100 100),Z1643,Z1643⟩,⟨Z2665,Z6224,Z2665,Z2665⟩,⟨Z3716,Z6920,Z3716,Z3716⟩⟩,⟨⟨Z897,(R Z5001 u100 100),Z897,Z897⟩,⟨(R Z1844 u40 40),Z5631,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3882,(R Z7068 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4083,Z7096,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5027 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1948 u40 40),(R Z5667 u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3032 57),Z6614,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),Z7244,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5147 u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2280 112),Z5774,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,Z6768,Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4548 u102 102),(R (R Z7484 u80 80) u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5267 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z6028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z6850,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4915 u84 84),(R Z7658 u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2741 u61 61),(R (R Z6310 u28 28) u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3778,Z6955,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4119,(R Z7130 u28 28),(R u65 Z29 65)⟩,⟨(R u29 Z1025 29),(R Z5058 u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u57 Z2102 57),(R (R Z5694 u100 100) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3107,(R Z6712 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z294 u72 72),Z4352,(R Z7294 u80 80),(R Z294 u72 72)⟩,⟨Z1199,(R (R Z5168 u84 84) u117 117),Z1199,Z1199⟩,⟨Z2325,(R Z5805 u107 107),Z2325,Z2325⟩,⟨Z3425,(R Z6789 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z551 12),(R Z4592 u107 107),Z7515,(R u12 Z551 12)⟩,⟨Z1562,Z5290,Z1562,Z1562⟩,⟨(R Z2586 u58 58),Z6104,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3616,(R Z6872 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z764 12),(R Z4954 u100 100),(R Z7744 u28 28),(R u12 Z764 12)⟩,⟨(R Z1762 u100 100),(R Z5592 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2837,Z6380,Z2837,Z2837⟩,⟨Z3824,(R (R Z6999 u28 28) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4154 u84 84) u107 107),Z7160,(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R Z5094 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u58 58),(R (R Z5717 u102 102) u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3209 126),(R Z6733 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4464,(R Z7355 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5212,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z5837,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z6809,Z3471,Z3471⟩⟩,⟨⟨Z626,Z4644,Z7572,Z626⟩,⟨(R Z1603 u93 93),Z5438,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2632,Z6180,Z2632,Z2632⟩,⟨Z3670,Z6897,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),Z4986,(R Z7801 u116 116),(R u65 Z854 65)⟩,⟨Z1820,Z5615,Z1820,Z1820⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6460,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3864,(R Z7053 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4206 u100 100),(R Z7198 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1124,Z1124⟩,⟨Z2207,(R Z5745 u102 102),Z2207,Z2207⟩,⟨(R Z3260 u128 128),Z6751,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4507 u100 100),(R (R Z7442 u80 80) u116 116),(R u65 Z430 65)⟩,⟨Z1378,(R (R Z5247 u100 100) u102 102),Z1378,Z1378⟩,⟨(R u112 Z2431 112),Z5976,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3525,(R Z6827 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R Z673 u30 30),Z4707,(R Z7603 u116 116),(R Z673 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5460 u102 102) u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2674,Z6240,Z2674,Z2674⟩,⟨Z3733,Z6924,Z3733,Z3733⟩⟩,⟨⟨(R Z913 u84 84),(R Z5006 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,(R Z5643 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2960 121),(R Z6544 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3955,(R (R Z7072 u28 28) u80 80),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,Z7101,(R u1 Z17 1)⟩,⟨Z974,(R Z5032 u117 117),Z974,Z974⟩,⟨(R u7 Z1992 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6626,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R Z7254 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2299,Z5781,Z2299,Z2299⟩,⟨Z3359,Z6773,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z503 12),Z4559,(R Z7491 u28 28),(R u12 Z503 12)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5272,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2560,Z6040,Z2560,Z2560⟩,⟨Z3579,Z6855,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R Z4920 u84 84),(R Z7693 u28 28),(R u7 Z720 7)⟩,⟨Z1717,(R Z5495 u117 117),Z1717,Z1717⟩,⟨Z2772,(R Z6324 u80 80),Z2772,Z2772⟩,⟨Z3784,(R Z6961 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4123 u84 84),(R (R Z7135 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z5700 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6716 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4368,(R Z7300 u80 80),(R Z298 u102 102)⟩,⟨(R Z1207 u56 56),(R (R Z5179 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2345,(R Z5810 u107 107),Z2345,Z2345⟩,⟨Z3433,Z6794,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z559 12),(R Z4604 u107 107),(R Z7523 u28 28),(R u12 Z559 12)⟩,⟨(R u29 Z1568 29),Z5301,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2608 u116 116),Z6120,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z6883 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z782 u48 48),Z4958,(R Z7753 u28 28),(R Z782 u48 48)⟩,⟨Z1767,(R Z5597 u100 100),Z1767,Z1767⟩,⟨(R Z2849 u56 56),Z6404,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3835,Z7037,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4167 u84 84),(R Z7170 u116 116),(R u65 Z65 65)⟩,⟨Z1103,(R Z5100 u84 84),Z1103,Z1103⟩,⟨Z2173,(R (R Z5723 u102 102) u107 107),Z2173,Z2173⟩,⟨Z3229,Z6737,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u100 100),(R Z7393 u116 116),(R u7 Z339 7)⟩,⟨Z1361,(R Z5218 u117 117),Z1361,Z1361⟩,⟨Z2401,Z5862,Z2401,Z2401⟩,⟨Z3495,Z6814,Z3495,Z3495⟩⟩,⟨⟨Z647,Z4676,Z7584,Z647⟩,⟨Z1614,(R (R Z5443 u100 100) u102 102),Z1614,Z1614⟩,⟨Z2652,(R Z6194 u28 28),Z2652,Z2652⟩,⟨Z3675,Z6901,Z3675,Z3675⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4991 u100 100) u102 102),(R Z7828 u116 116),(R u26 Z873 26)⟩,⟨Z1827,(R Z5620 u107 107),Z1827,Z1827⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6472,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨Z3874,Z7057,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4212 u102 102),Z7204,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R (R Z5132 u84 84) u100 100),Z1128,Z1128⟩,⟨Z2214,(R Z5752 u102 102),Z2214,Z2214⟩,⟨Z3320,Z6755,Z3320,Z3320⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4518 u102 102) u107 107),(R (R Z7449 u28 28) u80 80),(R u26 Z450 26)⟩,⟨Z1388,(R Z5252 u100 100),Z1388,Z1388⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z5990 u28 28),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3533,Z6835,Z3533,Z3533⟩⟩,⟨⟨Z683,(R Z4718 u117 117),Z7622,Z683⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2681,(R Z6256 u28 28),Z2681,Z2681⟩,⟨Z3739,(R Z6933 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z917,(R Z5011 u102 102),Z917,Z917⟩,⟨Z1895,Z5652,Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4055,(R Z7076 u80 80),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R Z7108 u28 28),(R u65 Z21 65)⟩,⟨Z982,Z5045,Z982,Z982⟩,⟨(R u7 Z1997 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6652,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z262,(R Z4324 u100 100),Z7268,Z262⟩,⟨(R u71 Z1174 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2308,Z5788,Z2308,Z2308⟩,⟨Z3376,(R Z6779 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z540 u76 76),Z4570,Z7497,(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5277 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2570,Z6056,Z2570,Z2570⟩,⟨Z3594,Z6860,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),Z4927,(R Z7716 u116 116),(R u71 Z742 71)⟩,⟨Z1729,Z5501,Z1729,Z1729⟩,⟨(R u62 Z2789 62),(R (R Z6344 u80 80) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3800,(R Z6969 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4137 u84 84),Z7145,(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5068 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2136,(R Z5707 u100 100),Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6720,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4431,Z7320,(R u7 Z314 7)⟩,⟨(R u120 Z1223 120),(R Z5185 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2354 62),(R Z5824 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z6798,Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4616 u107 107),(R (R Z7529 u28 28) u116 116),(R (R u12 Z572 12) u28 28)⟩,⟨Z1586,Z5306,Z1586,Z1586⟩,⟨Z2613,(R Z6132 u28 28),Z2613,Z2613⟩,⟨Z3649,Z6887,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),Z4964,(R (R Z7766 u28 28) u116 116),(R u1 Z823 1)⟩,⟨Z1787,(R Z5602 u102 102),Z1787,Z1787⟩,⟨(R u120 Z2858 120),Z6416,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3841,Z7042,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4174 u84 84) u117 117),Z7181,(R u65 Z69 65)⟩,⟨Z1108,(R Z5117 u84 84),Z1108,Z1108⟩,⟨Z2183,(R (R Z5728 u102 102) u117 117),Z2183,Z2183⟩,⟨(R (R Z3233 u61 61) u64 64),Z6741,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4484 u100 100),(R Z7407 u80 80),(R u1 Z392 1)⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨Z2417,Z5956,Z2417,Z2417⟩,⟨Z3503,Z6818,Z3503,Z3503⟩⟩,⟨⟨Z652,Z4688,(R Z7590 u28 28),Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5448 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),Z6204,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,Z6906,Z3708,Z3708⟩⟩,⟨⟨(R u26 Z881 26),(R Z4996 u100 100),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨(R u121 Z2952 121),(R Z6496 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3878,Z7061,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4219 u107 107),(R Z7213 u116 116),(R u12 Z161 12)⟩,⟨(R u7 Z1137 7),(R (R Z5137 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2246 12),(R (R Z5757 u107 107) u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3325,Z6760,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z459 26),(R Z4531 u102 102),(R Z7461 u80 80),(R u26 Z459 26)⟩,⟨Z1392,(R Z5257 u100 100),Z1392,Z1392⟩,⟨(R u57 Z2509 57),Z6000,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z6841 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z700 u80 80),(R Z4904 u84 84),Z7637,(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),Z5471,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2722,Z6272,Z2722,Z2722⟩,⟨Z3753,(R Z6939 u80 80),Z3753,Z3753⟩⟩,⟨⟨Z940,Z5016,Z940,Z940⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R Z5657 u100 100) u102 102),(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩,⟨Z4071,Z7082,Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4080 u102 102),Z7091,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5023 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R (R Z5663 u100 100) u107 107),Z1934,Z1934⟩,⟨(R u57 Z3029 57),Z6600,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z4232,Z7227,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2257 12),(R Z5764 u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3333,Z6765,Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4540 u102 102) u117 117),(R Z7471 u80 80),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5263 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2530,Z6020,Z2530,Z2530⟩,⟨Z3566,(R Z6847 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z4911 u84 84),(R Z7648 u28 28),Z705⟩,⟨(R u65 Z1694 65),(R Z5479 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6300 u80 80),Z2735,Z2735⟩,⟨Z3773,Z6947,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4108 u117 117),Z7125,(R u65 Z26 65)⟩,⟨(R Z996 u28 28),(R Z5052 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2097 57),(R Z5685 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6700,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z270,(R Z4336 u107 107),Z7275,Z270⟩,⟨Z1187,(R (R Z5164 u84 84) u107 107),Z1187,Z1187⟩,⟨(R Z2319 u61 61),(R Z5795 u107 107),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,(R Z6785 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z547 12),Z4587,(R Z7510 u116 116),(R u12 Z547 12)⟩,⟨(R u29 Z1556 29),Z5286,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2582 u58 58),Z6080,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3613,(R Z6867 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),Z4935,(R Z7738 u28 28),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5588 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u126 Z2816 126),(R Z6362 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,Z6988,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4149 u84 84),Z7155,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5090 u84 84) u100 100),Z1082,Z1082⟩,⟨(R Z2159 u58 58),(R (R Z5713 u102 102) u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3206 126),(R Z6729 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4452,Z7326,(R u71 Z327 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5209,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2368 62),Z5831,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z6806,Z3458,Z3458⟩⟩,⟨⟨(R u29 Z609 29),Z4632,Z7567,(R u29 Z609 29)⟩,⟨(R Z1600 u93 93),(R Z5434 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2623,Z6168,Z2623,Z2623⟩,⟨Z3661,Z6892,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z4982 u107 107),(R Z7792 u116 116),(R u65 Z849 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5608 u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2908 120),Z6448,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3861,Z7049,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4188 u84 84),(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R (R Z5123 u84 84) u117 117),Z1119,Z1119⟩,⟨Z2196,(R Z5741 u102 102),Z2196,Z2196⟩,⟨Z3257,Z6748,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4495 u100 100),(R (R Z7421 u80 80) u116 116),(R u65 Z424 65)⟩,⟨Z1375,(R Z5243 u117 117),Z1375,Z1375⟩,⟨(R Z2426 u48 48),Z5968,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3519,Z6823,Z3519,Z3519⟩⟩,⟨⟨Z661,Z4703,(R Z7596 u28 28),Z661⟩,⟨(R Z1654 u128 128),(R Z5454 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2668,(R Z6228 u116 116),Z2668,Z2668⟩,⟨Z3718,Z6921,Z3718,Z3718⟩⟩,⟨⟨Z909,(R Z5002 u102 102),Z909,Z909⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6528 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3883,(R Z7069 u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,(R Z7097 u28 28),(R u1 Z14 1)⟩,⟨Z969,(R Z5028 u107 107),Z969,Z969⟩,⟨Z1949,(R (R Z5668 u100 100) u117 117),Z1949,Z1949⟩,⟨(R u57 Z3033 57),Z6618,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),(R Z7248 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5775 u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3351,(R Z6769 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4552 u102 102),(R (R Z7488 u80 80) u116 116),Z493⟩,⟨(R u29 Z1461 29),(R Z5268 u107 107),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6852,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4916 u84 84),(R Z7671 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5484 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2743 u61 61),(R (R Z6312 u28 28) u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3780,(R Z6957 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R Z7131 u28 28),(R u65 Z30 65)⟩,⟨(R u29 Z1032 29),(R Z5060 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2105,(R Z5696 u100 100),Z2105,Z2105⟩,⟨(R (R Z3118 u116 116) u128 128),Z6713,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4354 u117 117),(R Z7295 u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1203,(R Z5170 u84 84),Z1203,Z1203⟩,⟨Z2334,(R Z5806 u107 107),Z2334,Z2334⟩,⟨Z3427,(R Z6790 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z553 12),(R Z4598 u107 107),Z7516,(R u12 Z553 12)⟩,⟨Z1563,Z5291,Z1563,Z1563⟩,⟨Z2596,Z6108,Z2596,Z2596⟩,⟨Z3619,Z6878,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z769 12),(R Z4955 u102 102),(R (R Z7746 u28 28) u116 116),(R u12 Z769 12)⟩,⟨(R Z1763 u102 102),(R Z5593 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2839,Z6392,Z2839,Z2839⟩,⟨Z3825,(R Z7007 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4156 u84 84) u107 107),(R Z7161 u116 116),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R Z5096 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2164,(R (R Z5719 u102 102) u107 107),Z2164,Z2164⟩,⟨(R (R u126 Z3210 126) u128 128),Z6734,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4465,(R Z7356 u28 28),(R u7 Z335 7)⟩,⟨Z1341,(R Z5213 u107 107),Z1341,Z1341⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5855,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩,⟨⟨Z629,Z4646,(R Z7578 u28 28),Z629⟩,⟨Z1604,(R Z5439 u117 117),Z1604,Z1604⟩,⟨Z2634,Z6184,Z2634,Z2634⟩,⟨Z3671,Z6898,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),(R Z4987 u117 117),(R Z7813 u116 116),(R u65 Z856 65)⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R u57 Z2939 57),Z6462,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,Z7054,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4208 u100 100),(R (R Z7200 u80 80) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R (R Z5128 u84 84) u100 100),Z1125,Z1125⟩,⟨Z2210,(R Z5746 u102 102),Z2210,Z2210⟩,⟨(R Z3261 u128 128),Z6752,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4508 u100 100),(R (R Z7444 u28 28) u80 80),(R u65 Z431 65)⟩,⟨Z1379,(R Z5248 u100 100),Z1379,Z1379⟩,⟨(R u112 Z2437 112),Z5980,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3527,(R Z6829 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z675 u30 30),Z4708,Z7612,(R Z675 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5462 u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2675,Z6244,Z2675,Z2675⟩,⟨Z3735,Z6925,Z3735,Z3735⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5007 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,Z5645,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3966,(R Z7073 u80 80),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,Z7103,(R u1 Z18 1)⟩,⟨Z976,Z5034,Z976,Z976⟩,⟨(R u7 Z1993 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6632,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4252,(R (R Z7255 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2302,Z5782,Z2302,Z2302⟩,⟨Z3372,Z6775,Z3372,Z3372⟩⟩,⟨⟨Z509,Z4560,Z7492,Z509⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5273 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2561,(R Z6044 u80 80),Z2561,Z2561⟩,⟨Z3589,Z6856,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z4922,(R (R Z7695 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R u62 Z2777 62),(R Z6328 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3786,Z6962,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u84 84),Z7138,(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R Z5064 u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),(R Z5701 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6717,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4422 u100 100),(R Z7303 u80 80),(R u7 Z303 7)⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨Z2346,(R (R Z5812 u107 107) u117 117),Z2346,Z2346⟩,⟨Z3437,Z6795,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4608 u107 107) u117 117),(R Z7524 u28 28),(R u12 Z561 12)⟩,⟨Z1578,Z5302,Z1578,Z1578⟩,⟨(R Z2610 u116 116),Z6124,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,Z6884,Z3644,Z3644⟩⟩,⟨⟨Z811,Z4960,(R (R Z7757 u28 28) u116 116),Z811⟩,⟨Z1770,(R Z5598 u102 102),Z1770,Z1770⟩,⟨(R Z2850 u56 56),Z6408,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3837,(R Z7038 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4168 u84 84),(R Z7173 u80 80),(R u65 Z66 65)⟩,⟨Z1105,(R Z5101 u84 84),Z1105,Z1105⟩,⟨Z2175,(R (R Z5724 u102 102) u107 107),Z2175,Z2175⟩,⟨Z3230,(R Z6738 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u100 100),(R Z7398 u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5221,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2412,(R Z5864 u117 117),Z2412,Z2412⟩,⟨Z3498,Z6815,Z3498,Z3498⟩⟩,⟨⟨(R Z649 u93 93),(R Z4679 u117 117),(R Z7586 u116 116),(R Z649 u93 93)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5444 u100 100),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2657,(R Z6196 u28 28),Z2657,Z2657⟩,⟨Z3677,(R Z6902 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u26 Z875 26),(R Z4992 u100 100),(R Z7832 u116 116),(R u26 Z875 26)⟩,⟨Z1828,(R (R Z5621 u107 107) u117 117),Z1828,Z1828⟩,⟨(R u121 Z2949 121),Z6484,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3875,(R Z7058 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,Z4215,Z7206,Z141⟩,⟨Z1129,(R (R Z5133 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2242,(R Z5753 u107 107),Z2242,Z2242⟩,⟨Z3321,Z6756,Z3321,Z3321⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z4519 u102 102) u107 107),(R (R Z7450 u28 28) u80 80),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1389,(R Z5253 u100 100),Z1389,Z1389⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z5992 u28 28),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3534,(R Z6837 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z684,(R Z4719 u117 117),(R Z7633 u28 28),Z684⟩,⟨(R u1 Z1668 1),Z5467,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2682,Z6260,Z2682,Z2682⟩,⟨Z3741,(R Z6934 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z919,(R Z5012 u107 107),Z919,Z919⟩,⟨Z1897,(R (R Z5653 u100 100) u102 102),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4056,(R Z7078 u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,Z7109,(R u65 Z22 65)⟩,⟨Z983,Z5046,Z983,Z983⟩,⟨Z2083,(R (R Z5679 u100 100) u107 107),Z2083,Z2083⟩,⟨(R Z3069 u107 107),Z6664,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z265,(R Z4328 u102 102),Z7269,Z265⟩,⟨(R u71 Z1175 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z5790 u107 107),Z2310,Z2310⟩,⟨Z3378,(R Z6780 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4571,(R Z7499 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5279 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2572,Z6060,Z2572,Z2572⟩,⟨Z3595,(R Z6861 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R Z4928 u107 107),(R Z7733 u28 28),(R u71 Z745 71)⟩,⟨Z1730,Z5502,Z1730,Z1730⟩,⟨(R u62 Z2790 62),(R Z6348 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z6971,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4139 u84 84),Z7148,(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5069 u84 84) u117 117),Z1076,Z1076⟩,⟨Z2141,(R (R Z5708 u102 102) u107 107),Z2141,Z2141⟩,⟨(R u126 Z3197 126),Z6722,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4435 u107 107),Z7321,(R u7 Z316 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5186 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 Z2356 62),Z5826,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z6799,Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4620 u107 107),(R Z7530 u28 28),Z599⟩,⟨Z1588,(R Z5308 u117 117),Z1588,Z1588⟩,⟨Z2617,Z6136,Z2617,Z2617⟩,⟨Z3651,Z6888,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),Z4965,(R (R Z7768 u28 28) u116 116),(R u65 Z840 65)⟩,⟨Z1788,(R Z5603 u102 102),Z1788,Z1788⟩,⟨(R u120 Z2860 120),Z6424,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3854,(R Z7043 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4175 u84 84) u117 117),Z7184,(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5118 u84 84) u107 107),Z1113,Z1113⟩,⟨Z2185,(R Z5730 u102 102),Z2185,Z2185⟩,⟨(R (R Z3234 u61 61) u64 64),Z6742,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4489 u100 100),(R (R Z7409 u80 80) u116 116),(R u1 Z396 1)⟩,⟨Z1369,(R Z5238 u107 107),Z1369,Z1369⟩,⟨Z2418,Z5958,Z2418,Z2418⟩,⟨Z3505,(R Z6819 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,Z4692,(R Z7591 u28 28),Z653⟩,⟨Z1633,(R Z5449 u100 100),Z1633,Z1633⟩,⟨(R Z2662 u116 116),Z6208,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,Z6913,Z3710,Z3710⟩⟩,⟨⟨(R u26 Z882 26),(R Z4997 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1838,Z5627,Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z6500,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3879,Z7064,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z164,(R Z4220 u107 107),Z7216,Z164⟩,⟨(R u7 Z1139 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R Z5759 u107 107),Z2250,Z2250⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨Z473,(R Z4532 u102 102),(R Z7465 u80 80),Z473⟩,⟨Z1393,(R Z5258 u102 102),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6004,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z6842 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z701 u80 80),(R Z4906 u84 84),Z7639,(R Z701 u80 80)⟩,⟨(R u1 Z1677 1),Z5472,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2723,Z6284,Z2723,Z2723⟩,⟨Z3754,(R Z6940 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z942,(R Z5017 u117 117),Z942,Z942⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5658 u100 100) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3019 57),Z6580,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4072,Z7084,Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4081,(R Z7093 u116 116),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5024 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1945 u40 40),(R Z5664 u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3030 57),Z6602,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z194,Z4235,(R Z7228 u28 28),Z194⟩,⟨(R u7 Z1148 7),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2258 12),Z5766,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3337,Z6766,Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4545 u102 102),(R (R Z7472 u80 80) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5264 u102 102) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6022 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z6848,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4912 u84 84) u107 107),(R (R Z7650 u28 28) u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5480 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R Z6304 u80 80),Z2738,Z2738⟩,⟨Z3775,Z6948,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4113,(R Z7126 u116 116),(R u65 Z27 65)⟩,⟨Z1023,(R Z5053 u117 117),Z1023,Z1023⟩,⟨(R u57 Z2099 57),(R Z5686 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6704 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z271,Z4340,(R Z7276 u116 116),Z271⟩,⟨Z1193,(R Z5166 u84 84),Z1193,Z1193⟩,⟨(R Z2320 u61 61),(R Z5802 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3388,(R Z6786 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z548 12),Z4588,(R Z7512 u28 28),(R u12 Z548 12)⟩,⟨(R u29 Z1557 29),Z5287,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2584 u58 58),Z6092,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3614,Z6868,Z3614,Z3614⟩⟩,⟨⟨(R Z754 u80 80),Z4936,(R (R Z7739 u28 28) u116 116),(R Z754 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5589 u100 100) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2825,Z6368,Z2825,Z2825⟩,⟨Z3809,(R Z6990 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R Z7156 u116 116),(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5091 u84 84) u102 102),Z1088,Z1088⟩,⟨(R Z2160 u58 58),(R Z5715 u102 102),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),Z6731,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4455 u117 117),Z7331,(R u71 Z328 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5210 u100 100),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5833 u117 117),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3469,Z6807,Z3469,Z3469⟩⟩,⟨⟨(R u29 Z615 29),(R Z4636 u117 117),(R Z7568 u28 28),(R u29 Z615 29)⟩,⟨(R Z1601 u93 93),Z5435,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2626,Z6172,Z2626,Z2626⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z4983,Z7797,(R u65 Z851 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5611,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6452,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3862,Z7050,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4196,(R Z7194 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5125 u84 84),Z1121,Z1121⟩,⟨Z2198,(R Z5742 u102 102),Z2198,Z2198⟩,⟨(R Z3258 u128 128),(R Z6749 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4500 u100 100) u117 117),(R (R Z7424 u28 28) u80 80),(R u65 Z427 65)⟩,⟨Z1376,Z5245,Z1376,Z1376⟩,⟨Z2427,(R Z5970 u80 80),Z2427,Z2427⟩,⟨Z3521,Z6825,Z3521,Z3521⟩⟩,⟨⟨Z663,Z4704,Z7598,Z663⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5456 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2669,Z6232,Z2669,Z2669⟩,⟨Z3719,(R Z6922 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5003 u102 102) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z5641,Z1873,Z1873⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,(R Z7070 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u107 107),Z7098,(R u1 Z15 1)⟩,⟨Z971,Z5030,Z971,Z971⟩,⟨(R Z1950 u40 40),(R Z5670 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3034 57),Z6620,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4245,(R Z7251 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5149 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3352,Z6770,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z496 12),(R Z4554 u107 107),Z7489,(R u12 Z496 12)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5269,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z6853,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4917 u84 84) u117 117),(R Z7683 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5487,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2744 u61 61),(R Z6316 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3782,Z6959,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4121 u84 84),(R Z7133 u28 28),(R u65 Z31 65)⟩,⟨(R u29 Z1038 29),(R (R Z5061 u84 84) u100 100),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u121 Z2115 121),(R Z5697 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6714,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4356 u117 117),(R Z7298 u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1205 u56 56),(R Z5171 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2342,(R (R Z5807 u107 107) u117 117),Z2342,Z2342⟩,⟨Z3428,(R (R Z6791 u80 80) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z555 12),(R Z4602 u107 107),Z7518,(R u12 Z555 12)⟩,⟨(R u29 Z1564 29),Z5298,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2605,(R Z6112 u80 80),Z2605,Z2605⟩,⟨Z3620,(R Z6879 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z770 12),Z4956,(R Z7748 u28 28),(R u12 Z770 12)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5594 u100 100) u117 117),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2840,(R Z6396 u116 116),Z2840,Z2840⟩,⟨Z3830,Z7018,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u84 84),Z7162,(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R Z5097 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2169,(R (R Z5720 u102 102) u107 107),Z2169,Z2169⟩,⟨Z3211,Z6735,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z336 7),Z4467,(R Z7358 u28 28),(R u7 Z336 7)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5858 u117 117),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3473,Z6811,Z3473,Z3473⟩⟩,⟨⟨Z632,Z4648,Z7579,Z632⟩,⟨(R Z1605 u93 93),Z5441,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2635,Z6188,Z2635,Z2635⟩,⟨Z3672,(R Z6899 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z864,Z4989,(R Z7821 u116 116),Z864⟩,⟨Z1822,(R Z5617 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,Z7055,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4210 u102 102),Z7202,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1126,Z1126⟩,⟨Z2212,(R (R Z5748 u102 102) u117 117),Z2212,Z2212⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4510 u100 100),(R (R Z7446 u28 28) u80 80),Z440⟩,⟨Z1381,(R (R Z5249 u100 100) u107 107),Z1381,Z1381⟩,⟨(R (R Z2453 u103 103) u107 107),Z5984,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3530,Z6830,Z3530,Z3530⟩⟩,⟨⟨(R Z676 u30 30),(R Z4715 u117 117),(R Z7616 u116 116),(R Z676 u30 30)⟩,⟨Z1659,(R Z5463 u102 102),Z1659,Z1659⟩,⟨Z2676,Z6248,Z2676,Z2676⟩,⟨Z3737,Z6926,Z3737,Z3737⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5008 u102 102) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z5648 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4052 u84 84),(R Z7074 u80 80),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R Z7105 u116 116),(R u65 Z19 65)⟩,⟨Z977,Z5035,Z977,Z977⟩,⟨(R u7 Z1995 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6644,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4319,Z7261,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5155 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2304,(R Z5784 u117 117),Z2304,Z2304⟩,⟨Z3373,Z6776,Z3373,Z3373⟩⟩,⟨⟨Z519,Z4567,Z7494,Z519⟩,⟨(R u126 Z1541 126),Z5275,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2563,Z6048,Z2563,Z2563⟩,⟨Z3591,Z6857,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4925 u100 100),(R Z7703 u116 116),(R u7 Z723 7)⟩,⟨Z1724,Z5498,Z1724,Z1724⟩,⟨(R u62 Z2780 62),(R Z6336 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3787,Z6964,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R Z4129 u84 84),Z7139,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5065 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6718,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4424 u100 100),Z7308,(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R Z5182 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2347,(R (R Z5813 u107 107) u117 117),Z2347,Z2347⟩,⟨Z3441,(R Z6796 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z564 12),(R Z4614 u107 107),(R Z7525 u28 28),(R u12 Z564 12)⟩,⟨Z1584,(R Z5303 u117 117),Z1584,Z1584⟩,⟨Z2611,Z6128,Z2611,Z2611⟩,⟨Z3645,Z6885,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z4961,(R Z7758 u28 28),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5599 u102 102) u107 107),Z1773,Z1773⟩,⟨Z2851,(R Z6410 u28 28),Z2851,Z2851⟩,⟨Z3839,Z7040,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u84 84),Z7176,(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5115 u84 84) u100 100),Z1106,Z1106⟩,⟨Z2177,(R Z5726 u102 102),Z2177,Z2177⟩,⟨Z3231,Z6739,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4478 u100 100) u107 107),(R Z7403 u80 80),(R u7 Z342 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5235 u100 100),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2413,Z5868,Z2413,Z2413⟩,⟨Z3500,(R Z6816 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u93 93),Z4685,(R Z7588 u28 28),(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5445 u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6200,Z2658,Z2658⟩,⟨Z3703,Z6903,Z3703,Z3703⟩⟩,⟨⟨Z877,(R (R Z4993 u100 100) u107 107),(R Z7840 u116 116),Z877⟩,⟨Z1832,(R Z5623 u107 107),Z1832,Z1832⟩,⟨(R u121 Z2950 121),(R Z6488 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3876,Z7059,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4216,Z7207,(R u12 Z152 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z5755 u107 107),Z2244,Z2244⟩,⟨Z3322,Z6757,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4520 u102 102) u107 107),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u12 Z453 12)⟩,⟨Z1390,(R (R Z5254 u100 100) u117 117),Z1390,Z1390⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z5996,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3545,(R Z6839 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z695,(R Z4720 u117 117),Z7634,Z695⟩,⟨(R u1 Z1672 1),Z5468,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2686,Z6264,Z2686,Z2686⟩,⟨Z3750,(R Z6937 u80 80),Z3750,Z3750⟩⟩,⟨⟨Z926,Z5013,Z926,Z926⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6570,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4062,(R Z7079 u80 80),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,Z7111,(R u65 Z23 65)⟩,⟨Z986,(R Z5047 u117 117),Z986,Z986⟩,⟨(R u57 Z2086 57),(R Z5681 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6668 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z267,Z4330,(R Z7270 u116 116),Z267⟩,⟨Z1177,(R (R Z5160 u84 84) u107 107),Z1177,Z1177⟩,⟨Z2313,(R Z5791 u107 107),Z2313,Z2313⟩,⟨Z3382,(R Z6782 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4576 u117 117),Z7501,(R (R Z543 u76 76) u107 107)⟩,⟨Z1553,(R Z5280 u107 107),Z1553,Z1553⟩,⟨Z2573,(R Z6062 u28 28),Z2573,Z2573⟩,⟨Z3596,Z6863,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),Z4929,(R Z7734 u28 28),(R u71 Z746 71)⟩,⟨Z1736,(R Z5505 u117 117),Z1736,Z1736⟩,⟨(R u62 Z2792 62),Z6352,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,(R Z6972 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4140 u84 84),(R Z7150 u116 116),(R u1 Z39 1)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨Z2143,(R Z5709 u102 102),Z2143,Z2143⟩,⟨(R u126 Z3198 126),Z6724,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R Z7322 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5188 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),Z5827,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩,⟨⟨(R u29 Z602 29),Z4628,(R Z7537 u116 116),(R u29 Z602 29)⟩,⟨Z1589,(R Z5309 u117 117),Z1589,Z1589⟩,⟨Z2618,Z6144,Z2618,Z2618⟩,⟨Z3653,Z6889,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z843 65),(R Z4979 u100 100),Z7769,(R u65 Z843 65)⟩,⟨Z1790,(R (R Z5604 u102 102) u117 117),Z1790,Z1790⟩,⟨Z2869,Z6428,Z2869,Z2869⟩,⟨Z3858,Z7044,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u84 84) u117 117),(R Z7188 u80 80),(R u65 Z71 65)⟩,⟨Z1114,(R Z5119 u84 84),Z1114,Z1114⟩,⟨Z2186,(R Z5731 u102 102),Z2186,Z2186⟩,⟨(R (R Z3235 u61 61) u64 64),Z6744,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4490 u100 100),(R Z7412 u80 80),(R u1 Z398 1)⟩,⟨Z1370,Z5239,Z1370,Z1370⟩,⟨Z2420,Z5960,Z2420,Z2420⟩,⟨Z3506,Z6820,Z3506,Z3506⟩⟩,⟨⟨Z654,(R Z4695 u117 117),(R Z7593 u28 28),Z654⟩,⟨Z1634,(R (R Z5450 u100 100) u117 117),Z1634,Z1634⟩,⟨(R Z2663 u116 116),Z6212,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,Z6918,Z3713,Z3713⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4998 u100 100) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1839 u40 40),(R Z5628 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2954 121),Z6508,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3880,Z7065,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4223,(R Z7217 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2251 12),(R Z5760 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3327,(R Z6762 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z484,(R Z4535 u102 102),(R (R Z7466 u80 80) u116 116),Z484⟩,⟨Z1427,(R (R Z5259 u102 102) u107 107),Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z6008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z6844 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z702 u80 80),(R Z4908 u84 84),(R Z7641 u116 116),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),(R Z5475 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2726,(R Z6288 u116 116),Z2726,Z2726⟩,⟨Z3756,(R Z6942 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z943,Z5019,Z943,Z943⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R (R Z5659 u100 100) u102 102) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z6592,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4074 u100 100),(R Z7085 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,Z7095,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z5025 u107 107) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5666 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u57 Z3031 57),Z6606,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,Z7232,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2262 12),Z5767,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3339,Z6767,Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),(R Z4547 u102 102),(R Z7476 u80 80),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5266 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2541 121),(R Z6024 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z6849,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z4913 u84 84),Z7654,(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2740 u61 61),(R Z6308 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3776,Z6953,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R Z7129 u28 28),(R u65 Z28 65)⟩,⟨Z1024,Z5056,Z1024,Z1024⟩,⟨(R u57 Z2100 57),(R Z5693 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6708,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,Z4351,(R Z7288 u116 116),Z290⟩,⟨Z1194,(R Z5167 u84 84),Z1194,Z1194⟩,⟨(R Z2321 u61 61),(R (R Z5803 u107 107) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z6787 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z550 12),(R Z4590 u107 107),Z7513,(R u12 Z550 12)⟩,⟨Z1560,(R Z5288 u117 117),Z1560,Z1560⟩,⟨(R Z2585 u58 58),Z6100,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,Z6871,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z759 12),Z4953,(R Z7740 u28 28),(R u12 Z759 12)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5590 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2836,Z6370,Z2836,Z2836⟩,⟨Z3823,(R Z6997 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4151 u84 84),Z7159,(R u1 Z44 1)⟩,⟨Z1089,(R Z5092 u84 84),Z1089,Z1089⟩,⟨(R Z2161 u58 58),(R Z5716 u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3208 126),Z6732,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4463,(R Z7354 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5211 u102 102),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u126 Z2380 126),(R Z5834 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R Z6808 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z621,Z4643,Z7569,Z621⟩,⟨(R Z1602 u93 93),Z5437,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2631,(R Z6176 u80 80),Z2631,Z2631⟩,⟨Z3668,Z6895,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),Z4985,Z7799,(R u65 Z853 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5613 u117 117),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6456 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3863,(R Z7051 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4203,(R Z7195 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R Z5126 u84 84),Z1123,Z1123⟩,⟨Z2200,(R (R Z5743 u102 102) u117 117),Z2200,Z2200⟩,⟨(R Z3259 u128 128),Z6750,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4506 u100 100),(R Z7440 u80 80),(R u65 Z428 65)⟩,⟨Z1377,Z5246,Z1377,Z1377⟩,⟨(R u112 Z2430 112),(R Z5972 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3524,Z6826,Z3524,Z3524⟩⟩,⟨⟨Z667,Z4706,Z7599,Z667⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5458 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2670,(R Z6236 u80 80),Z2670,Z2670⟩,⟨Z3722,Z6923,Z3722,Z3722⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5004 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,Z5642,Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z6536 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,(R Z7071 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u107 107),Z7100,(R u1 Z16 1)⟩,⟨Z973,Z5031,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z5671 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z6622 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R Z7253 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2297,Z5778,Z2297,Z2297⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z499 12),(R Z4556 u107 107),Z7490,(R u12 Z499 12)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5271,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2556 u117 117),Z6036,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3575,(R Z6854 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R Z4919 u84 84),(R Z7688 u28 28),(R u7 Z719 7)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R Z2745 u61 61),(R Z6318 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3783,Z6960,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u84 84),(R Z7134 u28 28),(R u65 Z32 65)⟩,⟨(R u29 Z1041 29),(R (R Z5062 u84 84) u102 102),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u121 Z2117 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6715,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4364,(R Z7299 u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1206 u56 56),(R Z5178 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2344,(R Z5809 u107 107),Z2344,Z2344⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨(R u12 Z557 12),(R Z4603 u107 107),(R Z7520 u116 116),(R u12 Z557 12)⟩,⟨(R u29 Z1566 29),(R Z5299 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2607 u116 116),Z6116,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3633,(R Z6881 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z775 12),(R Z4957 u107 107),(R (R Z7752 u28 28) u116 116),(R u12 Z775 12)⟩,⟨Z1765,(R Z5596 u100 100),Z1765,Z1765⟩,⟨(R Z2848 u56 56),Z6400,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3833,(R Z7025 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4165 u84 84),(R Z7168 u116 116),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z5098 u84 84) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2171,(R (R (R Z5721 u102 102) u107 107) u117 117),Z2171,Z2171⟩,⟨Z3228,Z6736,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4472 u100 100) u102 102),(R (R Z7360 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨(R u126 Z2393 126),(R Z5859 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z6812,Z3488,Z3488⟩⟩,⟨⟨(R Z646 u93 93),Z4675,Z7581,(R Z646 u93 93)⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨Z2651,Z6192,Z2651,Z2651⟩,⟨Z3674,Z6900,Z3674,Z3674⟩⟩,⟨⟨(R u26 Z869 26),Z4990,Z7822,(R u26 Z869 26)⟩,⟨Z1826,(R Z5619 u107 107),Z1826,Z1826⟩,⟨(R u57 Z2945 57),Z6468,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3873,Z7056,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u102 102),Z7203,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R (R Z5130 u84 84) u100 100),Z1127,Z1127⟩,⟨Z2213,(R (R Z5749 u102 102) u117 117),Z2213,Z2213⟩,⟨Z3319,(R Z6754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4516 u102 102),(R (R Z7447 u28 28) u80 80),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1384,(R Z5250 u100 100),Z1384,Z1384⟩,⟨(R u112 (R u104 Z2482 104) 112),Z5988,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3531,Z6832,Z3531,Z3531⟩⟩,⟨⟨(R Z677 u30 30),(R Z4716 u117 117),(R Z7621 u116 116),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5464 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6252,Z2680,Z2680⟩,⟨Z3738,Z6928,Z3738,Z3738⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5010 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5649 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4054,(R Z7075 u80 80),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,Z7106,(R u65 Z20 65)⟩,⟨Z980,(R Z5043 u117 117),Z980,Z980⟩,⟨(R u7 Z1996 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),(R Z6648 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z247,(R Z4322 u100 100),Z7265,Z247⟩,⟨(R u71 Z1172 71),(R Z5156 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2306,(R Z5785 u117 117),Z2306,Z2306⟩,⟨Z3375,(R Z6777 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z531,Z4568,Z7495,Z531⟩,⟨(R u126 Z1542 126),Z5276,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2566,Z6052,Z2566,Z2566⟩,⟨Z3593,Z6859,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R Z4926 u102 102),Z7712,(R u7 Z725 7)⟩,⟨Z1726,(R Z5499 u117 117),Z1726,Z1726⟩,⟨(R u62 Z2781 62),(R Z6340 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,Z6965,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u84 84),(R Z7143 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5067 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2131 u107 107),(R (R Z5704 u100 100) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3191 62),Z6719,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4427 u102 102),Z7309,(R u7 Z311 7)⟩,⟨(R u120 Z1217 120),(R (R Z5183 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2348,Z5823,Z2348,Z2348⟩,⟨Z3443,Z6797,Z3443,Z3443⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4615 u107 107),(R Z7527 u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1585,Z5305,Z1585,Z1585⟩,⟨(R Z2612 u116 116),(R Z6130 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3647,(R Z6886 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R Z4962 u117 117),(R (R Z7764 u28 28) u116 116),(R u1 Z817 1)⟩,⟨Z1782,(R Z5600 u102 102),Z1782,Z1782⟩,⟨(R u120 Z2856 120),(R Z6412 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3840,Z7041,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R Z7178 u28 28),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5116 u84 84) u102 102),Z1107,Z1107⟩,⟨Z2180,(R Z5727 u102 102),Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z6740,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4480 u100 100) u107 107),(R Z7405 u80 80),Z387⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5236 u102 102),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2415,(R Z5871 u117 117),Z2415,Z2415⟩,⟨Z3501,Z6817,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u93 93),Z4687,(R Z7589 u28 28),(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z6202,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,Z6905,Z3707,Z3707⟩⟩,⟨⟨(R u26 Z879 26),(R Z4994 u100 100),(R Z7842 u116 116),(R u26 Z879 26)⟩,⟨Z1833,(R Z5624 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2951 121),Z6492,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3877,Z7060,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4218 u107 107),Z7211,(R u12 Z158 12)⟩,⟨(R u7 Z1135 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R Z5756 u107 107),Z2245,Z2245⟩,⟨Z3323,Z6758,Z3323,Z3323⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4524 u102 102),(R Z7457 u80 80),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1391,(R Z5256 u100 100),Z1391,Z1391⟩,⟨Z2507,Z5998,Z2507,Z2507⟩,⟨Z3546,(R Z6840 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z699 u80 80),Z4732,Z7636,(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),(R Z5469 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2692 u56 56),Z6268,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3752,(R Z6938 u80 80),Z3752,Z3752⟩⟩,⟨⟨Z938,Z5015,Z938,Z938⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R Z5655 u100 100) u102 102),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4064,(R (R Z7080 u80 80) u116 116),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4105 u117 117),(R Z7116 u116 116),(R u65 Z24 65)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨(R u57 Z2089 57),(R Z5682 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,Z6672,Z3079,Z3079⟩⟩,⟨⟨Z268,Z4332,Z7272,Z268⟩,⟨Z1182,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1182,Z1182⟩,⟨(R Z2316 u61 61),(R (R Z5792 u107 107) u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,(R (R Z6783 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4583,(R Z7502 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R u29 Z1554 29),(R Z5283 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2576,Z6068,Z2576,Z2576⟩,⟨Z3610,Z6865,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R Z7735 u28 28),(R u71 Z748 71)⟩,⟨Z1746,Z5508,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6356,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3805,Z6978,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4142 u84 84) u100 100),Z7152,(R u1 Z40 1)⟩,⟨Z1079,(R Z5072 u84 84),Z1079,Z1079⟩,⟨Z2154,(R Z5711 u102 102),Z2154,Z2154⟩,⟨(R u126 Z3199 126),Z6725,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4448,Z7323,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5189 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),(R Z5828 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3454,Z6802,Z3454,Z3454⟩⟩,⟨⟨(R u29 Z605 29),Z4630,(R Z7544 u116 116),(R u29 Z605 29)⟩,⟨Z1597,Z5312,Z1597,Z1597⟩,⟨Z2619,Z6148,Z2619,Z2619⟩,⟨Z3656,Z6890,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R Z4980 u102 102),(R Z7774 u116 116),(R u65 Z845 65)⟩,⟨Z1791,(R Z5606 u102 102),Z1791,Z1791⟩,⟨(R (R Z2877 u103 103) u117 117),Z6440,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3859,Z7046,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,(R Z4183 u84 84),(R Z7189 u80 80),Z87⟩,⟨Z1116,(R Z5121 u84 84),Z1116,Z1116⟩,⟨Z2187,(R Z5738 u102 102),Z2187,Z2187⟩,⟨Z3254,Z6745,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),(R Z4491 u100 100),(R (R Z7413 u28 28) u80 80),(R u65 Z415 65)⟩,⟨Z1372,Z5241,Z1372,Z1372⟩,⟨(R Z2423 u48 48),Z5962,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3509,Z6821,Z3509,Z3509⟩⟩,⟨⟨Z656,(R Z4696 u117 117),(R Z7594 u28 28),Z656⟩,⟨Z1637,(R Z5452 u100 100),Z1637,Z1637⟩,⟨(R Z2664 u116 116),Z6220,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z6919,Z3715,Z3715⟩⟩,⟨⟨Z887,(R Z5000 u100 100),Z887,Z887⟩,⟨Z1842,Z5630,Z1842,Z1842⟩,⟨(R u121 Z2955 121),Z6512,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3881,(R Z7066 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4224,Z7218,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5140 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),Z5762,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,Z6763,Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4536 u102 102),(R Z7468 u80 80),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5260 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2521 57),Z6014,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z6845 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z703,(R (R Z4909 u84 84) u100 100),(R Z7643 u28 28),Z703⟩,⟨(R u65 Z1689 65),(R Z5476 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2729,Z6292,Z2729,Z2729⟩,⟨Z3757,(R (R Z6944 u80 80) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z958,Z5020,Z958,Z958⟩,⟨Z1931,(R (R Z5661 u100 100) u102 102),Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R Z6594 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4076 u100 100),Z7087,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39954 ok39954)
