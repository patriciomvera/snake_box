import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 693635709294297108) (lf 57349)) (node (lf 127005875298467) (lf 9150611967044938924060) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480331) (lf 9150503897146556252218) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 16443572256) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 125353654517800) (lf 909835981346619414) (lf 106507)) (node (lf 3959840803) (lf 1008918473160097832) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 1008916274808094792) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 1130514570432561222) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127763) (lf 12483387450) (lf 127557308121120) (lf 1812127763)) (node (lf 106115691405487) (lf 8265123224305089069100) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956382669815962) (lf 136354475212896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 693629112224530440) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 6715389547731715719196) (lf 936857579513495594) (lf 103914386186389)) (node (lf 13893181639) (lf 136347495776308) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418382426148) (lf 1130525561656688652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375425) (lf 828743704692031500) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335429) (lf 3219847) (lf 7305658332095684329492) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 11543085096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1035930175990972474) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 127554355683364) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 1008900883859898412) (lf 7305649328194964455450) (lf 95118293082253)) (node (lf 65425170161687) (lf 15033172008) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005383) (lf 119860458373196) (lf 14967005383) (lf 14967005383)) (node (lf 2056381) (lf 1103500669920936016) (lf 2056381) (lf 2056381))) (node (node (lf 14295408787) (lf 1008918476045942860) (lf 972867685371428900) (lf 14295408787)) (node (lf 106115624304824) (lf 918834384642424884) (lf 106115624304824) (lf 106115624304824)) (node (lf 192420910940238) (lf 134699301388296) (lf 192420910940238) (lf 192420910940238)) (node (lf 3293467) (lf 738665108498317320) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293649) (lf 7084369465202851627036) (lf 127556906319946) (lf 53330676293649)) (node (lf 13490512009) (lf 7527172402059630149686) (lf 13490512009) (lf 13490512009)) (node (lf 135805726957799) (lf 1130525562193559572) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 6051225687487578062860) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 1105931) (lf 7969903248337021779988) (lf 2483101701)) (node (lf 1062952877763625100) (lf 954863182198259752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465225) (lf 112163071557696) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 134705745018918) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 126452897726516) (lf 7674737332057157451802) (lf 1187975)) (node (lf 16711688377) (lf 7379517379178834346028) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 119860995244116) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 630578716770140168) (lf 3187075) (lf 3187075))) (node (node (lf 14497022100) (lf 1117015861950873696) (lf 8781623046772594769956) (lf 14497022100)) (node (lf 15235342531) (lf 981890277923356724) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738332016672) (lf 1130512367248523272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260711) (lf 891787497708011528) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 837755299711893532) (lf 8781623061066245931070) (lf 12013854883)) (node (lf 128107668906121) (lf 9150539923744552026166) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835916005) (lf 138003205521430) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342681) (lf 7969732107153134878732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 101166075904022) (lf 188423)) (node (lf 130854635823270) (lf 12482723880) (lf 130854635823270) (lf 130854635823270)) (node (lf 1008921229322158224) (lf 9150611986836148224064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 118753161723936) (lf 2214731789)) (node (lf 12685107373) (lf 7527172396562072010796) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1026940568922259546) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 7305577260705321746440) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 774704900767809564) (lf 8781505954281794551846) (lf 120409073868947)) (node (lf 15369609349) (lf 1008922871206674484) (lf 15369609349) (lf 15369609349)) (node (lf 6913040483) (lf 137998104707084) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 8191246156226359771144) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 918820093004709916) (lf 1044957173300052048) (lf 94569074278532)) (node (lf 981897982156300482) (lf 7527136375461634375738) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 109412288167125515646877738) (lf 1130525562596212762) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3162467) (lf 7969849200743446724620) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 7674539170375017906196) (lf 548869)) (node (lf 1035927981061849222) (lf 1116978477548781596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432077) (lf 954865382698156090) (lf 14027432077) (lf 14027432077)) (node (lf 7449927759) (lf 137999715483684) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 1105960) (lf 127556905418774) (lf 1155211)) (node (lf 12282388627) (lf 981901273039798312) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304852) (lf 125357748158536) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9187586568371679461560) (lf 134705745281094) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013756563) (lf 1008911876090232839) (lf 747687700915863588) (lf 12013756563)) (node (lf 105015911309471) (lf 1008900881645305900) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853149) (lf 15301689444) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 7969687068957837836296) (lf 3293461) (lf 3293461))) (node (node (lf 990878240020267148) (lf 8412490002516081475612) (lf 127557845057578) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 7527109351664846848054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789605) (lf 137998641659924) (lf 15369789605) (lf 15369789605)) (node (lf 3522881) (lf 7674512144379207122956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3441021) (lf 891813891221798932) (lf 1335431)) (node (lf 3020251149) (lf 109955995041832) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 7527172407557188288576) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 134702523793446) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 11543863340) (lf 7969741122048971030554) (lf 112710479093893)) (node (lf 105015777091763) (lf 15435874344) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830153938) (lf 1026932872340865100) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105533) (lf 138004280246352) (lf 2105533) (lf 2105533))) (node (node (lf 14295408773) (lf 1008922874092453972) (lf 936849888569327652) (lf 14295408773)) (node (lf 140750441922744) (lf 1026920777309929524) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101321375) (lf 693629117660348424) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 7453223270889304653832) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516209168) (lf 8043600157037493141532) (lf 1071971072872398928) (lf 10625756967207516209168)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608413863) (lf 137999044263958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 7010456379322219577356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 85771235426332) (lf 1044953870738587668) (lf 9463472261)) (node (lf 385063) (lf 1035927976698888232) (lf 385063) (lf 385063)) (node (lf 6510223433) (lf 9150539929242110165056) (lf 6510223433) (lf 6510223433)) (node (lf 1859795) (lf 138001460477994) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1105972) (lf 1044953871141240858) (lf 1302667)) (node (lf 11585104751532957909034) (lf 819749697295401004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 9150593983432754987092) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 828739306377019400) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 15033524320) (lf 909818389160345638) (lf 1269787)) (node (lf 15369576643) (lf 105560230330420) (lf 15369576643) (lf 15369576643)) (node (lf 123710025179345) (lf 1130517864806744072) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 909828288926007304) (lf 3162411) (lf 3162411))) (node (node (lf 29139809902627) (lf 7527136358968959959068) (lf 8781560015069509140550) (lf 29139809902627)) (node (lf 50032947060803) (lf 119858981978166) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117020816129425608) (lf 138004682096662) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473755) (lf 7305658327697637818380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 891803990382395414) (lf 1368199)) (node (lf 4362444841) (lf 1026926274868150312) (lf 4362444841) (lf 4362444841)) (node (lf 5704933443) (lf 1116998268758081600) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 138004682702958) (lf 16712130791) (lf 16712130791))) (node (node (lf 139273) (lf 864793387331960839) (lf 114361557975072) (lf 139273)) (node (lf 12684992669) (lf 9150485875051465343020) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 126458467762266) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 8191020976244990836744) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 864776894657396764) (lf 8191246172719034187814) (lf 8043618171440365453450)) (node (lf 1026932878649868420) (lf 1026940568519524404) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 6913024067) (lf 1130493675819008012) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7969930263337716285448) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 8412670146501176623132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 8412580091001303466042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 137999715434528) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 1044949472155140108) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 101165002129428) (lf 548875)) (node (lf 22542605918217) (lf 819749693805658152) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 9150566947541339553850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 1103490771363348516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 24740957921293) (lf 819749699509993516) (lf 130857453862934) (lf 24740957921293)) (node (lf 29140480991253) (lf 1117009263874179112) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368533) (lf 13422641224) (lf 14564368533) (lf 14564368533)) (node (lf 1007675) (lf 1103496271471706186) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465171) (lf 12886007872) (lf 7674593222366639472676) (lf 29139004465171)) (node (lf 864796144299262110) (lf 9150611975841031946284) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 16643981418) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 747672307484590088) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651824268) (lf 819740897712701468) (lf 972881985465417790) (lf 990895282651824268)) (node (lf 48933166964745) (lf 837769593363054646) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229092) (lf 134702523645972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 8781316788803793485836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7674701299961603538964) (lf 1597579)) (node (lf 7315234853) (lf 123151745187880) (lf 7315234853) (lf 7315234853)) (node (lf 13893198023) (lf 900825485704495168) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1130512369261789222) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 109960223064116) (lf 127553683931162) (lf 7527046280383705464964)) (node (lf 855785096552530086) (lf 864785690750517292) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 126457528238156) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 134705745428568) (lf 1941725) (lf 1941725))) (node (node (lf 152835740327942) (lf 14227767307) (lf 8781505953182282924068) (lf 152835740327942)) (node (lf 5570617411) (lf 864793387331960884) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 747672307753074696) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 819740901202378780) (lf 7674737351848366751806) (lf 2617548835)) (node (lf 15638077641) (lf 8265060179407863906358) (lf 15638077641) (lf 15638077641)) (node (lf 135805726941383) (lf 137999849668630) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 101164465258508) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 738675003700232214) (lf 10000375941)) (node (lf 4228243499) (lf 864793387331960872) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 981890278997311552) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 138003608223786) (lf 2007157) (lf 2007157))) (node (node (lf 1433735) (lf 900819990360948790) (lf 127554354970656) (lf 1433735)) (node (lf 103916399648923) (lf 837764095804915756) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777865) (lf 1035944469642133588) (lf 1777865) (lf 1777865)) (node (lf 3326211) (lf 7969624018563054534664) (lf 3326211) (lf 3326211))) (node (node (lf 10404368996933625331722) (lf 15436144742) (lf 909828290939273254) (lf 10404368996933625331722)) (node (lf 14295867593) (lf 954873077803057204) (lf 14295867593) (lf 14295867593)) (node (lf 141302345441489) (lf 134705744773128) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309867) (lf 127555697967112) (lf 3309867) (lf 3309867))) (node (node (lf 29139809902597) (lf 864776897476165660) (lf 8191327255104513048646) (lf 29139809902597)) (node (lf 58829979607107) (lf 9150593966940080570422) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093896) (lf 84670247419930) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277151) (lf 909804095509184524) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 94567328481320) (lf 12348375062) (lf 9740061023700435124228)) (node (lf 532521) (lf 12885426216) (lf 532521) (lf 532521)) (node (lf 14698586323) (lf 918844282260521032) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 936853183950094398) (lf 16577781943) (lf 16577781943))) (node (node (lf 663569) (lf 900822189384204346) (lf 936853181466918944) (lf 663569)) (node (lf 35738356244527) (lf 8412634126500250615852) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350219) (lf 1026943867457142880) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 738665108095549448) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 981870486713860124) (lf 1044949473899970598) (lf 18143888236557)) (node (lf 1630279) (lf 14630469684) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1130507969470382092) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 8781623031379431981064) (lf 3359035) (lf 3359035))) (node (node (lf 56628540153895) (lf 8265123215508996046876) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 105565599039546) (lf 59928551710733) (lf 59928551710733)) (node (lf 892973) (lf 16845832224) (lf 892973) (lf 892973)) (node (lf 3408231) (lf 693635708220522516) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 972858889278324756) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 123157785346106) (lf 6376005711) (lf 6376005711)) (node (lf 202317522370640) (lf 1130517866685792292) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 80999653353768227677749252) (lf 918828891312324652) (lf 936833390257373210) (lf 80999653353768227677749252)) (node (lf 1387172460461588500) (lf 119853881704488) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564352199) (lf 9150539935839179931724) (lf 14564352199) (lf 14564352199)) (node (lf 208915397509228) (lf 134705745313866) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801187861) (lf 13422878792) (lf 855774093314965540) (lf 46732801187861)) (node (lf 4362592289) (lf 1116987273641803820) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034767) (lf 1130480481410842632) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 936823494652723208) (lf 3162395) (lf 3162395))) (node (node (lf 122058542669978) (lf 1026906483658752028) (lf 999907981276201030) (lf 122058542669978)) (node (lf 1477229061658451976) (lf 7822284278442500816950) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 13208400242012121219110) (lf 936830094608564244) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 891789696731103244) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487435) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 103365704188044) (lf 837769590141796392) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714439) (lf 8265060184905422045248) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 1130517866820010022) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 119856096297012) (lf 127555698114586) (lf 647185)) (node (lf 1107989974287311014) (lf 94565113954348) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526963769417) (lf 8265123246295321624660) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 1130534363252768862) (lf 17249018081) (lf 17249018081))) (node (node (lf 14564139157) (lf 14630838362) (lf 7969930278730879074340) (lf 14564139157)) (node (lf 1728707) (lf 12482723892) (lf 1728707) (lf 1728707)) (node (lf 53332287299617) (lf 134702523547656) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 7674593206973476683784) (lf 3309861) (lf 3309861))) (node (node (lf 6644097059) (lf 7527109337371195686940) (lf 8781560010671462629438) (lf 6644097059)) (node (lf 15638012041) (lf 8265096208204882935862) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266394310) (lf 138001997414422) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 828752500785184780) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1220741) (lf 954848891969896476) (lf 127553683800086) (lf 1220741)) (node (lf 7449600047) (lf 1008908577555300392) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1008911876761583680) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 138001461477438) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 918834388870463542) (lf 972868784883023904) (lf 1695919)) (node (lf 1126004373065261210) (lf 8412580083304722071596) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 8486511200076538052698) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 666607513789169672) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 1138794) (lf 127555698212902) (lf 120407194837147)) (node (lf 14295834757) (lf 1008918473160097844) (lf 14295834757) (lf 14295834757)) (node (lf 1153045214564942032) (lf 666609718516678668) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260721) (lf 7969849198544423469064) (lf 3260721) (lf 3260721))) (node (node (lf 88253503491431971867082756) (lf 8265042150715703230492) (lf 1044953874362466378) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 126456051843126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1130512368456482842) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 972878683977744396) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490004101) (lf 109960223064104) (lf 118759604551702) (lf 13490004101)) (node (lf 3691421747) (lf 109958276907048) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 954873079279550536) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 1130522266477199422) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 114358941221000) (lf 1026922978950807610) (lf 972886377069330464) (lf 114358941221000)) (node (lf 1432179870104240174) (lf 8265096202707324796972) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 9224371956933029675210) (lf 9150621011627589025888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 972852292208476168) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 85769020833820) (lf 111063023042602) (lf 1279039888305635340)) (node (lf 12027736542807803314182) (lf 125351439925300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007331) (lf 1103496267310956556) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 666609712812425228) (lf 3244351) (lf 3244351))) (node (node (lf 88859811084653856798556166) (lf 1008892085552283676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254455284244492) (lf 109963645616186) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 15906676941) (lf 138002265882656) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 972858889278242836) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 828747003763834900) (lf 90117)) (node (lf 127005875364007) (lf 125354795368476) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 112162668904506) (lf 13758980237) (lf 13758980237)) (node (lf 7449960551) (lf 138004682096672) (lf 7449960551) (lf 7449960551))) (node (node (lf 221195) (lf 9329000488) (lf 936857579513495574) (lf 221195)) (node (lf 3959840787) (lf 1026932871938015272) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369429) (lf 9150593976835685220424) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812360920) (lf 1103496271203270726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10403094675) (lf 900825483422728199) (lf 127557845057568) (lf 10403094675)) (node (lf 106115691405471) (lf 981879283881033772) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1035953265735155812) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 828747002958528520) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 7379472334386467536924) (lf 127556636950570) (lf 121506572230797)) (node (lf 15503794375) (lf 868404) (lf 15503794375) (lf 15503794375)) (node (lf 1603345246266892324) (lf 134705744805900) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3408193) (lf 7010429357724455305228) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3375485) (lf 7674593213570546450452) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 100059182432296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 126456320278586) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 1103512761596231716) (lf 1007715) (lf 1007715))) (node (node (lf 112710479126669) (lf 94567328989228) (lf 7969732114849716273178) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 125351439925288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 1008918473831350348) (lf 16577716423) (lf 16577716423)) (node (lf 2105589) (lf 972891876976427088) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 127554355019812) (lf 117108525670547)) (node (lf 1153027620231151800) (lf 954863182198259764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321435) (lf 74775045259272) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 828752500516749320) (lf 3391773) (lf 3391773))) (node (node (lf 1297071879269613584) (lf 7379517370382741323804) (lf 972891881070067792) (lf 1297071879269613584)) (node (lf 119311039013063) (lf 7822320307239519846454) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777095) (lf 134705744871444) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 6125012663782550487052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 85764591550471) (lf 7969930269934786052116) (lf 1409392645)) (node (lf 1062952877763625100) (lf 981884780365135912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1103512761730449446) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 9329000500) (lf 1044943975536443418) (lf 1302673)) (node (lf 136352328261814) (lf 7527091331768779194412) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 8412724220483030745172) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 6051162634893771505672) (lf 3195139) (lf 3195139))) (node (node (lf 118759605043336) (lf 15033171975) (lf 1071984265669754916) (lf 118759605043336)) (node (lf 14161633475) (lf 1008911876090232884) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 1103492968507588616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 127552475971592) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 9150422815860589019164) (lf 8781650082664010203198) (lf 15235080355)) (node (lf 8560262142083443769480) (lf 116560447045686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608659657) (lf 138003608223766) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359067) (lf 1044925282898968588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 85769020735495) (lf 936838887815544854) (lf 319495)) (node (lf 4362461225) (lf 954868679756480552) (lf 4362461225) (lf 4362461225)) (node (lf 1008921229187940496) (lf 125357211287616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 139277) (lf 100064887128118) (lf 15569600544) (lf 139277)) (node (lf 12685107357) (lf 7822320301741961707564) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7453151213295266594824) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 85765396955164) (lf 7453376409769309945894) (lf 6862900449933387776138)) (node (lf 15369674885) (lf 1117009263874179124) (lf 15369674885) (lf 15369674885)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 1044943974328483848) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642914) (lf 9150503880653881835548) (lf 1071984268622544976) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 7822284280641524072506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 138004279803930) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 7674737324360576057356) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 7969687075554907602964) (lf 548871)) (node (lf 1035927981531652230) (lf 10469851164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 9150539925943575281722) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902862) (lf 134702523777060) (lf 16040902862) (lf 16040902862))) (node (node (lf 1269899) (lf 327691) (lf 972891874627551254) (lf 1269899)) (node (lf 12550824099) (lf 1008922871206674472) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650886656020) (lf 1035937872572366920) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056315) (lf 138004280164422) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1026926277485690944) (lf 828753601907441700) (lf 14161240211)) (node (lf 7084410014100092207262) (lf 9150593961442522431532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305045) (lf 136354743648356) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 1044919785072312328) (lf 3326229) (lf 3326229))) (node (node (lf 990895282651873428) (lf 774704904928591900) (lf 130857453862954) (lf 990895282651873428)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1103473178103300116) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3473789) (lf 936849887495585812) (lf 1597575)) (node (lf 24741897609229) (lf 112155286732840) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 7822320312737077985344) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 138001058676774) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 100064618266676) (lf 1044926383350136858) (lf 112711552966797)) (node (lf 101717107957927) (lf 868392) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254427451590) (lf 9150611993433217990732) (lf 135254427451590) (lf 135254427451590)) (node (lf 2007277) (lf 1103512764549021776) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 116557561544788) (lf 972878685588357156) (lf 954848892909928580)) (node (lf 140750441906360) (lf 1035927976698888244) (lf 140750441906360) (lf 140750441906360)) (node (lf 14967070927) (lf 1130488177992351752) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 7674584199774221926408) (lf 3178785) (lf 3178785))) (node (node (lf 1297089473536073744) (lf 8264961085922410414108) (lf 127557845844056) (lf 1297089473536073744)) (node (lf 119310502125705) (lf 109963377180726) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 16844587030) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260753) (lf 7674539165976971395084) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000343173) (lf 774704907143184412) (lf 1044957169273520148) (lf 10000343173)) (node (lf 516143) (lf 100062672109608) (lf 516143) (lf 516143)) (node (lf 5436416017) (lf 116561118134336) (lf 5436416017) (lf 5436416017)) (node (lf 1859763) (lf 138001997414442) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1138740) (lf 8781623041275036631066) (lf 1433739)) (node (lf 11585104751532957909018) (lf 100067101294636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 123159530176596) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 7305541231908302716936) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 127554489237542) (lf 50031738724379)) (node (lf 14295867587) (lf 1116998268757737524) (lf 14295867587) (lf 14295867587)) (node (lf 141302345490649) (lf 1103500665089097736) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 936849886690279432) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 8043645193033766928412) (lf 7969930297422576746566) (lf 55528894275619)) (node (lf 58829040083011) (lf 8412724203990356328502) (lf 58829040083011) (lf 58829040083011)) (node (lf 136355080093924) (lf 137999044313114) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 7969741114352389636108) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 10469212171) (lf 936839987327189014) (lf 1630343)) (node (lf 368681) (lf 1035933474257109032) (lf 368681) (lf 368681)) (node (lf 5704933395) (lf 12885770304) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 891817187676307518) (lf 2040055) (lf 2040055))) (node (node (lf 5435957257) (lf 864793392096739386) (lf 118759604551712) (lf 5435957257)) (node (lf 864795044787617948) (lf 109962706092076) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696389844703002650) (lf 1117012562409242714) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 1044916486537379848) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 900805692213231644) (lf 1044943976341749798) (lf 8043618172539877081226)) (node (lf 1026937276696379524) (lf 1035947767908483124) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 1044949471886704648) (lf 3408183) (lf 3408183))) (node (node (lf 125355869642884) (lf 8486457122796149047324) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 8486367067296275890234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 137999849668640) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 8191327223218675843084) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 855765297221861396) (lf 286739)) (node (lf 2751782921) (lf 864785690750451752) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 119859250413626) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 24740957888517) (lf 837764098019508268) (lf 747682203089240090) (lf 24740957888517)) (node (lf 1387172460461703204) (lf 14227767336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832803989) (lf 136352864600136) (lf 14832803989) (lf 14832803989)) (node (lf 2056411) (lf 1130517869235929162) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 12885426187) (lf 7969741127546529169444) (lf 46732801122323)) (node (lf 864796144030826654) (lf 125355869110316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 138002266234954) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 101164196823048) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 864776894657495068) (lf 127556101013566) (lf 12819095707)) (node (lf 48933703852041) (lf 102266795671606) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 138001058529300) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 693631310174011404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 9060024331) (lf 1044939577087213588) (lf 1335443)) (node (lf 7315234829) (lf 125351036878888) (lf 7315234829) (lf 7315234829)) (node (lf 14966972619) (lf 9150485886046581620800) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1103492970520854566) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980976582794) (lf 112159246352436) (lf 936849887898239002) (lf 7527046286980976582794)) (node (lf 9076653869361651925158) (lf 900814488306352172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1117004865827848268) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 1103512765085892696) (lf 1941693) (lf 1941693))) (node (node (lf 1252030384766599174) (lf 1008926172627337306) (lf 1044943976207532068) (lf 1252030384766599174)) (node (lf 6644359235) (lf 981886979388424244) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 1103473177297993736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 828753600028393480) (lf 3326241) (lf 3326241))) (node (node (lf 2885984291) (lf 100066027552796) (lf 7969885257028256448574) (lf 2885984291)) (node (lf 14027399305) (lf 918834386655871030) (lf 14027399305) (lf 14027399305)) (node (lf 135805726941351) (lf 16844668950) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 855760899175350284) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 864776899690758172) (lf 101165404733462) (lf 11074117765)) (node (lf 7449468971) (lf 900822184887795752) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 9150566950839874437184) (lf 123709085556937) (lf 123709085556937)) (node (lf 991349) (lf 16443572266) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 918834384642424839) (lf 101166210138144) (lf 1695879)) (node (lf 105015911276699) (lf 102266124582956) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040025) (lf 126458065109076) (lf 2040025) (lf 2040025)) (node (lf 3350935) (lf 1044912088490803208) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426366930954) (lf 15435874315) (lf 936849888703545382) (lf 10404369013426366930954)) (node (lf 15369609417) (lf 1008916274136809524) (lf 15369609417) (lf 15369609417)) (node (lf 9445746397716005191888) (lf 138004279656456) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178801) (lf 1071957875511640072) (lf 3178801) (lf 3178801))) (node (node (lf 55528894308389) (lf 9150449837458353291292) (lf 1044953874094030918) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 123157516910646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 137999044395034) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 972854491231895564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 9328558120) (lf 111055640805398) (lf 9740205138888510980100)) (node (lf 335889) (lf 954873077803057192) (lf 335889) (lf 335889)) (node (lf 14295916739) (lf 9150503904843137646664) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 1130517868430622782) (lf 2023607) (lf 2023607))) (node (node (lf 9731940489) (lf 918836587893719098) (lf 972881979022753824) (lf 9731940489)) (node (lf 35738356211759) (lf 918828889097732140) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350171) (lf 9150612004428334268512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 101164196741128) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 8191327237512327004198) (lf 15944730714125)) (node (lf 56630151028807) (lf 1035951066443415604) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 1130512367516958732) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 1071984263790706696) (lf 3391803) (lf 3391803))) (node (node (lf 30239724199971) (lf 981870487788011548) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455284244554) (lf 7822320309438543102010) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7315693645) (lf 104461859536928) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 81366008119316) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 7305649324896429572116) (lf 1106053)) (node (lf 58827831894059) (lf 1035922479140667432) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 1026922976736215098) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 1103500666968145956) (lf 1007735) (lf 1007735))) (node (node (lf 81000833945388945089052676) (lf 954857688331354156) (lf 972862187813208090) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1117012562409111592) (lf 1499191) (lf 1499191)) (node (lf 14967054535) (lf 116561923440716) (lf 14967054535) (lf 14967054535)) (node (lf 2105595) (lf 138004280197194) (lf 2105595) (lf 2105595))) (node (node (lf 46732801122309) (lf 13422362635) (lf 891802890870800420) (lf 46732801122309)) (node (lf 175926223028256) (lf 11543593004) (lf 175926223028256) (lf 175926223028256)) (node (lf 1576312652513886286) (lf 1103463281693196296) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195163) (lf 972852292208558088) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732817) (lf 85769020932124) (lf 127556637884486) (lf 35736342732817)) (node (lf 14027399367) (lf 8265006136212335362102) (lf 14027399367) (lf 14027399367)) (node (lf 13208400238163494748198) (lf 1130517865612050452) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 936825693675896844) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 112159246352395) (lf 8191246162823429537812) (lf 1089541)) (node (lf 129754989961380) (lf 864791188308672552) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040845519) (lf 8412634137495366893632) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1103500667102363686) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 123151745187851) (lf 7305766421785276301338) (lf 647215)) (node (lf 1107989974220161190) (lf 1116987273641361452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054346960968) (lf 8412697198885266473044) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249018049) (lf 134706148212846) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139145) (lf 14630469643) (lf 1044949473765752868) (lf 14564139145)) (node (lf 1859779) (lf 900825483422728244) (lf 1859779) (lf 1859779)) (node (lf 1585320401457315920) (lf 138001058430984) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 7969741112153366380552) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 7822257242551085383708) (lf 7969930293024530235454) (lf 11208532131)) (node (lf 128107668971721) (lf 8412670160794827784246) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266394278) (lf 138002265882646) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178841) (lf 7010501415318493364236) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1351813) (lf 954848892238331932) (lf 114354578259990) (lf 1351813)) (node (lf 12819226791) (lf 1026922976333217832) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 9150593972437638709312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 138001998348358) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 127554489204768) (lf 7600842271574581133446)) (node (lf 1126003273486450842) (lf 864785693569187884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885013) (lf 1008926170412744794) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 6124985639985762959368) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 16644104312) (lf 1071957877524906022) (lf 102814874558611)) (node (lf 15369576581) (lf 112157300195380) (lf 15369576581) (lf 15369576581)) (node (lf 1153045214564909264) (lf 1103463281961631756) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 1044939576281907208) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 8412616103305648078876) (lf 1071984268219891786) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 12214681654) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 999900281742016524) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490069641) (lf 109960491499560) (lf 122058139484182) (lf 13490069641)) (node (lf 3959857203) (lf 1117002666804314152) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 116561655005256) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 1130525565012131902) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 102263910383674) (lf 127556636950560) (lf 1204243)) (node (lf 1432179870104207406) (lf 954857686116761644) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 9224371956933029675162) (lf 126458870415456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 127552475807752) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1116978477548240924) (lf 15570763818) (lf 1279038238836817932)) (node (lf 12027736546106405347334) (lf 1117018059967332404) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1035953273856082082) (lf 936825696562053132) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 6051198665889813790732) (lf 3277119) (lf 3277119))) (node (node (lf 88859811120685952419553286) (lf 9150593952646429409308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432139) (lf 8265060181606887161914) (lf 14027432139) (lf 14027432139)) (node (lf 15906676909) (lf 138002668584992) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 127553281114132) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 7010456383720266088468) (lf 155653)) (node (lf 819750800901554310) (lf 1035913683316555804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832771277) (lf 8043735281518988918842) (lf 14832771277) (lf 14832771277)) (node (lf 7449960527) (lf 1103473179177041956) (lf 7449960527) (lf 7449960527))) (node (node (lf 352267) (lf 136348502523944) (lf 127556636950550) (lf 352267)) (node (lf 12550856883) (lf 112157300195368) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650886656082) (lf 123158724870216) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 9445854497302812360888) (lf 1130517868967493702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 918839886428602432) (lf 127558247759904) (lf 12013707411)) (node (lf 106115691372703) (lf 9150566939844758159404) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 126459138850916) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 7010456377123196321800) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 8043555121041219354652) (lf 127556905418794) (lf 103914386137229)) (node (lf 15503777987) (lf 16643981364) (lf 15503777987) (lf 15503777987)) (node (lf 15638241507) (lf 1130534357749841932) (lf 15638241507) (lf 15638241507)) (node (lf 3440961) (lf 7305577262904345001996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3391869) (lf 891794094777778196) (lf 1138823)) (node (lf 1417261) (lf 102258474123304) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 12483117114) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 1130534359360454692) (lf 1007699) (lf 1007699))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 828753601236353050) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 1117018059967332392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621060294) (lf 9150593979034708475980) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105581) (lf 1130525566220091472) (lf 2105581) (lf 2105581))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 855785095276511268) (lf 10537312389)) (node (lf 1153027620231151800) (lf 981884780365135924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025195727) (lf 137997836271624) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 7010501413119470108680) (lf 3440925) (lf 3440925))) (node (node (lf 1297089471455658000) (lf 7527091322972686172188) (lf 999913478834339920) (lf 1297089471455658000)) (node (lf 128107132035271) (lf 8043681236124437119030) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 138004279754772) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 693631311247785996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 85770966990876) (lf 1044949472692011028) (lf 2483134469)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 8412670166292385923136) (lf 5436448841) (lf 5436448841)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 136348770959412) (lf 7969903251635556663322) (lf 1433745)) (node (lf 1531963) (lf 8264961094718503436332) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8486511196778003169364) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 6124949611188743929864) (lf 3219847) (lf 3219847))) (node (node (lf 14497022088) (lf 15033491552) (lf 101166210170918) (lf 14497022088)) (node (lf 15235375299) (lf 1026926274868150324) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 1130514566271811592) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 855785093397463048) (lf 3326247) (lf 3326247))) (node (node (lf 1017911383462019235) (lf 102265050841116) (lf 1071984267414585406) (lf 1017911383462019235)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 16443572246) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391835) (lf 747674506776330252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 85769020735499) (lf 972867685371379734) (lf 581639)) (node (lf 385065) (lf 981890277923356712) (lf 385065) (lf 385065)) (node (lf 1728595) (lf 9150620994035402981440) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 16443572408) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 108863999754272) (lf 5435957261)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 125358956118106) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 7674512142180183867400) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 819740897712603164) (lf 7674737338654227218470) (lf 8043492070650799079562)) (node (lf 1026937276964864194) (lf 14227767348) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 6778806339) (lf 137998104789004) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 7674755336560062316552) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 112160655638556) (lf 1044957173836922968) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 8043645209526441345082) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893035) (lf 1130534358689366042) (lf 893035) (lf 893035)) (node (lf 3391845) (lf 1044943974596919308) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 1044919785877618708) (lf 155659)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738445) (lf 116560715481146) (lf 14832738445) (lf 14832738445)) (node (lf 16040902830) (lf 138001058660388) (lf 16040902830) (lf 16040902830))) (node (node (lf 1663115) (lf 94567328546860) (lf 127557308121110) (lf 1663115)) (node (lf 12550824083) (lf 1026937269984591912) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 126457259802696) (lf 14295916693) (lf 14295916693)) (node (lf 1007723) (lf 1103512763877933126) (lf 1007723) (lf 1007723))) (node (node (lf 945853788618653843) (lf 105560230330375) (lf 7010510435711887654948) (lf 945853788618653843)) (node (lf 864796144299327662) (lf 123156845821996) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305037) (lf 15435907174) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 8781343808202534502408) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873420) (lf 9150359765465805717532) (lf 891817192172601406) (lf 990895282651873420)) (node (lf 48933703852103) (lf 8264979114614571089974) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1130494775867523092) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 8191020978444014092300) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3506557) (lf 127555698065428) (lf 1204363)) (node (lf 59926403964965) (lf 116553870114856) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 8265042170506912530496) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 100064886702132) (lf 101165404864538) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 16643981352) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830153926) (lf 125358016593996) (lf 135254830153926) (lf 135254830153926)) (node (lf 2007261) (lf 1130534362313244752) (lf 2007261) (lf 2007261))) (node (node (lf 1252030384766599174) (lf 1117009264881107028) (lf 127555698196516) (lf 1252030384766599174)) (node (lf 1597507) (lf 100062672109620) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 137997836353544) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 7969732104954111623176) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516209168) (lf 8412535038512355262492) (lf 127558248497246) (lf 10625756967207516209168)) (node (lf 128106595147913) (lf 7822338321638029361206) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526567) (lf 134701180551190) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 7969687071156861091852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 85771235524636) (lf 1071984264596013076) (lf 11074084997)) (node (lf 909359) (lf 1116992771199516712) (lf 909359) (lf 909359)) (node (lf 101553310987325458780586000) (lf 8265123235300205346880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 138002265882666) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 837769595577647158) (lf 747687700647411744) (lf 1695883)) (node (lf 11585104749883086422042) (lf 7084387488397454164012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843417) (lf 1026937270387376212) (lf 1843417) (lf 1843417)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707987) (lf 15301640203) (lf 855785095410728998) (lf 50031738707987)) (node (lf 15369609411) (lf 12885426228) (lf 15369609411) (lf 15369609411)) (node (lf 141302345490641) (lf 1130522262853320712) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 972878683709308936) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 8265006121918684200988) (lf 8191291226307494019142) (lf 29140078370853)) (node (lf 58829979623499) (lf 8486511180285328752694) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 1130493676758532122) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162463) (lf 1044926382410612748) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1122313) (lf 10470121500) (lf 972868784883023894) (lf 1122313)) (node (lf 532525) (lf 105560230330408) (lf 532525) (lf 532525)) (node (lf 6107586579) (lf 136352327729216) (lf 6107586579) (lf 6107586579)) (node (lf 16712130743) (lf 1130512370872401982) (lf 16712130743) (lf 16712130743))) (node (node (lf 270353) (lf 864793387331960843) (lf 122058139484192) (lf 270353)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 14630600794) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 693629111150755848) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 918820090991149084) (lf 1044946175365038118) (lf 1286173)) (node (lf 1026937276964814980) (lf 119853881704500) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 7181459523) (lf 137998104870924) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 8781587002582412951560) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 954848890023739420) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 864793390150582330) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 16844668960) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 1044953870201716748) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 891794094777696276) (lf 548883)) (node (lf 2751766537) (lf 918828887084204072) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 8412724206189379584058) (lf 5436465227) (lf 5436465227)) (node (lf 909393) (lf 1103496268921569316) (lf 909393) (lf 909393))) (node (node (lf 42334217674757) (lf 864785695515344940) (lf 84665214173210) (lf 42334217674757)) (node (lf 1387172460461703188) (lf 1008926169741606952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003002018649834406036) (lf 8486457149184428113996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 1130522267282505802) (lf 2056379) (lf 2056379))) (node (node (lf 29139004465157) (lf 954873081225707592) (lf 1044926384021225508) (lf 29139004465157)) (node (lf 860289795624386718) (lf 1035922479409578028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 134704670924888) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 891787497707929608) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 900805692213329948) (lf 936857586492899398) (lf 14966579355)) (node (lf 1477229061658452038) (lf 7379562420672666271798) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 61029808136231) (lf 1130507970007253012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 738667307118805004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 94567060045835) (lf 7453376399873705295892) (lf 1597587)) (node (lf 59926403915789) (lf 136347495333928) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 109964048269376) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 112159514787892) (lf 972878684917268506) (lf 7527046286980775231620)) (node (lf 1107989974287311026) (lf 918828887084269612) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526963769429) (lf 13691076684) (lf 66526963769429) (lf 66526963769429)) (node (lf 1810621) (lf 1130534362850115672) (lf 1810621) (lf 1810621))) (node (node (lf 12416360585) (lf 119856096428122) (lf 7674755351953225105444) (lf 12416360585)) (node (lf 1630403) (lf 1008908577555300404) (lf 1630403) (lf 1630403)) (node (lf 53332690018337) (lf 1130494775062216712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 7305658325498614562824) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 7084387479601361141788) (lf 1044943977952362558) (lf 2886000675)) (node (lf 15638143177) (lf 112162400469046) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 16845832214) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 936825693675978764) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155205) (lf 900805696441352220) (lf 891797393312530454) (lf 1155205)) (node (lf 4228243495) (lf 954865381221548072) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 119859653066816) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 16846225450) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 918834388602028086) (lf 891803990382395424) (lf 1433759)) (node (lf 1126004373065261234) (lf 8043645201829859950636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136904298930389) (lf 14227947604) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 666607513118081032) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426299748362) (lf 136348770959466) (lf 972878685722574886) (lf 10404369013426299748362)) (node (lf 13758963845) (lf 1117002666804314164) (lf 13758963845) (lf 13758963845)) (node (lf 1013431976714764496) (lf 1103512759717183496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 7305766411889671651336) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 105563585773596) (lf 1071984267951456326) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1026920777712959542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 138001058578458) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342687) (lf 127552744407052) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760605864921497911300) (lf 102263909990440) (lf 15569600534) (lf 79791760605864921497911300)) (node (lf 11215908652483279650832) (lf 1008916274136809512) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14295916691) (lf 112163608428616) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 972881980969123902) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 981886982677020730) (lf 1071961172301299744) (lf 14026940557)) (node (lf 34638576148527) (lf 9150503889449974857772) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 125359358771296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 891787497707847688) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1026906483658653724) (lf 1044953871946547238) (lf 18143888187405)) (node (lf 12027628456416746422278) (lf 1117015860944044084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 1130514566540247052) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 666609712141336588) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 119857237147676) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 8265042167208377647162) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 138001460477984) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 891794094777614356) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 7674584206371291693076) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 94565113888808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150611983537613340730) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 981879282806915079) (lf 6125057707475405668378) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 14630469672) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716441) (lf 8486484170782192386124) (lf 16577716441) (lf 16577716441)) (node (lf 2056429) (lf 1103512764146368586) (lf 2056429) (lf 2056429))) (node (node (lf 10182981046450943836164) (lf 954875280517398604) (lf 909817289648717860) (lf 10182981046450943836164)) (node (lf 106115691421881) (lf 136350985551916) (lf 106115691421881) (lf 106115691421881)) (node (lf 1576312652513886286) (lf 1130484879457419272) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3244315) (lf 127552475889672) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777233) (lf 1116978477548339228) (lf 936859785516154954) (lf 53328528777233)) (node (lf 14564270279) (lf 8412580088802280210486) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777123) (lf 1103500665894404116) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260747) (lf 972854491231731724) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 1044943975133790228) (lf 872488965)) (node (lf 129753983254668) (lf 900819985864507432) (lf 129753983254668) (lf 129753983254668)) (node (lf 1712209) (lf 918839884214009920) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1130522264866586662) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105863934033926) (lf 123154631229492) (lf 7969849208440028119066) (lf 9961593105863934033926)) (node (lf 12953526455) (lf 11543150636) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956297300) (lf 8486484175180238897236) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 17248821441) (lf 138004683096174) (lf 17248821441) (lf 17248821441))) (node (node (lf 12349243528) (lf 14630871130) (lf 8191327236412815376420) (lf 12349243528)) (node (lf 13624729795) (lf 918839882200645684) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315872) (lf 1130507969201946632) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 1044926382142177288) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 8043618171436002656284) (lf 1044949475510583358) (lf 12013838499)) (node (lf 119311039013001) (lf 8486457137089800208438) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076843046387410583718) (lf 138002668584982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227993) (lf 7453223273088327909388) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1105927) (lf 1008892084880637959) (lf 118753161642006) (lf 1105927)) (node (lf 16040452263) (lf 102261695397928) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 123158187999296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 138002266783818) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 981884783653765174) (lf 12348375072) (lf 1187857)) (node (lf 1126004372998078618) (lf 9150449846254446313516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272265) (lf 9150593986731289870426) (lf 15101272265) (lf 15101272265)) (node (lf 3383707) (lf 828743704423596040) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 16643981323) (lf 7969849215037097885734) (lf 120407060603027)) (node (lf 15369674957) (lf 1117004865827602484) (lf 15369674957) (lf 15369674957)) (node (lf 1153045214430691536) (lf 666609718919331852) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375413) (lf 7674737322161552801800) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 9150485866255372320796) (lf 8191327260602071187536) (lf 125905692565667)) (node (lf 120410416455883) (lf 136351656640566) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609034) (lf 1130517866014703642) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 127555697999884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900799099506311300) (lf 119856096297000) (lf 15570763798) (lf 900799099506311300)) (node (lf 3557187603) (lf 13422362664) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144792) (lf 138004280098878) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 936859778536783904) (lf 1543675923)) (node (lf 1432179320012849198) (lf 9150539918246993887276) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9224371956933029609626) (lf 1117015860944126048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 6051225685288554807304) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 10469310492) (lf 909831583300042794) (lf 1279039888305586188)) (node (lf 12027736546106338197510) (lf 15301640244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 6124985642184786214924) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8412634134196832010298) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 134704670638112) (lf 15906480301) (lf 15906480301)) (node (lf 3506539) (lf 6051225691885624573972) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305604288900155785236) (lf 286725)) (node (lf 1035923583015338118) (lf 126454307012636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906513101) (lf 8265096210403906191418) (lf 15906513101) (lf 15906513101)) (node (lf 7449960495) (lf 1130494776941264932) (lf 7449960495) (lf 7449960495))) (node (node (lf 614411) (lf 136348770959400) (lf 936859778536783894) (lf 614411)) (node (lf 12282388643) (lf 13690830888) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 1026930673317609544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445854497302812229816) (lf 1130525565549002822) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161191059) (lf 981890281211904064) (lf 130857453862944) (lf 14161191059)) (node (lf 105015911309487) (lf 119858310889516) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 1117018059967381604) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 7305604282303086018568) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 8264916049926136627228) (lf 127557308121130) (lf 846763051944411276)) (node (lf 15503843527) (lf 7084387493895012302902) (lf 15503843527) (lf 15503843527)) (node (lf 15906676963) (lf 1130488178797658132) (lf 15906676963) (lf 15906676963)) (node (lf 3506497) (lf 7453151215494289850380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204359) (lf 3416479) (lf 127553281277972) (lf 1204359)) (node (lf 3020251173) (lf 105557411659816) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 136351925076026) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 137999849701414) (lf 1007667) (lf 1007667))) (node (node (lf 95118293049477) (lf 11543830572) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 15301640232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060287918278) (lf 123158993305676) (lf 122060287918278) (lf 122060287918278)) (node (lf 2105565) (lf 134705745363024) (lf 2105565) (lf 2105565))) (node (node (lf 14295474325) (lf 13690830859) (lf 891813892295540772) (lf 14295474325)) (node (lf 140750441922748) (lf 1008906378532012084) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321423) (lf 1103466580228128776) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 7305649318299359805448) (lf 3490077) (lf 3490077))) (node (node (lf 1297089473536073756) (lf 7822239228152575868956) (lf 127557308973136) (lf 1297089473536073756)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805324288199) (lf 1130534358286712852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 828747003226963980) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 85764591550475) (lf 8191327227616722354196) (lf 2483200005)) (node (lf 385067) (lf 1026920777309929512) (lf 385067) (lf 385067)) (node (lf 6510223437) (lf 954868681233039424) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 16845832234) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 425991) (lf 1044949473094664218) (lf 1695889)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777877) (lf 1008922871877861460) (lf 1777877) (lf 1777877)) (node (lf 3227907) (lf 630578717441228808) (lf 3227907) (lf 3227907))) (node (node (lf 118759605043336) (lf 15033171979) (lf 891803990382428198) (lf 118759605043336)) (node (lf 14295834819) (lf 1035933474257109044) (lf 14295834819) (lf 14295834819)) (node (lf 123710025212113) (lf 1103496267042521096) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 891813890416492552) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 7379562406379015110684) (lf 1044946177512521798) (lf 1351717)) (node (lf 58829174317131) (lf 9150566945342316298294) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835899593) (lf 16846225430) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440987) (lf 828753600296828940) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 85771235967004) (lf 101166210138134) (lf 1122439)) (node (lf 532527) (lf 1008911876090232872) (lf 532527) (lf 532527)) (node (lf 6107603027) (lf 126456722931776) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 16846225592) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 111063023042592) (lf 2214731785)) (node (lf 12953559197) (lf 900814490588217388) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 7969660047360073564168) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 837755296490520604) (lf 7969885243834116915238) (lf 8043618172539944263818)) (node (lf 954875284611940484) (lf 1008926169741606964) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 1044946173351772168) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 8265096193911231774748) (lf 1071984269159415896) (lf 125355399856260)) (node (lf 981897982156300426) (lf 8265006138411358617658) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 134701180551200) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7969903243938975268876) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 81366679289876) (lf 286731)) (node (lf 2751782949) (lf 94561490010152) (lf 2751782949) (lf 2751782949)) (node (lf 15906480269) (lf 8265123232001670463546) (lf 15906480269) (lf 15906480269)) (node (lf 16040706222) (lf 1130507971080994852) (lf 16040706222) (lf 16040706222))) (node (node (lf 1155085) (lf 819749699241558060) (lf 127557845057558) (lf 1155085)) (node (lf 837769598262853778) (lf 116555346772008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832836821) (lf 1117002666804592712) (lf 14832836821) (lf 14832836821)) (node (lf 1007707) (lf 1130534361642156102) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 105562445267008) (lf 7305658340891777351716) (lf 1220629)) (node (lf 864796144299327646) (lf 1026915280154820652) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101304989) (lf 136354877866086) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 738665108095631368) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 936853188446388286) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 8486340043499488362550) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 137998641741844) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 1044916486805815308) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3539325) (lf 7305766418486741418004) (lf 1335435)) (node (lf 3020201997) (lf 119852807651368) (lf 3020201997) (lf 3020201997)) (node (lf 16040730831) (lf 8412616123096857378880) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 1103490771497566246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7526974222789667537028) (lf 102263909990452) (lf 972862187813290010) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 819749693805723692) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 1035940071595622476) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007229) (lf 1103503968992739416) (lf 2007229) (lf 2007229))) (node (node (lf 152833659912198) (lf 14228185172) (lf 1044939578160955428) (lf 152833659912198)) (node (lf 5033746499) (lf 12214255668) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 1103472077786349576) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 1044925282630533128) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 8486322014807327686684) (lf 130857454469230) (lf 1335331)) (node (lf 14564335817) (lf 8043699250522946633782) (lf 14564335817) (lf 14564335817)) (node (lf 127008828350631) (lf 137999715434518) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 76968632778764) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122437) (lf 819740903148535836) (lf 84664543035414) (lf 1122437)) (node (lf 3154468903) (lf 12214255656) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 8412697187890150195264) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056518695862450) (lf 138002668585002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 864791188308672523) (lf 936838887815544864) (lf 1302663)) (node (lf 105016045559963) (lf 8043618180232095678508) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885001) (lf 125358553464916) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 7674476113383164837896) (lf 3318163) (lf 3318163))) (node (node (lf 10404224881745549475850) (lf 1117019160485757030) (lf 891813892429758502) (lf 10404224881745549475850)) (node (lf 15369674947) (lf 918844280247222324) (lf 15369674947) (lf 15369674947)) (node (lf 123709890961617) (lf 1130525561388253192) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260715) (lf 999900281473581064) (lf 3260715) (lf 3260715))) (node (node (lf 55528357437477) (lf 8412580074508629049372) (lf 1044949476047454278) (lf 55528357437477)) (node (lf 58829979639883) (lf 1008906379203444790) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1130494776270176282) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211615) (lf 101164465340428) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40134926016521) (lf 94567060045864) (lf 127554489204758) (lf 40134926016521)) (node (lf 4362412049) (lf 1116998268757737512) (lf 4362412049) (lf 4362412049)) (node (lf 1745107) (lf 7822338331533634011208) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 1130514569895690302) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 864793392365174842) (lf 15570763808) (lf 5436088337)) (node (lf 35738356244535) (lf 8265060173910305767468) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388194831515674) (lf 136354072559706) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 74768938352648) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 954848888546983964) (lf 7969930279830390702118) (lf 18143888236565)) (node (lf 1026937276964864132) (lf 1117012562409111604) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 106993846205060452603936802) (lf 134702523580428) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522871) (lf 1044953869933281288) (lf 3522871) (lf 3522871))) (node (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9150449853951027707962) (lf 44535388921869) (lf 44535388921869)) (node (lf 893005) (lf 16443179040) (lf 893005) (lf 893005)) (node (lf 3359079) (lf 1071984264059142156) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 936830091722489876) (lf 548899)) (node (lf 1333088032240467976) (lf 1008900880973791272) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465223) (lf 9150593969139103825978) (lf 5436465223) (lf 5436465223)) (node (lf 893009) (lf 936838890701586468) (lf 893009) (lf 893009))) (node (node (lf 42334217805837) (lf 864785695783780396) (lf 855768595756744730) (lf 42334217805837)) (node (lf 11363716796102272647188) (lf 1026940568519524392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967054547) (lf 954875278302806092) (lf 14967054547) (lf 14967054547)) (node (lf 1007725) (lf 1130525565817438282) (lf 1007725) (lf 1007725))) (node (node (lf 46731190509573) (lf 109960491778120) (lf 101166075953188) (lf 46731190509573)) (node (lf 1581121) (lf 126455380754476) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 138004682154094) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 909801896485847048) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 1008892084880834588) (lf 972886383511928902) (lf 14966841503)) (node (lf 1477229061188665352) (lf 7527136373262611120182) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 13208400242012121219142) (lf 1130514567077117972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 76968632696844) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 100064886702087) (lf 7674737328758622568468) (lf 1597603)) (node (lf 130303739076749) (lf 426024) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 7822338327135587500096) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1103496269055787046) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 116557561364532) (lf 999900282681540634) (lf 385041)) (node (lf 1107986675685277862) (lf 1008900880973856812) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426865737) (lf 136353133035596) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445858999802391134396) (lf 138004280361054) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14563844233) (lf 1117012563684425818) (lf 1044946175230820388) (lf 14563844233)) (node (lf 1663171) (lf 1116994970222805044) (lf 1663171) (lf 1663171)) (node (lf 53332689952801) (lf 137997836435464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 7379535384781250838556) (lf 1044946176975650878) (lf 3422871587)) (node (lf 14564270217) (lf 8043735279319965663286) (lf 14564270217) (lf 14564270217)) (node (lf 135805189808295) (lf 138001460477974) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 972854491231813644) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 900805696709787676) (lf 972862187813158934) (lf 11074183301)) (node (lf 7449468967) (lf 981886979388424232) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 8412724209487914467392) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 138004682096682) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 918834384642424843) (lf 936839987327189024) (lf 1695903)) (node (lf 9224227824150620029082) (lf 8265006130714777223212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 136353669906516) (lf 15101272277) (lf 15101272277)) (node (lf 3482023) (lf 5682263782215928414216) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 868363) (lf 999900283486847014) (lf 102815008792731)) (node (lf 15369674953) (lf 13422362676) (lf 15369674953) (lf 15369674953)) (node (lf 1153045214564942040) (lf 1130534357481406472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 7674701293364533772296) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275589) (lf 7822320292945868685340) (lf 1044949476315889738) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 125356540198966) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 1130507970409906202) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408225) (lf 936849886958714892) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152083120300038) (lf 105562176487464) (lf 114361557975062) (lf 9740205152083120300038)) (node (lf 1466419) (lf 1035937872303685672) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 8265096218100487585864) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 1103500668712976446) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940553) (lf 1008908577555300359) (lf 936857579513495584) (lf 14026940553)) (node (lf 11732417495893935570990) (lf 112161729380396) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610245001371) (lf 1035951066711900256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 936823494652641288) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 1035913683047612444) (lf 1071984265803972646) (lf 1279039888305635348)) (node (lf 98531217785703672605851654) (lf 15033172020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 936825696159399948) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 5682263784414951669772) (lf 3522875) (lf 3522875))) (node (node (lf 88858040197222780681601030) (lf 8486511165991677591580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254455082893324) (lf 8412616119798322495546) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7315497005) (lf 138001997414432) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 936830091722407956) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 828753600833699860) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1116987273641295912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 125356808634426) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 134705745002532) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 981879286095626284) (lf 738675004102967322) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 123152416636968) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667271) (lf 981896876067078220) (lf 16577667271) (lf 16577667271)) (node (lf 2056413) (lf 1130534361910591562) (lf 2056413) (lf 2056413))) (node (node (lf 10537312403) (lf 981896878281670732) (lf 936838887815594020) (lf 10537312403)) (node (lf 141300197744825) (lf 900819985864507444) (lf 141300197744825) (lf 141300197744825)) (node (lf 192420978090062) (lf 74774642606088) (lf 192420978090062) (lf 192420978090062)) (node (lf 3277083) (lf 1071931485487104008) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293661) (lf 10469408796) (lf 999910180299456586) (lf 53330676293661)) (node (lf 15638012103) (lf 105565330604086) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643271) (lf 1130522263658627092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 127552744243212) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 9329000455) (lf 7674755343157132083220) (lf 1409359877)) (node (lf 129754989961356) (lf 918834384642424872) (lf 129754989961356) (lf 129754989961356)) (node (lf 53331750412361) (lf 9150503900445091135552) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 125353386082356) (lf 1044939577489866778) (lf 1187979)) (node (lf 16711622839) (lf 7084369473998944649260) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956297288) (lf 981901274113589332) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141303889002688) (lf 5460866824533992112136) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14496727176) (lf 123154631311456) (lf 1044953871812329508) (lf 14496727176)) (node (lf 14161600707) (lf 954868679756480564) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457250336) (lf 1103490769484300296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 101164196904968) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 8264979100320919928860) (lf 1044953873557159998) (lf 15235063971)) (node (lf 128107132035209) (lf 954863183674900534) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870067985174806694) (lf 134704670638102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 7674584201973245181964) (lf 3277145) (lf 3277145)))) (node (node (node (lf 73735) (lf 1008892084880637963) (lf 90162772344854) (lf 73735)) (node (lf 16040583343) (lf 1116994970222805032) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1026926275271098432) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 134704134553680) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 1008906381418037302) (lf 108856349114400) (lf 1140957193)) (node (lf 12953559227) (lf 105564659515436) (lf 12953559227) (lf 12953559227)) (node (lf 16711950553) (lf 123159932829786) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 7010429355525432049672) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 16644137080) (lf 1044939578295173158) (lf 120409073885339)) (node (lf 14295867525) (lf 13690830900) (lf 14295867525) (lf 14295867525)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7969885227341442498568) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 109961632350236) (lf 1044953874765119568) (lf 125905692565637)) (node (lf 120410282221763) (lf 7379562422871689527354) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 1130522264061280282) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539297) (lf 7674701295563557027852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 123154362794024) (lf 936853181466918934) (lf 1138699)) (node (lf 3959873587) (lf 954875276826345512) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 119860189937736) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 1130534361105285182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 12483354682) (lf 972891874627551264) (lf 1812111379)) (node (lf 106115691405495) (lf 116559775957036) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224362949183415074970) (lf 15033253984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 6125012661583527231496) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 774704901304713244) (lf 1071961172301299754) (lf 86322065875085)) (node (lf 13490512067) (lf 15435874356) (lf 13490512067) (lf 13490512067)) (node (lf 1603345246266892386) (lf 1103500665357533196) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3350935) (lf 666609713483513868) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360931) (lf 1026906484061798428) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832738507) (lf 918836585679126586) (lf 14832738507) (lf 14832738507)) (node (lf 130307430383788) (lf 138003608223776) (lf 130307430383788) (lf 130307430383788)) (node (lf 3285391) (lf 6125012668180596998164) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee350869d047d029618786a10d3a08fc1878695018603141888317250a031c05f82250d421a6c34980a501ea03cc1f38ead0656355c74f82ad00be021c722824904264a3a95cc81f0f191e7605e86fb0d921e441ba46cd90421be2005c1510e361c7c36286cd0df21e7405e800b07a50c3e1878e68a56f1b04957c72b03494ab607692ac91531a8434d869511514ab60d192a7817a4a8e948872a9c4b1a5434981678116059a187ce57061e089c71282291b0a014c044824725461a543498e03255a355c957816d015a030c942816705360ab46f28dc91c8a04040da92a6a55f017c0768247010a4abc0cb81931d7237246f29287256b0404959c0bd0df64ac63648711025d4abe12380850d2a0c5418882ad062e39140da8440a55b014c04486a10d3e03cc0f080ad006604d40c592ab832649e2951c30f1cae0214350869f0d2a031406580d5048a096c72281b5044e08a47128d8500a602b40b692a3061a0c5c70184411aae078409a803324f2062a220c21301da018c0d1872b0e5e1b0436486f70e761b8c05e81f900ee164c1b984411d1e483c75652a3818a032c72b830f044e38941148d8500a602b412d8e45036a091406a829b25463722954c06303ee1cec36086df01d24a9c0028070a547014c0f0803324f2379408092a3254e04d46ab52a780c6084c09681f7254b1c4c3ff8740a5471a8434f818aa54304b403892998e1a4a5e40f86dea5171cb4382c8210e090c3e734928b14420c3c34a81e31c4a083c7229297055a0c52945d29925154a5e510830f04b6391410781e31c494a2e349889f113a395c322863b0186065c0c98eb91b923794080928b252d4a7e1f683d2a53b0ff41f3527b81f6040493d522f811a48ba94dc6cf0e854a6634986450c76065c0c98eb91bca139c94bce9f252b494425747f7904e1fda0f5c743017a1b3c37f41e383c600840f54987836a07da2cbc52f1d710c3e18789870b2d4a4e13a80bd0ea64a4640f86f6a51f1a4c07882750ea61b0437b80bd082a105c582528b9bca380c945928701061a8434f86950d26139c5818acf043626140a8818d03161c6c02880b10d8a1be405e80ef251b1024756528b82da05bc0b88da71b0a4a2602880aca50f1a4c211841f160b3a3c9288e9e930f1a5406780d10629165e1879285130e096c7228a2104263af46ab8e69009e01f409d85971609261e1878695062a065c0c989871aae288410982151c8a1b5471249879cd2380c6f28eb90d421a7c34d813b026a3ad42ab8da7031614d40b78986a50b1a54941c0c32503031418a480580d2096c36ac1bb04090c3e36a869b0c7618cc18782bf0d090c3e36a830f0d0239a236ec06904b606ec10346d59d7a1b5458e46d78dae201236ac30f0dba1b52454c0c510070cac18846d59636179457584cd161a112430c88030daa20548f746dd963612c41e085c31aae2c5c51086630ace19dc40886dd0fde084c2cc430f861e22a293fc023006e078293ec04f241922a64548b1ca4f749e46f24b05960a171c58e482390461a62582c69b0d2618ec319868306a60d2458c8b05114a2bd41f483cd1d3d49e634a86931a2f022c0b548a99d7a165e68b86450c762c6c4548aeb0b862c5c2b386630cf2204436e87ef0b2e0dc425548a98d262c1c34a8ad311523ad434f86450c6612dc57f849524c204840b4898f0296379293bc2ad1cd11dbe322863b09550c3e34d863b0c660afc343430d861e035418646db8db61dba93ac2cb0ee21b744088678a4bf497c3b852738382070c32740a385ce145405146d98db2206a938c6630ced49be0a58176a4db204c3afc8270ebd499634c853f24ca2092935c1bf00711e0636e8781063549a63c0876990621da2933c7b124cb209c3eb5263833e0c6a930c65f08de131c28981270929497e418875ca4630a543b0c69924621d82406c80d0c5d1ece40b87b28f8720c43e142d98d2a0b6292ec72524b7205c3b040a38146063292cc2e70d6d495e29d8463902a205c3ec445988b2031c2315255803e00d41b35253837a493290dc33d243549460468431067a0faa927c81f0ea50b6e34a82e105b5493634a82daa497030c063852ea49319ac344524785ca1ada922c38d1ec5490e035866f071149063c9923f8ffe1c4a91ec06b086248ee1c485a78b3e169c3275239819a034c01c52378bda48d632a858324671a643f39231902e20a20dfc1bd037e193a253c66f094e01ac2188388a45f10cc1f5522d8cd61a0a915c43b01b548a62868410a44f18f432484a8a44b19a434447cd903e1f325f7cadd05c22fba911c067077e01f2910c42d08c1487e34a8c24a43b019c1dc807ca437023421883e2895b12b431f84a6a4331a6c34f855ca42f15342a386b6a42b10b423080c30a5d484e6a284e71a9d484625484a70cde483a905c08d066e482a907c42b00d60e6c19a8388a41b019c07b83b300f9482e1fd842907c5482628a82e90d6d481e28a86b6a40b1a3c1e685e9240713a4900c6990f8647fe4188822a3fb194c33c858123f7204c3f2c8270fc947e632286370bfa47de28686b6a3eb1a3c1e684ee88a3114422b80daa3e7042c0b251f18c9218fc2de85b904ba08128f7c653097219f233dc6530cca19ea239c47308ea00e28f6c69104fe0bbc16451eb8bde0fca33bc6530ced47a622284491949) (ReplayFast.packedGroup 6 0x5fc0b4533784be4bbe217860e9c8f391c51052d59ba6176c6ed4e47a5aa002c05292ef1c56083c1098e0d1a76399c72388a9818622a2723d2971c8d4b5697786470c761a5412f92d5062a4cdc15b5213a42634aa99bc25f0c1a18ec32285b5095e4cd621d860ea5ab097c977863b0c8a035c0cb8613265a4b52999c2470492389a998c43b0a5d4c8e9918314a65f108c20f92fea65b16d4257532b81e64a72994c25f0c1d4c7e08192aaa5df4bbc364825f26464c7a993c1bb03c14a2606180c92511358e99393291abe05bc6b1532982ea05c46c353279b12372c0b98d64a63f1a5498f52fb8cb24bea992c69505820afc186532381ae183a990c4130c1d4c7e18a82bd06214bee13d92faa63b087c98dc0bd0d9a1d2a985c81f0e914bbe34a8a2115a6083c9858acb061a09fc1608b1d157a194c33292eea6170af41388ade9ad34c2c6b48d6ca63315242554d739ae600f4038528f8d2639349288e4a9b4f06d46d3928f15554c5e34983e71ae60fb498ac03d01354c4e0da859503f94b369668986a623203c39f530f82024b2a986c20f042634c2985c22f04523822984c72f260f203c37152ed80c6084c97646c980164c1c97b86c8a60f021471352f781da37aa364c00b1b6201840529301049a02f437d86c90e224bda982c29b25954bde97b930380c204ba980c6930842109497fce3524a238c2965c06125954bde07d810125ed4bf607880bca5f70a4c92f82caa5f320c43b852f7a556373a97ac0d7062935ce349808d24a20f9c6b983fd1d094bce07680e91a594bc632c92ef852649b433c4d69844e35a2976c03f00e14bae71a85951d014ba641086eca5cf0a6c4c351ff8c5e1a648ff8808a5cb03d402980aca5c720843a552cda59a1cfa970c06325ad4b7e37b881f0dd54a760448049015936be350869f0092012c0c7473b88524a72369c421084a3a02367c797017a1b4c38046c18e761d0c36086cf0dbe1e546d752dd8df602f296dc6151c9d36be6d78074a5b3203c3c852d7836a07e294ec0890d264a7296ac6a10d361a54323863b056e0cac1864803865e0df2362d2511d0d002e00580a50d8a200a969cdd924a2376a968c10125954b26038800502594a5e02692229c8f1854730475590421d526f8c08d0852036a362d2bb04b601a434a8693055a0c5410280c901ae065c0c98037035e06ec1f58df100c2110472392970d8a089c1148d68a52f09346fc8ddb25923a5a723c6a10d3e06343498d6d1c12374c6f68e4d1ca208bc0b884e7130937c606492971b65002e12d8069001606ec7238803814a1a8434d86951006065c0c9832b061a0a6c6f852cfa59e02f2731c80f0e2137c6220824d1b6a37c46ea8061020203b40968e63259f1c44966c80f0df5200e12d86a10d361a5440152cb817a1bec099c6c90e2204ca3adc6cf0eb54aa630a8ddc9b5f00241bb4441810602146e9400b84b61a8434d86950016110244ec81f0e19002e00580a5032e064c44e808504a64aa46d74e1d83a62af26d7cdaf1b9a37a470e92c981da109c963c06125694b06030804101ce4afe0389291817a4a4436f52a9814a096c005889d0366064c0cb80d70d421a7411d8069044e391c9544e639b6a398c030842701794aa604486930c2a36d473080610d8a4a7472e528d84b601a4723c2ad0409227612d8069040a0ab4723400b8d421a74044823b014a1a7c3498021006600dc955889d257e030c06b8197016202b41f5818b07da05b49468033255606bc350869d0476021412992a900c24b04005471f8ffe1c7a960c215044e1b1472e81351a891b1612980850d2610842ed8b03043e1d2c36286f9017a03b46e584e71bfd002e6e68de91c3a384c08080ed00154afe350825b0d361a5422052a98d421a7412d823b0d2a4a5c18a82ad1b694a5e01992ab006e1a4c06b819707d636bc6d48dbb1b86089c2ed84e716054a369468db2913b1a8434e823b014a22741568a211556391c947c6950432298244ec033255600dc01086a10d3a096c044823b0d2a1a4c1869285062a0c5c05880ad01ae065c1f6816d07d64a3c6d98dab1b8636bc6d48dbb049a0214076842709ce089c44e9292a51f0184946928f04a602147098df91d2e089c076842725254a3e2ed8aaaa51b37b46e98e511c9a03b412680830202002e21384e7001549ee1cd83689cd3164c1be430f855a0c32052c0a5061e1a8434e823a9b4f09240318695017a4a4c37d83170d920c3439f829b03ed029672b8085048e02940cb81931d7237246f28e03250e018407692b4814b1a8434d8695014a096c220c31506220ab419540a5a57e0c3c6d38d571cae39140318e69088205b402980a5011202bc1238085044a1a54954830d062e4a3c9465277a52e1cea6d3c44102da38946d38de49cd311040b68e251bca49dc72282131aae369e73481351c0605bc6d3527780d2096c0dd92770409165e12d82b68883380c34980ed2582036412d8e4500c611046ab92c7053639a409d8dc91d6a49ec096870d0d821cac0d285310a6a165a963d2c104b6391403180ed0d2a0c3418b81a31b921cac93d92c58d821c3409744419cae4b0412d8e45036a091c042869525520c3418b8440a553084c72b81b5048e0a6c9548dc8a587207c39d52c18d421a6c34a831506220af419552bfa5760c3a95ec8210e35)) (q (ReplayFast.packedGroup 6 0x30c02f812f0e1a207c375872b252a0694298845b07da102498a8d70a52b030c064816f02e236546b88051250f10240574ebd8dda1a5414d830d053e375c08080e700be05b475e935b03493af6350869f0dda063434a829b061a0a7c6eb81010332035c061805f0a6204bc386881f0dbe3af41c592951cf2126c736838f250d4a561c5853101ae030c29c92879ce6102422d4ebd81ce017c10980769b1b0c5c34a8e9b05360c34376805f1b9e38b4041810105de38ac6c6816d029e4ac438e4d8d8dda373c06180c90d3e1a6c34a89c502de05c40cf8d8d1ad630640288139015e10242ae4e9b81ce1bb402f878d1b9e020c9bd87130ffe1bf474d933301793a6e75e8e3f032e0c64716478d81ce084c12492a08ddb1bb4943819501ae035499792951d361e3294ac6930c7619140428087252a39323c6c1950326017c99d8e491bda039c3c680d701aa18ec3228259265a395a99dc06d25e6091c02f878d817a1e3499d805f0df6203c3888130a65f1e3499d81950326017c73d8dff1ca2039c0428251265e02f437b86fb103e203c395871106324e3a997c19501ae035434993171d2e494474384250c1e3ae298bc0d701aa10742108e871d723ade2da86128f1b1e340ca829b0dda38fc728814926e2035c06a80cf01921a4c1028eb7006e4b241f58eb90bb63a5a3c6c6ed0f1a4a1e71386ed02924dc406b80d5273e38d42ed860f1c893af6349932e8f1b035c06a878d1d37109c30792868f1b4cec0c98ebd0f1a1e443c9881f101e1ffc37586fb0e263a6c724931704a639fc9648e7c9d373af43c8880f0df6017c9ac8ded01ce3a6c72a8087259202f49d0c2591cad4d6675e8791101e1bec0a4937101ae035402f808504a202f40738e9b0bb64e4a704c6d51c113af675e8e9a9cd3035c06a80cf01921a4c737925107d639b401b832d1cd2083274dc29b032a035c06a80cf01921a4c31d8645040a082c01b83eb26b23a6a75ec29b02924dc406a80cf00be3af42ed820b1caa164c2d488031c951b5606a80cf0da93af614d80d5019e017c105859310064e8474785a91d794e862da92c91d154cee376814926e236c46d9939f1b76176c99d8dc8a73f035c064939d8d264e4619b83eaa677371c964c0d701aa233e2d286128ddb064c9648db704aa36ac07386ed0c8e18ec0f682bb02924dc402f86a10d360c9c1098319119e4e42964c06d25e6084c376933b04aa4a8602f92c90fa61d0c0fb8013000e4a82964c05f0dce1c549645367884e4a1a99dc6ed0326017c99d8df501ce4d9c038539b8d262f229cccdf924a237da9cbc05f02614e563ff877aa727183c701538f8192017c3498695025a068c07d938e8ddb05249b881950326035c06a80c900be1a4c9c9829f0dda37d473d81ef03e2039c72480850c1e39fc21385db017a39bc37d925107d6203c736832d0f220df2951c0bd254606aa9c9c14926e2064c02f86a10d3636ac6db80e704aa0c9c109831912264e466d581931b6e0c640ca8dc327221a549498db304322fc29c8c693083e108c6dd92511b711bb60c9805f053e4cec6fa80e700e21b7c370881f10421bdc38686ed262e093c724538f82da05a298bc19300be4c5c6ca80fd025d4e3620f80bca62f064c6fa80e7032a39ec06b80c900be1a4c34a9339020635c40b4808102da02f420f841908464c5c737538b9cc61c72366c019017a1b3436147518fa61d429c4d3891bc9384e1f58e12a7130b1c72b47978efe1e5a96fd2df01794e1e37c80bc861f1a54187538582da068a9c1d30903454a360dd928ca703015c993537f80be037c04c807326fb4c1c377537b820204b29bcc2c704394dde042821ca6a34d4405e53758d421a741205373887e14ea9b8caab0d2a30945c1865904f64dc410a8292a6e32aac3b88b4900da4db415e8c6b17060afc68886590d421a743b3878b103a09a433e8b1b096208fc99c813ea6df043c258813ea6db191c31d813d263e0ad2996d32d0c251dce4138772a6d7017c07381a3025a3756731872e96932aac5a48d871baa34ac10a82131b9a378c6e7805703764da62c681e69bab04d46ea46f58f5a1dfc37a53678dbe207c3868130a6cb1d443e986f296931a8434f810f0316372c3b88dd5057a2aac34586951692266c4e889c106324bec6eb820f055a373a5a4c69f021e1dc46ea82bd155618cc3229367092a09c49b28b48a6cf372c3b88dd5057a2aac09d8d2b0426373c1568dd7063231aa9b2c119188d4d8e40a8784a6c319e49afc6991026209c412535d83464d6e958872e8e8f201c3a353598b5212ba3b8c771249e4d2417686a10d360c9a9abc11919a94d5631d8645095d4d4e00f8049032205a29a8c7ff0df94d3e31d8645095149d63078dc88db31b643db446388c614f23b8d21f0ee22f6a3e2c8270f891dc613f868b0ee23444329866524e91dc613f8b830cb24d3c6358aab0d161a54165877110621d741608e591baa064c18a825b170638ac1078292a69f09c455547818f021dc240ac81710294d3637f80bc864b0af419247b1904e1ec29a5c65904f60a52927c317268e487a3a4c749249e09d29a4c69517da4d1e5ed82ef18d54d16111874d101e1cfc9a1d2d72683164c305533f84f60a4a99ece6f084239fa99cc08b0d261a5499c533b81161a4c34a803d007e35c46ca93398206) (q (ReplayFast.packedGroup 6 0x4ea473d869502660c541c782f91d2e0cbc20a805f1b1a0a6c02f87930ffe1c4c9bdd37b27354ea617c84391d0e0e3c197841501d6020c02f8e5104a202f437d880f0f2236361bb87798b26183217cc69309ce4ed406580d904be4ea417c8d8d1cdd0be69d493b501b2032c273814d01061a4c6c6825d048a036402f8e4d1c6a084c0da860b0b2607e439f880f0e9a1de410e826d05f14ea69da825d048a036406584e701061a4c9d4939100be3a4c71a80eb08324ee60da8213276f4d046b953b58c1e4ece31d8645087212ba6bace4d05da1a8434d869d0d2a03d46fc83271aea08fc9d7c22915994eb602f838f06f505360a5814d275a4ecc12f93af1cf54ece6e181330d2a4ebc73d831506220a6c18b936b1bfd4eb634993a727594ec61138e46a75b4eb4273814d029604cc34a939b1cde097c18a831105360c5c9b58df8a75f0b1c72853ad858e4ea29d5c2450c1d4ea627386931c9a4e9e046843527214e966c0873b1d4930866108e96a74739446b68e4f09ce1cec726413381d204ca9d0c6930d2a4e7e1638c128e031c0405e46ed858e1a54376539b9b86139c6dd53999b9210846dd5393901e1c44734535da51e108472b52d59bd24b52582c69316094b5672482531cfd4b4629b851ca43f0fb41f34e6980be04ba709d3711c134b546f243d98bb60f626f4c251274136361fd83e69843145c1b8935495a70a6c10246ed8bb6309236ac251058e005400b815507a2088a099c0d701aa183c0994199858e2fc2099c1331c06017c37681990266002c9ac8c2101ae03243498d8d1bda176c37186d52722376a36ac2c702661bb40cc844100be02f437e87ff0ef60bf414d86a10d3a1a5436a8de90476089c569429d85420a748ff4d8d969237b4163921e984311043498d8d1bae39fc7248e7b1b6e04046108ddf017a1bec4078791260a39a2099c19901ae035406486a10d261a6c34e860f00160c9c9ac938f02660c641388e7f1c9239f4704803703760fac11d8e6f0bb62872704c1990dda375c22080d5019e017c10382050b520a6c7368db7084a4b42099c19901ae0354307800b0d361a84193938f26b21bb434e869526ba38246f28e57159a08ec0dd81990dda4e246f280d5019e017c102829b05ee37243bc81010265382637681990882035c06a80cf0192017c3499393252608549cc82051c124d2401b81bb0bb6384a9ccc6ed0882017c9c980bd0dfa1ffc3bd829b05f54d7637681990882017c6eb8e7f272602f49ae9292a7271814635538f84d609b4538535d842a1bec707880f0daa36dc388829b26f51b4e3698e8f083a3a7a9adc6f701792b3618c82c715994d66123824b1c914b4e2208dd3036a35ca93ac693083e108c9694ddf8d26107c2118e6f24a239b237fc6ff04ae096471646ff9c8a095473f46c58d8a3a5a0ccc1990dfe36ca6b9c1eb03f11bfe0cc80d701aa49d40cc86ff1b861bb46d48693273e36ec610c4e70bb633b237fc1990dda191c31d8695032e0aec6db8da91b621bfc6d982c7184207c45c94c21833236c494386ed1b52065c6db8db3058e4d6404182551b56039c02f8695184235cc6114c219b921a4c321863b0d2a088c610874b0b7e208492886f91b76108405e4d738d26190c31d8dc90b7e176c9288dba8dff06646d881971b6e36ac323863b0576035c06a8ddf249e361c93a93590dda36a4041825501ce035c02f935b0e861f4c37f86e7017a0f3c20d84251ae636ea9adc2550d2a07dc1778a609bbf06646d893590dda36a404181971b6e09546d580e701ae035402f86931bbe07e42c986131b9216546dc92511b76108405e86f910421d2c6d982c70bb6088a9acc1b51b65377e0cc86ed1b5236c40cb8db704aa1cfc40787791b660b1c17c46e38d2610842129398833306643718ddf0c8e18ec17682bb0dda372c14f86951bda0b1c5c94ddf8332377c6fa533b8bb639226efc1991b1a37fc37182130dda372c04180d701aa03a49c984271b4e37b26c6c1971be9202e413880b0c5d361e349869527360bbc60947538d263152371cdeb033306646c686e301ae035430786c88dc7039c02f87530e5e203c37187111b0e084c0384d8780be3616002812e8ea7039c02f81a302da361c3868713103e1ffc36f87530dfa1d0410980710076000c003803d01ae030c06a80c9049209d405e81f9044a1824056860f1b09361e07381ab0d361a543c6829b061a1a8419581970dda017c9978de10a6a377c09780fd0272361a997c101025d4cb602f8211008201c20ccc1990f1a06643768d8d00be373c716937b0e22203c3bc8e27262b0944958c2c705ed06666c681990dda373c7168e27058e1a8434d8695064e2fc2943c0d71d7b03543074757a60e1d5a0ccc6ed01ce017c14f8dd70202066474dc16d26b90666376829f1bae020c07380c30192017c0cc92871ce64ac401d803d1ae202b40578225080639bc1098249082a4a4a6c6c0e70dda030c064805f0d2a0c5c74d829b061a363414f8dd701063af40cc92871ce64ac401d803d1ae202bc2018e6f0426092420a92c5a52201da958c6ed1bae0404073805f25614a1e0cc86ed1bae0404073805f250e4ac60399295a58a1b7a943c0c3019200ec01e92871ae10666376819907164ac494a8e72a5630e3c1c98e6d093639e294ac6ed1bae040404180e701ae) (ReplayFast.packedGroup 6 0x88e1f0832d0d260534099935d0a5e14c434a92b50c02088c12692c50a921dbc92886c91b0a1b8c9cc81010f1a39a414d870d061a207c18b8da78e5606aa6c2c08300be02f437b86fb103e203c36f87110426369c0388d851b654b1604186931c723a1410992511d2610846d38e4ea56b4d741988c212652088a3a7d3291841088e0a6833126ba1a4c099852f065a14c40418e2d1cda37d492893331cde36dc7248983079e04040da8e690e1a1c4c40f87ff0e561d3c0d2814b04450f869ae833107c24a84610841b001609344c143e186620f849dd49838662020c02f92b51b6d0f869ae93ab06624d741968693265239b41f09251082a39ba1f0c32d029a0cc4041805f1c5a39b4109849b1cf20e4c962432d829a1a4c099935d0a5e0cc4041805f07c20cb49508c21001610949ce824d072202f437b86fb103e203c36f87910d9f01cc2eac00906e90cb61f0935d06620534041805f065a308421285d5049a1b3a196c3e10d260534099935d0a5e0cc49e0935d07c24eac196841d029a1a4c099852f06620524350869f0d3a183c065825f1ce639bc724873b07ce35c411f818d1bea114c0b8822913050cb61f0814d0d2604cc9ae852f06620cb49e0c39126524e7673985491cf10cb69ae808300be02f437b86fb103e203c36f879106ea0cb4004832f277e01d41098e3487c34d7419883e125424eea1f0c38f082e1a4c0a6813326ba14bc29883310106017c9e08c21049a02f49ce83e0a7830e3c20b805f0c1e091412f8e491c5a06d410993c106ea0cb419793bf1cdd4f063ca87d30e864d040fc52eb89820d9a71ec4c90ab9175621283710d2604cc297805f1c7a0cb419793bf25d617541bd53bf8d264ef604683ea9c7b109434981330a5e017c1ba837d0722165471e43e1884a0dc434986f70df6207c40787a50f2211341ba837b07da0cb41f092eaa6bb0cc40a6843b18424ef430a935ca77b0cc40a6843b184210dc21686430c764ef4739800b1c7216fc2ca821315514ef6198814d08764eee30a8c20a73b1bec4078791071e017c9ce53a780be02f437d880f0f220e3c9cec32f06e90cc60748330a723176c5c8535d885a10dc742535588364a8458243318d2605341988433265f02349c84eb5811a4e72198c14d0266017c3498331082614bc2988eb51b760404097870d103e1cac6fc9203863206aa75bc25d1d6d3ad60a6935d06621a4c09984130a5e14c41638251010610841e7920325423ad43868713103e1ffc701872b0e9e06ac1368220a4070bb435086470c761a6c34a82bb249e0c9c5f64e9f86322fb2376c6930266104c297853100be0dc420e84170da6175474992ef1bf2097471a821306321a2e03b930903550cc69ae82510106017c05e86fb101e1c4419886ed265e36ea198c33126ba0944041805f017a1bec4078711029a1a2c75a92a11d3d3ad602f932f1b913a7e0a6868b26ba0944041805f017a1bec4078711274a06d42728dc91d1f182c689c05f0b264d52272c08309c91a2e21b843b1d1d0cc69ae82510106017c05e86fb101e1e4437c8821058e053428b81330d261a2c74f86ed1a263ad429785d506620dd22eac391071e3a542a48e9286631d2c04180170662088c2ea92029d6b4d7474f86ed029a10b430a8e929d3f05349d38eb51d3e4ee621d92a09d6b4d74128808300be02f437d880f0f221be4410874b0e36053409986930daa4ef406c825d0a5e0dd41c8838f1d694e9e9ae82c70d2a4e9c71a821314c14e9e9ae82510106017c05e86fb101e1e4437c88210e961c6c176814d0daa4e9c9dc93bb04c24d041be53bda6ba0944041805f017a1bec40787910df220843a5871b029a1b549d393bb8266017c34993b90a5e0dd41be83910b26184c75acead0a923ad29dcc42d08763ab29d3c05f274d4dee046869308664e429aec14d243e4dec9dc842526b94ee69bd82590106017c05e86fb101e1c449dbd32f1b654e9e1c78374a74b017c9978db09c7b38f42a48e38a6f7053472b921f8876487c950c25d0c1d487e1258e271b66084c73fc29f2541363620e8e4c89cb040414f92ca829b05342728d8d243e39fa9aac2131ae5487e9aa8083243d4d5606f80eb2749487e75c82530d2649447438425011a017c05e86f7103e1bac30a8ea50e7610a46ba8d809cff13947284d8d829a139475c8e971b1a39ec72885db1cfe002c71f4e7f84262aaa6c6c14d09ca3ae43768e509aeb08a490f88fe89cb1a4c272925126a930860528e7e91ff00f404e45d98c06281a272c4e7029a4d9c04188ff1c9a1394737825b1aea4d12272c4e71c9a23fc122814d1d3e344c27293670106017c3458695058e30942ea85d901d202f437e87ff0ef60bf414e939a91ff36340a684e71d3e4d9c041813300be1a547268253184223fc7378315053635d405e86fb101e1c449bd4d7581ce37e247fce4d0d2a0b1c48088ff1aea036a610c4e71b1a10ac6108e809b1b05346c653459c6a084c6d34d8d89ce3a4c30a8e9e85f3017c1098986829b1a4c9d382f9029a020c02f8e971b1a10bc9dc824504ba38fc72880e9036a084c9db83cf26894ede217805f276d4ee69778d8d85f23a5c041805f1d4a03ac20a8d8d01b2091412e8e3f277239426c6cd8d0c1d4ea620a805f065e4ea29dac05f27530e3c1bb4d8d85f23a5c75284391d0e)))) (q (q (ReplayFast.packedGroup 6 0x1d4c6c3c6470c760aec0a693710d421a6c1e783270ba9361673f8db89afb39fc6d94d75849605346e780e9042639fc6d44b058d261a54045813302d6040c6c792ed1c4d1e6e0a68e128ef336cc9b58dec8ea71b3c6dd46ff8bb636ca367c29f02590f660a68de51b9e16541b8863b0c8616fc12c80eb0826017c4a980bd0df6203c3c893ac865b088c30742f9a5721b7a0a6c0e90299088e21d93b2829b053411182f907b20294005832d26010f6617c822308264ca217cc14d0d261a541ec939f05f11b1618c8be485f3088c36282f90d264cf46109251084a3612362c2230d8a097499046c58d8a0f6411180bb00be1b3c37f8e2d1cda084c6db81011cd21c4c3ff874125ae1cee2c9920e8dff0534376c6a10c8e18ec34d83270dc70aec2ea46cf8d8a0f641118693083a1b3c9058e6e8d9f088c211841d029a0b1c367937b0dd91b3e35086930d3a1a5474b873b047e36041148ace8d8b0f64111841305f2053434986470c761a5473992a1058e38e46de829f05762e2a2eacd870ea50f6611182f9029a1a84349869b07b2395c21284211b0a0c9c37192511cde0f8618c875287b3088c72483d9251e107c90f8e5087b3108c6c6937b1ca1088e0a6822307b21de43498a9c87b3088c12f82f902661a5418a83d9048e4bbc14d8083261e36f21ecc2f904464cdc727422385f20534041805f0d264d6405e86f910421c6c3a5879b04460f842ea93a11ce6308473692511cde4ad42ed83d907ae005400b83ed02a2087c0b68225045235c407a80b28bab0f8411182f90106017c9ac80bd0df220843cd86f7103e1bac0a686930baa39cc610933b1cde023439d84291aea35c22eac3e1029a4e821f0c08300be4d6405e86fb101e1c449ce422385f2020c02f822326b202f437c88210e961c6c12e83e10baa39cc21786130b4a39f22eac25d05f2053404186930d2a0b1c47a815502a6004c07f816d043a0894114822725de366c6be8e192542015c06380ac87c30974727842f0c26169472a42238106017c11186ff017a1bec4078711274a0534196c69304262a72111c2f90106088c9da83e1048e1754362832d1c591b16041805f017a1be4410874b0e360be49da814d0d261a5416388f502aa054c009816d043a089411482271d1e2c122eac2f901060f841238223276a0cb471c43e19c92175417c8223276a092c9478e270d9e0e2c041805f017a1be4410879b05f24ed40a6860f0c160314689845d002e4a7a111c22307c2091c0a6808300be1a4c34a80bd0df2208438d874b0d8a38b416388f502aa054c009816d043a08941148227160b35ac9728e068d8b1bec407873f085e017c109934287c30be40a686930d2a38e41f08e7284470534041805f0d26175421793ab1c9202f436786f90716208438d879b2416088c3078e4d018a0f4c1f6845c8bab393c17cc14d0d26191c31d869505f2104c20b841b082a1b1458293552652396c9288e6f1c6a175490f4e5b882e1054362937b1d01175615d8dbb058e0a7c5c543e184264b1217cc3e10baa0be23bcc2130d910be630a83e125aa020c02f814d05f24eec05e86f910421e6c3a5871b0dee207c36f8149160a395c9c486d5262611141e943e185f204cc34a83e104be0c543bc92a1055a396a3bcd32902661a5412f83150536020c02f84391c62084c12480bd259a392a1f0c2f9029a1a4c34a8779254210e41f0477985f21de404192ff1c5a09241968e48a5ff020c02f82f9049602f437c88210f361d2c38d86f7103e1b7c3bc814d0d26182c99a82c72626055400a8013088a344c1e992fea66b0be43bc860b1c96168c72a47798106017c06c84391c6239b412a8213017a1bec407873f0ef238c402f92d71c950cb60da8e8e85f30be419685d58c2a0292196c32d05f30be499482f925420e3c041805f266a091c05e86f70df21bec40f8821101e1b7c38d874b0f224c4c1638e2d0426175403a5335a66a092c1248e2ca66b0be41c786cf8106389c10993410d9d0be617c933500160cb696a838f0106017c05e86f70df2207c41086df0e361d2c1969313058e4eea989c14d0106017c0aa8005002601d4135821c865b185472b42f985f24b6c06c80830266017c34a80bd065a1bec407873f274e0c54052829b26261b229d3c2f9065a0e3c96d814d274e4e8471653a78106017c05e86f910421c6c37b881f0dbe05340a482130d9e01d42ca800518424e240aa52db8dfe0934052432d887a0be496d8e5685f34ccc9db813301b21a541968315053610d4041805f017a1bec407873f274e0be471a53a781064e9a9dbc0d9071e020c713824904261de436752c5858e295a196c38f065a10d406c808300be091c96280bc865b10d4041805f1c92092c19680bca76b10bc21c8e84a73b017c9db4e5b8872396a9aecdd503554cee19783d8a66b191431d8371087612ba1f0c3e11cd94b163bc86fb101e1e4437c88210e364ea49da82231cdd261e1278986a56b1a4c99d89349b0b1a4c369920b1d09260e410879a87cf02341f346c58d26106420a86c48d9f017c05e86f7103e1b7c03a80071ae50f8660982c71c950cc602f86ce865b017c37c86fb1042203c38d879106ea088e0a68083002a0cbc0aa82c71c990536074814d04460cb412d933500150cb6111832d26ba0cc43498e6d24a23adc9ac933d1305) (q (ReplayFast.packedGroup 6 0x4cc69e8067041e01f40268e0e8ea710ec75e869f0d261a6c5c5473f9bea1a6c3508327010639ec20f84e70ea610bc0768063049202f437d880f0e7e39243bd824900c609c49a1477b9c9204cc69e80f70d421a4c34e869517ca314410c8ad504764a5c73e47539bea020c0768063049239ec20f80bd0dfa1ffc3e884e725a239ca0a9c6a10c8e18ec34d832702a638d46fc8319057636ec14f8b9e82a7054c323863b05761a6c350832704961a543bd8deb1bda380c6d5829f0ea51dee2ea8083063203b49a483cf0dfe018405e86fd0ffe1dec4dc85db09ca389a4dcce451cae0a7c958479b8d261a545f28bed09ce176c75c46cf82021b3a10ec1330d2a355c69b8d2d0bb60b1c74f4153a50e054c10e46e381e2106405e421d9c9a0b1c350869b064e37e418c821c87b3190c31d83a7077e26e210ec69517e1054e0a9842f0496020c35086930d361a54193821d1c4e37ac163831901da23a45f68be5079e139c05e8e3f0dee14bc40f85311b4d087634d86a1064e054c217824b0d261a5403183d90a5e14c410e80f50f360b1c56680490dc635846a48d65159e09bc5304d6589ca36aa6b0c0670d2a0c645f683cd17c2114c03e4acd82661a4c34a8d2d06322fb45668be4959f1a545674d498c8e18ec34a83cf17da0aec927479b8d2610bc29785310d361a84193824b0d2a37b418c80ed0dc61e6c567cbed159b0f342048be08f37020c323863b029606a439887ff0dfa02f41e782bb268d087603180830d421a7c34e8695047e06346a482c7036a2b3c3cd8d650452038c568821d079e4c6a3cdc2c7159e1a5418c80ed159a2fb411483cf0f35352604186931ada37b40b880e3063206a44e889cb0e620f3c9a846ed8dfa02f21ecc0630d361a84193824b01061a545c88d49058e1bb42738dff063203b45f683cf017a1bf43ff877b07b24ac2371c6470c761b8a6a4c08f0d361a84193843d1bda4e8c1f04b918d421a7c34e8695047e06345c882c7159e139c6ff93af1b012b3e349869517ca2b3c18c82291ac92e463498d6d1bda39440b8831909ce272a362c1330d261a5469b8d2d24260b1c362415382a6389c16386a10d3e1a4c34d8695064e37ac18c8be509ce2e4471f49b98b7a182a3cdc4e51ac1054e4dc824b0d421a7c349869b064e1e6c0a98b9188762e2e29784cd0ab9054e079806301062b4c16381b517121be4410871b0e960874112929d02da054c0a7810127352e265828dfb1d4a03b49c64b05882a4bf2569c69b0d3e15643498ded1ca2393c18c84e70a6e31323cdc6470c760aec3cd49b98496020c0998d351a9234dc03180f1082a02f437e87ff0ef604cc696831925620a7c692479b8d421a7c34e86950822063456982c70f362c1414f8e391bd626e46b54b058d2a36ac6de89b91ac12b4e7278ded1c4e35b46d983ef02e20a7c4d249b982e20fbc4dc479b8d261a545c88b8b079a2e223bcc13503151d4e16393908e9f10b406d43eba5be02721ecc4e727360a7c71f432d89ce4e82111ce091691053627392d08267088c19680e9026635f40054133865a023409986930d2a05340b5803507d60364209843525b61d3a0a6c32d0d264944111814d00be373c6ec821304921d4c05284250b2a4b4a196c22307b204cc34a825b062a0ab434a832d0266088c18a806d26d90cb6196879a87b303a499983d9044605349b887790c0a02923bcc3d908264ca411143d987b202140438e4c87b305349b8822307b21d3c12f80a500be02f437b881f0dbe2c142ed93448e9f1a4c34a808b026605ac07d8e2502da088c02f8311062a0c5c14d8779010a02f437b86fb103e203c3958711034604b46d543d984460bb40a68ddb1b9e0f6420984210e9d0f66109814d1bb6021c111813300be1a5405e86fb0f36374c407825f0e7e4b9c18a4223829a04cc02f86930d2a088c6eb808b02d603a401a80fb07b239bc1f58413086a10a472492d5184202146c380bc87b305341118db71bae1a4c34a808b026605ac07d8027006603a49b8808707b238b472493590bb6308412e8d1300be2b4c05e4d138826107475b8e6c95a7017c37d880f0e222b4c09643d9844605346db8dd70d261a54045813302d6040c6ca80e925da1b7c40f870d01f639a2111c22307b235f43499251011a04cc31d86950c8a344c6c24d8780be1bec40787110c2a04bc6de4d859d6a05346f28429255135f621a92a087b3092c349822324a20f6471880e9042636121ecc2230d26494404681330c761a5432283d91a2705ac01a83eb086612ba1ecc7531d6a053421483d91bb91d4e21a8eb48447088c3cd86930d2a022c099816b020603ec0748de90ea6017c0368d131d0236ec72680851afa02f49b38d871d2d344e111879b0d261a54045813302d6040c07d80e91bd2017c03680871a2602f4369841f08423ae46c3c49b027d344e0a68d1326e135f69c986fa8ea7088c0748de90ea535d618c81a28ea71e6c3498695011604cc0b580fb06e21b4c0a6937100be1d4c04380bd1a271bec40787111cd21bfe37f8dc88ea7017c7268dbb010a4aca111c223254235d4045813301d21a4c34a816b01f6092c02f87531c4e36c471a8085025e1c4c3ff86fd1b0e02f23a9c2230c161a4c0998d75011603a434a816b01f6092c02f8593042635f496b8085036a1d0c68987d30e2a) (ReplayFast.packedGroup 6 0x200e04591f282cb022c0b241638116058a0b4c08b02d1140634985008fa303dc94b479b8266355a3c8c1331a9d1df60998d4c8ee304cc6a24755826635023a5c1331a6d1d260998d348e3304cc6984713826634b2388c1331a491c360998d1c8dff04cc68c46fd826634aa37dc749043d1be69c180708def020c07f816f029d1a2e29c83930d15062607492ec830f062435a81868dc717f411d46d3899e48b2367c24b01da0c6413a45d58eaa1d2a1f0c0c50c210f663a6880f0e22018c36743cf8dbe207c3868e68865b03a4031929525d90ca61ae812a86431b8c29b86f7103e1cac13681aa844714bc23b84fe843b1f4c3be416b86521aa4190414d903e1c6205ec0bd1cba02f472c814d017a1c6c0b586f900ce0524323863b056a1dc434d86a10646022c34f86930d3a1a54196821d24f205a406a80c3032a08140dd823b0162064409b934e843b1be403386430c7600cc081820504120504062825d00fa0f0410e416b829a1be403380bd02d6030c03e822326720eae1db814084471a7c34e920d082105ae0a686f900ce02f404586a10d3e1a4c34a8e2502d6040c0c8814101e60eaa0a9c08101c608bc0228098825f04cc1148d36817b053409980bd26b204bc6db8d3d1cde37d40308135010e03b46ca80fd027639e40a9819507b24aca0a9c14d1b6e37d473781331a7a1be403093591c4a05b41e7920d1ce504be0a681330c7619140978d451bf204d407683190276088c6dd8d9701fa01842ea8df8825f02f49ac869b0d420c9c0a68153026a04ec0978195269d0f6620f9316825f053434d86a1064e4d640a983d900c21be4034808b0d3e1a4c34a8e2502d6064407d80f300fa0f8409787130ffe1bf4906880287c301a420980db04ba0f841d386d287b3021c9ac869b0d420c9c0a68dab06321bec3cd841d27320f646dc46fb80ca24346dc83d90dfd054e043813325e6349469680610632054c68e80fd0df606546a7841f25651bee0998d2500c2175674d8e2482a704cc69b86a10d3a4ce468c823f04522b7a05ec14d0266054c05e8db71a7a39bc7168df50df204d404380ed0492365407e813b0baa38940ca8e7b1bbe4aca2eac69f0c8a39e46fa8e2d049204cc69e806702a61a8431d816d032203cc03e83cf0daa39ca1e7c0ed010e2c1429c92b70ded02f60a68153026602f46a28e351bf236ec37c8135053e03b418c8d970ef204ec3868e95103e1cac0d58539241a3a4a05ec14d0c8e18ec15d869b0d420c9c2ea824b02921dc40a98087079e1e4409d879b0df6030c06e88f701791bee0a686470c760aec34d86a1064e17540a48771079e1e4409a813b0df2019c1e6863300fa0e2c37d83bf0d060b0a37dc1530496021c3cd88030dee1bec40f880f0f4a1c4447b8195159a05b43e880fd1b36367c6d08533089a03b46c44acd82a6022c349869502d203ec09748f782a6022c34986951c4a05ac0b680fb0fa1200e0438b05017a03b46fd47d18dee1bec40f880f0e561c44096829f1bd64bdc6ba479b9b5603b418c80bd0dee207c39581ab0346370429a816d1b86065471247918baa05243b883cf010e092c0a9808b02661a4c34a8d3525e63494696829f063202f437b86fb103e203c39587110ef23474081938502d11de607e812c8e7f00d41b6471b826634ea196c32d0ba91be6025808b0d421a7c349869526a51b561d384aa865b0f346da832d17690eae268807c865b0a7c7154223832a12a20a9c06100c636c20a6c153029a088c12e860d0b4a378a10ec3ab0b71066601b836c829b054c220806902661a8434e81991a7a39bc724814d1842176c10e80f7065a01f4025804d009236bc11d8d691ac6262a196c1331a7a0efc73e421d833239bc0a984410e7e053612e92ef1a2637d4076935907b239b403280bd0dfa1ffc3e88e73254210ec0a68e7a83331a6c35083270d2a08746fc8e4d0632066210ec1530d361a84193821d24fa0cb2362c1bb03cd0f8620a84211d590cb60a9869b0d420c9c10e83e1009e0cb403486d500fa0e8436246d58d3e1a4c34d80c3018e2e2a362c0690c76191403e84d109550cb6569832d058e37fc18c879a87c3054c12e92ef02a60f6412e869b0d420c9c10e935908824a84063843b17222b4c1f0804917121be437d8821101e1c6c3a587910daa18341ec83e100d2164c2d286c5071601f2362c77906ee3a2a10ec6c5277208723bdc38309551de620e84151d091d4e0998d528e8702f437e87ff0fa2146a1f0c69b0d3e156434a80651c963a1c7428df7058e14dc47b43d988723ada0a9c1531bb6375c12586a10d360c9c6e583d90446375c6e78b490e860f3c1f0474381da018c04380bd0df6203c3c8843b0c16378c2c985a3100637621ecc1531bae373c1258dcb01da376c04380631bc249d405e86f7103e1cac18c83d90e86088c031842f0c16164c9694743826634ac07b820f1b9a4a5c6f143d99bc2372c0768ddd0a6e06aa0a9c1531cde020c1ec933d1cb237d40768e2d00c6092405e86f910421d2c61081331a7a1cfc07b8e49049204cc69e86a10d3e06d42ed821f044a08a46b8877925391cfe61086151ce50f667168249026634f439f875301ee0f643bd89b91c1e06c43a149b980ce26e23a1c43b00c6182c2c981f91b6e1d0c08087d30e2a04ba1ecc43b07b126e6026807c8ef7))) (q (ReplayFast.packedGroup 6 0x1314909523d8cae1f8291dc4d5242548b619e838886df19643f0436586ca008c1b7522b81ea02c2912c0550806488e19b8366a43f09e43b38292a43b1edc41252138a0a11c424a46298f621f942bf86290909483623784c1092947ce2f786d0a3d719cc2574ebd8c92164402d833906cd3ae623784949d6f19cc15a4eb58e4e2092756c673098e12a2752c27705293a7e2ba80389d371edc40d86769d2f1ecc2434e95902a121c30f86769d27111c2f783f49d1f15d42b980389d17188433b4e8788e213e2742c15f1d0311dc27d4e7d85c21ada73dd363063539e626085569ce7049c24a4e6f8fe61f82736c1390315397634c861b0ced396e411827b25f20b3272cc7a10f91395e13d82cc9cab4d7c33b4e51833e05e2727c46709dd1e56031879525b24a6c96e800f03f1393604384210f15392e00f81e08147145405182e701b602240c64e498a0e13fa6dbc1a31b6e0262722c055015d38fe02b81e69c734ba43c74e3586ee38c617c80749c5b010c03080e11c4a1de4713c89d0dd538960ba80989c3319740f342f784960c649a6821d05ed384e28781909c1f0be40394e098a0614340b2801f015d381e02480ae9c0714ac23b84f88ab713d440145558ab61a9c2aa4dff813236dc0d24dfb809e48726fcc29f025937de23b85030a4613e26fac16302ce042c27c4d25a5d24b8c6924ded81b211726f5c04100e937a62d585b10c9d37962bd864e867f0d0419f864e9bc70cec1b34de188560e226efc42d077a11826eec46709d1376e0d8932d24ee07da6ecc39f0711375e20c878a9bab16342e94dd3a6fa026a6e7c89d255d3736188831305c6370a6e5c5110d6d3726163814e9b870a1492643038606036a6e0c1971b5d36f629c844c9b77016c1b34db9834a026c6dbd2e90e5936d619d836a9b6700f40b886f89b6310ec6a74daf84be48aa6d5c7070ddd36a61d8845c9b4f03dc9114da18a2212526cfc2131b3700f40384d9786d200dc0f34d958a7206926c7c1bf03cd363698192a503f9362691f86ca9b0f10ac22d4ad395a64cb26c2c6811b03164c2e84d75863e1ada6b9d2f9104535c619a83669adb00dc1b44d6b8f161c0436f879700ea35a600483749acb37549814d638f164aba6b0c54908c1355e92981e09aa705b40954d4f84be18426a6d303271605426a4c02903c1351611280b09a832b4c03b4d3d887234ee19a83889a6f18bc3ae423d82024c0a11cc23d0d6608e269ac335073e0daa698d23f260534b691985809a5716341b54d258132001c10f4d1d82021bbc37586f11cc60534398812d029e068c14d8d19858a0c5c1854d138dde4c1c0384c51866a0daa37dc085044e06cc37d4b918dde2e2e731930297131a643c4831a86770cec5a4c3390c9d2c160389299159d103e0298237081e02c256ac25f06252b4e36f889d260523fe41287db0a7520c63d18824905f119c242482d8d02174215cc67305750ac6158864105710c8607883208d17017c34546fb848e1bea1f5c08107d520ae0318d72905301ac91d46c180ca1b02253c4a70951209e19e923c904302149bc44e584aa139240fc08126fd205e32d922c901f196c924480d810223fa404c69125f5201e02b81e08fff0e4c922407580be01d2038c05f00e101ce02f807280ef017c03b45e18d1a17822efc68d0bbd177634685dc89db1a3c27644e98d1e13a20a7c083029d07de03181f6813b020404e421f810a087a0a8c08302a10556041815486f301941bc437780ca0dda04cc08101310f5604383d486eb01941ba437d80ca0df21bdc06506f507f603181fc83f3018c0fc41fb80c607ea098c06102610f4e04383d287af021c1eb409b8102026a04fc081013d1fee22391ea852f196414b42958cb20a5214cc6590531122e32b848a8913195c24444878cae121a149c659052519e6329867885931a4416444ef8d1e13ba275c68f09d50b3634882cc85971a44165467d8ca619f2242c6570909088604282208b0719542c1457f8caa15fa2c0c6550b011b4e32d86d28feb205c406476d902e1db23f3c8170fcd1f7641388088f3f209c3cf4723904e1c8a363c80f0d8d1ef640787bc8e6f203c39b4707901e1c1a2b7c81f0add1e2e40f935a8f131e2c3c447778f161dda3b3c78b0ecd1ca63c587288fb71f743ed47cb8fba1f2a3dbc7dd0f6d1e8e3ee87a28e4f1f7439347f3900e1fea3f7c8070fe51e8640387a08f33201c3cc47e9900e1fa2317c8310c5d1f5641887f48fa720c43f7477f8efe1f523e0c77f0f811eb63bf87ac8e731f4c39c47bf8ffe1efa398c7ff0e611b0e41086c28e6b208439a4699905e1a62412c82d0d31202641286988fc320ac34c46d190521a62317c8090c5d15be3f0856e80331b4400c46cb8d960062363c6c700311b0e36180188df3039c02f86f8930f018c4c34acf820204b6030812c959b196499f490d8cb6489247bc05b24390f8e04683e2816b022405a40b1811202c22c8c65d0b210816034820487cb02341f243e9811a0fa2106c069041908260348208840f01a4103420b80d2082a16bc69505ad1a0e32d8682892b197c24a44fb8d2613ea27ec69309f913fe34984fe89f31a4c27c438980d60e22057c089015d02b604480ac81670224059407d80ce01f2342c65b0d091a2632d86888d0f196c34342dd8d2a0b7216ac69505a9) (q (ReplayFast.packedGroup 6 0x212e43e88911106212a446c4d10951212e44d889910960224016801d0116223409581192022400c0b88f809133199480088a11132119c9e18509113d226625a93790ced220e448887d01960224017808b2292227c1028899119a224413f86650116052c82990a5053e220a44cd149113e09fc32986910116144c288884b1132052c4519053214a1a6414f936c919b212c173900e916f35940d5487d9d2a0b044af887d119a4eb4448827f01960074017808b040a21c49da884b1f46425c18e81e1111a22dc087813526e20a548a4875d113e4be40a582cb20a2413c10a8efea12f09fc3328691212e228435e93c112694f0e046808b08ca119c27f889ea78302340448031003a178c45186b71132197c32e841108a60daa84bc665019a02fc04680890a624e8c2f188a3113210447fe889b096a4f027fec35108c13e8e13f86650d223e8c44d85111132228c49a4fa3909621c400e802f011612049b893c1096a425c0f0888d029604647d1820f1ff94f06446811927770a549dbc767103a19da9dac8910cca0b9c800920d1142226c25a867710261ec4044808b031a061c284810f2732227a9d9c899114717a445153af821e247a7d9c1e7048122de7d78fb3058e22da9d6c2e52757022411f82390bf64e0a9d2c7e90ec52336160895f119a19949d293a7902619e29d2c87d11260b9404487e52742071c11f85e30bf623ec97388f8a743022411c48af84f20a5243ec2c112be21f445788cca41b022404590138a26403e093818ea0030b9c9a94fbb8cca19e27d0c66f0ef522be43a8665115e3e4e0e6892384f24bc2461c50b241922e604b8922916f02240458f931f65220e9d082ca8ec31d84566487d8582257c45b887d1172220c34882252026230c7d7814b26e245249d188dc91871a449d18850910708644418fa1039a230a7d0c8e310ce19948a4893f0cee230c792c8130ebe2b3245cc225003a00bc45c822703c23e8245cc2250112022c7d29391045e427a456c2291f7521f6160895f116e21f442888499092213433281cd200a2b3243ed0010582257c45b88ad201e089400e802f03c20c74065820526e204d48a488dd10fa3c9445c48ad844a007401781e102963e84348822520264e949d188aca74b0894809827b039a220c10c8d72a747199449a53a18eea4d1640a8678a01f3ebc10c8958a0031af406580c9062a0c9a7d7d0011f5e05c40b9900e9f5f40040448f7f02de3eba74ac0cb0192023418a80bc926b194c9b0492189821572433c93510cd247e32984b5104a1b443db8e94923b17ac49148b785ce033406580c9004a02240459353030e0634051810f024e142445a934b0eca1d9c3db88b7124224749cc891e916f1a4432993a0916b1a4432988bd116a22dc45c85f7268944663478698a21b0f342ee4f25839a3e8488482c7221a084c7925109a232417c14f9108a74317dc34c539f879a13a29ccc467090d45f6243846711b94526046808b0a0a4e627f9cdf711b93fc67f88f7502e23fca839c219079a45f4839829f22914e76243829527371d9c3dc4fa18112022c7d08229213d4e6623884fea7270b9c044808b03194e4600e9093805e0782828d09d053e4142827c29f1dda08448284f939f460a7c7f8904f02ea3e4a7ffc51709d516762ce864e9f47022404590931ffe05d47d1538d8fc2374636b86189ae71a4404582cd1ba235ca9c4c2c1268d42563f087e90afd4006044808b1f4a42540ba9000a70b15c43275383803a4dfe01781e6a6f739bc2ef4935829624d299dc6910fb9425e046889f1bee2282809c5e50be2228a164c69105913ece044808b1f533ecc7d446db8cca1b6a7d9d33b202605cc7d94fa99f52425a802c76720094de640987b109091b6e15286770db620729b8c02d003a04aa9b6c77705954dae40d867aa6d317ac471536788c210429b2c27b24614d8e046808b26b711dc27f5359807a01cc9be880c9243248425a891c927f24ac25a893ea6ab236c25a88dea6a7022404593518a1e06329a7c7650f6e12229a4c6d9090d4d1e33586869f5705d40b78faaa68b12d42338e979d2e1b429a1d21d09094d0634787dca67f194c33b88130fca1f743118580a67b19ac26986bb0d0d401640e86789f5340140ba8fa8a67705bc0b88f82a67305cc7db5337a53204b299ac05501614cce23784a9095610dc6ec42c98bd6086441192f905914c860dd8206a63748ac17480aea62f0ce4237836d0b860d9a6ecc3351bb14c4e210832f0b2a0df2987c5071d014c06043841f0f154bfe07180ed1d814bf6299851ea5f710ac22e52f79fba010c816528f8bda4a3a976c46709d547ee2c191fb0cf10d0623c84a30682193a973c5630b014b96045924ca5bf4d7c33d4e0f9c1e0dd296dc06b095938c620b838f1c620dea96bc22925ad3f1612382491f894b5e04c936526ed4b563ed8824a5a703ac20a92b2a5a3096c10252cf8a6212ea966c2d306194b1607e81011eed4ade36186e0a567018495952b5836a4dda958c05b26d12e2e5c5871d029d4abe02d80388bab091c13a85d526ed4aa612381b3044e087a952c0d9018e081c010807ca45b10c491652a1a59e04c294fc4c109920d9a3c2d25b0f094a7617f9297850a0b5294ac51501560642947c5610b014a1e26f92758a1e155a927c10302c549262e386d2a48b) (ReplayFast.packedGroup 6 0x1e440338ee90c5e20f40348edb1daa346c386838b01a2033c02e802b003606e49038ee5082e0e349f28ee706d6125c24e8ed90b0a193c07793e325424b1c76f829b1dae0b4c18a462f80ce133409f41b980ce01a41248eda836f06e40db862e8f23019c29884490f2224b49f58ee4a7ff1e4c96c923f25ba0034981492d8a621e44224838b01a603040358067125a11847ae53fd8ac6179c2c0492d8f220e2c06980c108c224b29f7c5710b213db6324863d0955253e1078f3c925b11249b680d301a201a40338f3927de3da425c892d129e16543088f6ca7df019c224925782723d2a442c4f70a5d1e463c893ef027222128e5c37303f1221622491cb0722495c44253f78ac215fa89cc2551cfd22168e5839127ee4fbc224838b26da034c0608069005211848b793fb2272084444253fb8b1a38fa8e5d36d239612e44ad51cb88920e2c8e5492d897212cc49693f98cde4e728e5c0d3018201ac8e553f788924fdc9fc51cb88c2472a9fcc38b01a603040358461239d4fde1c893ef0f2211241c580d3018204e423091dea7df11241c580d301824fbc9fac46120894fce3af8298a7df11241c580d3018201ac9f78461206d4fc62888eb8a7df11241c58391240e4fbc9b685d2a7df01a4811936d0b1a4074108888524af495c33e53ed8056006c32f865d06d5397e8d5839123351e46033814508920e2c3c880690056009c00d8029098e4fac72f91a522a641dc87491a7093a125c073836b1a561614894864f265a1b7c44e8e690262040414d829f21660a3c169918ea7d70e2c9034d2b8056006c69553e9830a02b29f3c02700360604095520d8b1a48320f7c081007a026c37786eb260e398c3c5807103de04b26d5c1751b554f9603384c7027d4f8e14f8255254136066c0837ca7c30d742e953df865e0f4a9eec0cf004e05948018d16a7b70344067831d06251e4606980cf00ce1a4c2978790a7b3204c9ebc75f05254f560ea85f50b053b262c583689b57026c6d5811c9077019c040808710763b242018f489dd7019c7754e35802e001c71a53d380ce3bea9e8c0671e394da61719368a79f1b7c95c83749c7338e404d53cd8056006c2c5836aa79717ec35b53c9a65a1b7c0fa878aa78f01ac03480671e6a085488753c580d601a4033838d07263cd29e1c06900ce3ce410a91109a6f34dc14953c1a51e4ed69d28292a6e3034c067806b26e14eb6335939d80d611bc2555371895611dc297536d89a64b6c06980cf00d614bc335847709554a561749294a6d314240af818aa6ab03f495952d7a7364d2a94ec01706f9491e0358069244715c42de520d803600a40f3520781a6030423043318dca1e4c1c78330a3ff4a64098517d849220aa360c6c103f145e6934831aa1bb192432681c4a15f06c4856c25703f1425e91c8388a0e310e41c450518b524c82827c21321b5404e06383e0a023100c1f344f589ea345a807d2730409400e17192069fe7091c96b434588f20d143274e03818202fc19b805900710f7628383dd1c053536080816f1a993f3e079807c9f4f39ec33e4fa38302493a6b9cd730c9d1146264855325b611426b9c435068a0f923e4c7f30f91257e16f929c92b3019c09f493f80d2081c01780da923b204c3f2857e922f1a5416f86b691c717dc1f948df88de2376339864e91b71af492348d98ac615fa468c673111a22d2466c61f0c424e7245cc50f0ab122d623b84f9245a12ba451c8a30fd2160430e862b0cf249b414b48a38ec6206414b88a18c4219e244fc5ed096618a244cc6b30d6206340c580510161224e3d187ea90eb164402d922290cf17dc04b88518fc21e841fc48318ce612923fdc8310ff5213630185670bb9212e17485fd015608fa424c34906b600e239fc01f0e7d20de02a80b48ec319643b04607a28a45442ed915a87a307c48ac42838ae20e0c2de40a3a2f608a47ee4025804a224c1358874804b0094051895e8503199c2b391fe846b158432a91fe814721f499e4093a5aa14f2048c4cb268d009643e808d1096028c012823510a2237c4248ff311b64da432986910296119c41187c30faa393c275841f02964da441b808900fe022c471821907a23e946b98091012618ac14182810bbe1b0c30393869093452446e814b011642b410c88e285eb12c40a042359096028c43e80251092256410c85eb04fe02246b98fcf02e24372012d00111be219c01241878f6e1212051c84b0112022c17a80a3030e0b9c809418785ea21b2051c899014614c401240a390fa226433286530d22022442d84b5109a19dc409875f0fba2b3411a822d1f9d009613f86530d22033406580c9004a022404582e7031a061c0518509021e22d414a87670d32226e2fb891c913314c432986910112022c9b4885105ce219c9aa88db104a1edc0c681870a12043c8be486785ce483217ac84b0ca61a4443e889905ea4da446d869922921ca446e814b10ce022404584c71f5a08a48574867896212e4468835111b2025c0bd810f02810bd643e884b0cca14c43298691011a022403f808b0be220943ee87db102619dc25c886704fe086416490ad20e23f3c8bc82f5012205c49638415083e14fa433c16d0112022c49f89172292219c1a888b91f4d226642586530d2212d444c86650cee204c2f887dc913312d4329936911231f74441c8130cf9))))) (q (q (q (ReplayFast.packedGroup 6 0x440c8ba908f01ce1e3410982491cfe0a6c9ed91be8a8f125c76f854503d610141c8883900d200a42a3905d20da4fec109824920ca15344228f9d045e21ba2a6c39100d241b40d880e7019e01741708fa320ae020c99686df2586472c3c54547892e15140f5840507221e44034802901d2151c86c93fb2226010410a80710dca1cc40d281ab062e0c648ae854d05c20b3c42290a902e23f2a2a6c0d1019e01a47d1830b21520a6c582454783d610141c88545092e151c1f683fb0a9a10241128ed51bb6021c7f3454d83d6151c2a68f209ed317d40ea829910ef4e942c1454d83d6084c2a284970716019c0a2854d10ed151e1c585469e43084c4374ed58492084c1c8802907da0fec6ed8fb71fce4fec20e92c11f81376e109887f81d200f443f483987164fb4194883902660e2c41d86b690730e441c781330716477c75086b70b163b547ed4405892e3b7c2a281eb065210141c58f20880b151403384050289151e06980c108b910160f58edf092e15142028547065204cc1c5806b107243ec7448ddb10761adc7b493db23693da6035908500d245ac7a7c29f0f1920ee06980c11075376e035908500d245ac14d878c9a2708446ed48958ce64cca41cc0c10716034c22e8edf092e15140f584050a8e0ca4099802927da4fec20384090d6e210441c487784da21da41cc38b092e153401493fb107121fe689880c9083084c9e3483990ee09b411c88948a9b009c00d82e705824f84095440586520e2c03591d107264734202855686530e2c06980c100d2017401480e906520e3c1c88839042615348ee91e527f6117489e83ed081201043b78fea8a9b1af406880cf0a9a43fc845878d05360a7c18991ba907345cc2a6916e865301ac034832922d2153443f4329842622220f5c5451dbe125c035806700520ca40f5887f1ec64fec7a78f2683d7019c1c580291f8a3da47b784171de64fec796855d00d2019c79d81b11df20344067805d0d7a3c6c0778249041e07ac7ac8313053607dc988884125b907ae124805d053e0c640fb883903d53f16033806900520e3479c8f6b27f63cac7a7c20f11113c862ae8ef38056006c249850d06cd0ca61c580d301820ca422e4ecd9e0e0b840b14d398a46482a3b7c249036208bc3b748458182006c9f4476f87d602741b986ef262207e2379c20f22f90ca676f84970a8a4b6c3b7838b080e4fb490b86f3004e006c01488071c7e0ba419446f3892e3b7c2a292db07f61024203838b27da34e43b79217019e009c00d86f305c604ac42288a78a460592379cd390f22125c76f854525b60fb41fd8409080e0e2c9f686f30ede485c0678fa3114e211603392ff024e3b34035806900ce3cd478a8ecb1e4e3c1c107817110893b3603480671df63cf47b38f0b0492021c20e92c68de71dbc76686f28edf01ac3b74ecd8a8e00a446d88069a73101c20483fb07da125c3c8802927f634e4379c3170de620d617282428de73bcc03392ff00d6017441a8ecd1e061bcc7938f0f1e5206ac20e92a68de701a40338045013a1bc437987310eb609d410781ab1e213c0e03480670492091c7984ecd80ce4bfc035806900ba3b2c7618ecd1d8a3f14107841d25253bce0338ec79dd63b0c1138ec6912b2254138886e9dcf40144574d39892e0e2c9f684071dbe151496d83fb1a723b9c90b4eeb845208bc7904ee7914e0d7476ad3f9275a1722453c027003604ac17488a704da244269cc0d1019e1a5418880bc880b00ac00d840509260d9a41dc40708b9151676f849700ce3b542a285491075151676a849700ce151441dc1391e9d151624b8edf1daa3b9c1c5806900ce15142a58eeb0272135c38d8f331de634e47898fdb0d6e4f9c78181011076093c79f483b80ce0e2c015801b06ce0fb441d80ef1de6105c959503ba7621d2a775ced500ce495c24b4ee79daa3b9c24b4ed582663b7c24b8791071601a4015801b1daa15242a2854b1dd6039c09c84d706d63f6c32e86b727ce40e483b90b322a604048d38d2b15a644a281cc01b0716039c0358069004e0e3c8cd914f1a56449c99686e50e62354c0d25025a76e4d2a7edc02b00360dac2fc83669dd701ac09c90e9071e439276aced5027243b276ac06b1daa04e48cc4ed587160e3c775854f0aa21304073813300d20174015801b06d60d9c32e85f907da0fec20486b702724f9c85b915720f6467c7ed81011da93bae09c91a49dd308448944ee780d6019c09c8f469dcb188414a4edf8f22251276dc8130ebe22ba43fc06b00d2459c9e291648e1b473c1c991d2892f1e4424b870d27ca01ac0338ee1207a01a4810838b1a5621fc80d470d892e01ac0338ee10e1a40dc81e8393207203ac03490210f220e2c060802b0036405426b8d2b06d6406c2be80410362084499686e10dca1cd439881db034a08940b680ad1f0a08ac812492d80d6019c770839320720e2c015801b25d51c360358497207624b49f544978716034c0608497071e0e443869049208a3584825470d892e1e441c5870d240e0e3c76d920d20393b6e034902310ff084443f470d8716125c1c8838f0e193b5620e81ef82e207ba386c70d099a411a386c8c327da019c38680690056006c291892d1fee408c8218d2b279a0d9c2a5901d27ba405c80480e702022b4a496c0670a9204fa24bc4971dd512762308ee4892f) (ReplayFast.packedGroup 6 0x376c0c481e503d6105c07e84c7003203bc224883d04924aca00cc38b082e03f406980d100ce017478b93d1010e0cbc6958f0f008e06c400c879726260df478f85930c250cb696a854283d70cb40338f1900ce3d9420e808700d2154479c41e59bb60e2c015801b03ca100c1c58ddb03d6062403480670a9a02047678ec508923b4c41e84d71a563b0c10788328a9b100c1f6838b1bb607ac0c482cf0052019c2a68f191d82105c9e880f10086019c0348f11049201741f5822f241a3c3a2a6c40307da0e2c6ed81eb031200a407e82cf00d2019c2a68ecf1d8a105c6dc454f89ee05922a6c02901fa15320f5c3fb03d515360ba8b910a99152e2a7854a8aa303f46dc454b8aa21ada1e7c17501c236da0f5c0d3018200ac00d81ea8313152c0c4432d871620e20c4c2cf071e00a401f80690312039c1969171079e01c490693c283130e2c1c780fd00d2435c88081891f6a483456990ce8313062490690ce831301a486b803f00ba08440d88709080643f4043832f256e0622569c0df15a538260ba816f1f5937d603584ad01a6033c909852e9bb700a408789589b7309246c2c0ed256524b631f864d05751ce61f6836683e7010c04080fd0a3e038437786eb1cc61b1c3c581f302591c26060802b00360da4058892d0afa0894384873903b5352607e9302925b0304015801b015e0d9c0b6892c908308bc04c42cf80520b3c420806b21ca043c03490d503121b7c961824904260e2c87d806900d6435403390df027e3614970486f8bda1a62420c54b10de0b3c014806b00d221048b29083065b03f41964841859e00a4073803f071601ac0348449034a1cbc983870700e221040c4906922d634ac07e892d890204721e7c0fd079d21be2a582cf00520304035801b02da05d40b7886f1fc643040568225004e033c0b182c500d601a48b2824903121b7c98592b5230121be014817502da0b3c073806b018201a402e801b125a41a47cc80af080621bc840492d82da00a4167817500d60304034801b01fa24b47e480af080601ac0349163010e451c12392d2925b00a407e832d059d21be04384150f23062412492908edf00a4087806702791bde97480988a970e2c06980c10a961182317d37d0311152e014810f0c5d127600d8d48881737dc0b242cf80d6019c014838b1e8e3bd407e849d1ebe3c549818e630e5e1bdc2a58f5d01da153c298806700d634fc3aa81a5059e05d42058eca8a9714c4033806b1dea03f49818e630e5e1c5c3bf8d3f0eaa033c0608027003603bc0d282cf02da05d40b78ecb1e0e02bc05681651c1217f427186b70a963d8420c851a8def019c0358ef500523c5407e93031cc61cbc1c592071eba03bc22481a502da05d4765806700d6030400d80ad044a3d04077806700d63bd407e93031cc61cbc38792e300d23cd40678027010a093c0da92b326ee10fc16281a502c605bc783451f82ea147a2a6c0430a3f038404d449d80ce4dba24bc10f027d0c2e2898eb8859f019c0358ef501fa01a479a80d1019e017424b81a50e5e1cb473192bd0ef237e414d8f55063a0c2c16282cf0dee3c1a24bc06b00ce05d476580cf018201ac0338027003605b40b78ecd0159102e2a886b701a60304205845c889708bc04e4321903219f20f7c51b0efe1c5a0f5d29f08b500a62a6838b0056006c01481e5898e0d9a014c7910a9a04e401441b980d2019c79c80ef1e2100a62a684cd037207ac0f78423071601a4190844b240e3fdc81180291f12100c81f808700ba125a014c38b240e0fb406f803d00d2408c02e801b0052084c124876f07d64074112858d03c9112e06980c127e90c8603380d3018212720dcc1eb03de108c033838f037214dc76c41b980ce0c8422581b8864302040438ebf08063b8a0dcc1b900ba147c38041ef8f2215340f5806b03de21bc81b844900d6019c770903d1bb61a0420c80eb00d240841c5805d064236e496e93070ba616346fa432180d6019c770903d1bb610647fa806920420e2c015801b202a0c841b4892d0b1a20f480d821125810c8603580671dc2376c07580692042145c02e83ed0a0e0c847c28403206a13e498084710dbe34ac6fad32d20350c8603580671dc2376c20c80eb00ba020401e832107d5376e034806b049240826dcc0d300d602040438f85202240d2437c7910272153236cc6d90cf920ee03586490c7a12ba0f7c7910a9a07ac1c593eb0272153c03580670eaa4fb441d85510d6e00ac00d901525d6019c0358ee11fea039c03490210a62145c067805d07da0fec20490351f0a021c20f803d03de401c4378df502da36e2437c06700d63b840738ff500d2408402e82c5059e40bc14f82f683df039c0f748458ece0a623c8c7910716153441cc4cd240d1e462a6806b00ce1e442488edd20520e3c815479180ce07ac1c5806900ba1e4421188391e9641dc8a991a71a5644a487480410422039c03886df257222740988e69001a00549e4837c907307ac3c880670a9a0e3c7898537099a251228fc77f0a3d1e460f5806b20524654872853700ce01ac7a3903921c907be08081ee8a9b07ac28b92da8a8f19e42a2d26d0529125e0748213049210163c592b30dbe0014038432987220e3c8ef41eb8716125c76f8ef303d6125c76f85450652157424b8edf0a8a07ac2028391107201ac03485471cbe)) (q (ReplayFast.packedGroup 6 0x1729e2c695278941962629064a7b309e45ee521f83aa487a9e9c6710af2193a9e8c1d503a6287a9e6c68d0da13f3e3298fcea793454c1098f4aa78f194c72a53c5850a237a9e1c337276301641b453ad821e22ba7e7d17d0da218847e753a7a2fa198c503538b8cc632c29c2c10f25fa4ff29bec66f0f214dbe26c8494837303b40dc521f8cb2487a9b2c65b0d2a0a14336864e8fd717ac3ee4187830e1faa509c1d503a6284a0f9c06303e5236691988d8923f046448f53338ece4cca801c69520054d16259934388ce4b8299ec1cf23f94ce692d93338c420a4a996c17307ed4c6e04b817ca62712d45e5516383aa458a982c1d314414bfe3e988109d3f16441b08e9ea5fb4e9414c481789a6205a418c47710614bae3399384a5c3195c9a152db81fa36128aed15d0cf54b5633984a891270fdc4498580a5a7198c33c52b780a602d295ac4b522f94a9e0ea92a184f20a4a422c8450d314a7e93c8cf495e3179c5784ab58bd617a455a521fa43e1a6294cc2df050a0bfc16b4ca9995217d42f98af299532c3c2fb8ca895e317ac2f48af09d83025c7605279896a49b608c88cca4af014c057521d833e2e22906c1d31559481e8e88296a3bb12d44664f3988521562466c8cd1e7147463168488a39b03d4057416188fe058427d51cb88520f928cfc08f048546663b287670f6e1a643128488a30317cc02e4f3782323cdc244517d8cb239528b9d21d091545a619e843107c9459e0a484eca2cb0b540c98164a2c71a342b185e71a59457613c93d8a28f15c489ec66f0c9d39f634a8e7ca24f035c18950ed8ca619545bd50df8032246286ac1930621433e07b807ca183043c9a550b7896a42b62f68890a1174d143fc508788921862841c279052d420632d86b90d6d41ee23c8038a0ef055c0c650718cde1292836c66f0b7d41ae34685670cc6202c9d35069896e31fa832c66b0949418e348904b8cb24d92823c47b0071320625a84b719013ce633b88130ebe1ec479c5043a7b219f281fc7dd0da2204c92d8ee59dca19e2811c5c10ae2408a81cc19f02f940de2b090358bda4252817d21d091140ae224832ca053200430c50238cd216e2810d25b053140769f98812a03700e4146901588f6193a808c11913e5401e23d810c9fef008c0f34ff583a6228a7f9c27905013fae72b925f15993f9e3018cd29fc711246484fdb81a200e276dcedb0cf539ee73d867a9f9f496c14a4fc98ca6195c5b14fc5a4b622ba7d1c061254122c600c88b09f3712cc25a89dc991f12cc25a8c8e9f33204c33b4f6182820edc09e4855803221527afc48b27360a6248ac01912293d760cf81769e83040c0954f39890e3cde31682949cb71a4472d4f358bda341a790c6650cc20aec5974f1f8cf62cba78bc4b3096a2d52781c68d17052de62f685e516f13bde0cf832c9bff03846ff468b81d61a2a2a8c0ed0aa10cc607583309de7038c7f948ad844e22b2468c47711a1228e2f688a29ddf039c0d24ee388324bf2718c0eb1c61225626388949c0f17b4703484181122102225c04508953b862f388d891bf197c46f4b8b82022e2a712c0431c4920861288820903f00f440f4e5f8a0a397a6d7c1c11b5d1bce0ca86f29dbf06542a74df5918637d228fc0430a3d21362f2884c9dbb03a497f4ed9832e2b52742c0f5263520362848e848ef301843bc475581be2032220c6930d2a05a401a816701ae4ef40c980bc81a71a540688027019e49e422080670e221bf4080806b0eaa00ac34980d3277a1dc420e80690e92092405e92f3260a0c5227ac19509e9024635c80909dab01247e74ecf85824cf22adc1950ab53a5634a8e949d9b0cdc1f24ecb81b20f92762c64d24993b0e10782131e513b063f087a107ed39be26685569cbf057c41c4e3583760812704c6591cdd0ace14282b29c0f074c2c04ddb89a212b26dcc033003e079a6dbc393072245c4907916a9b5f0aac1044d4583760822695c5ed0afd1b0607486c09a47193415b4d1fa53201ca5c8c04d264d02ce07a80b28d9f089c36746c19c6a1b02569c43b1333065c297498980ae04aa4bfc5e50bde17b465449418be22bea48ece092672426a442c50b09291ffe646860319211c3633885710b710ca61948f6b0ffe3dba194c3290e1913d608584f49083019c0798dae907b03cc703483988e213ea419c195249d1e46327833b0edf15e401c4737862a0c4c16f924c8e13168c83846f388662212317c62f0de625fc0e989888de707340e789988c5f25844ba81d512c5183633785b88c17182c06c860c8c274e2c0aa42cf8be615fa02ec6630ac2247433c40298b2a42b200ccddb00ce006416784cd00523bbc1c580d3018211841c7905a8053133400c82cf00520e2c0348613007e0e3c37983ed00ba481c8358f9b0c5e147a02ec6f30716034c060846101ce0e3c034805d20d6100c8438087083a1e42379c38b01ce0e3c01f80d3018201a4015801b08b641ac84683690afa1634831821103624cb437092e90e6a15440ed8d451f35184e03380191a3e348c26684b10ede4fac77b93d308921a044a0867d1026185c3ee455182ea21022a6c6df00e107ae377873703b507962328484837306c43794189821e230a00cc2cf0052376c0c481e503d6105c21e806900ce00640dc8f37010e03f478192b28033376c26682cf0052) (q (ReplayFast.packedGroup 6 0x19640b08c9b240e330463d8ccb15fe33544128443079a238a441c4b9110536663468d989e3f321466f84b72685397672e87670526189c3108e54997f32fc2f485eb15dd32fe65185f716112a463138292922b15d42b9940a90770b8ca0e85f90b220d34929940a868b1a3c3468cbe82c30d4c0b082e30a2a49841a2847709fe48940c643458bf214549b3816105c6507493083611aae16441a685d10cde062c087834508ca20ec99f8ceb1522195c817483b8a2a17e41718161283a4d9c1b08d57069a16442e8866f068a119488b8161069a20ea1a2c65d0d2a0d14a0a483b86c217e428a936705c6498448a83d1a81249320b0d41f02be257c1a9926102c22e145a88f1f16c905862fc941f02be0d8441d816112be1644171941b100a0c04a13835324c20f4499f8ceb19ae5094677846728464b821e8c5f9283e057c1b0883b02c2257c2c882e3283620141809427191e0c7c1a983d10cb2504ca1484b50cee204c3d8882f090a4fac3128e54a853445c2338cde87a349841e894278cde16f42dd83870c1d0f465e18a9307a2334a78fcf1f10261ec44178b70a84b33ac32c8bd119f22d4c7f98cfc82c305841a985d110760b8c045834d0cde056ca0a864d05a9508e2598c9295232a441358afca1bb43746659421897231ea4a0c5e51281506e0f0828b05a94de65e884b3175105861a9834d283e0bfc41d815b011649842e8866f282a11940b08b5116ca12143db881b1e3e2e120b0c34d283e022c1a985d10cde20ec0ad9415191e0c7c0b0865908ca057c28a82e3222e4cfc675937928420644087902ea6f34cfc97051179de6437625a84b719093bce9bc867c82c3323ca0f831f05fe0bb40b0834d01160d4c2e8866f1076056ca0a858d0a2a17e4930816d058a2454a0581af21ba07b488b9421082249f4779941b284a12e4a11542594e607345715421896205fc76a8146a22f0d4c2fc816d2842102493e8ef3222e508e54881cd15f9445e33e88110ed22f0c7dcc2790cca0a8a779d1171f723c8c01e8ef2a8431454208817f1daa04f20b0c6f302c120ee0ad815702be022c2ba8573247220eca05541f8d7e323aa0ec64b249930ae6158c42a8372a2c0e68af89e2f198c5bf4b5399ba119c6644b5196a22d545ba84b316c52d465a98f1709722d425a9cb53096e2d82615c4b9185550665dc84b7174d4d9e044808d017e03349b351e5a3be440c29b91e4a82f502416a54158cba5004200923900d201ac068860f0b7d504e332866317b12d3e2238449169d504632987dc8bbf159c30185de96db1a3c3468b6ca81f111c30c483b8a5e20ea448c65311212d6e2fb8b5aa81b022c16c48e38f46238aa05c2e3281200e40ad924ca8130a2c1468038a80f0644079813ea80b15d40e252318cb248c2675c68f0d1a33aa72ec81d1cb94a2e08e928b0349500e41187c323e923fe22388fea803197434a828b0aea193a643c5e5190d4fae2f285f116054cfe2f2933ea7cb4f942f485eb15e94f9658c85f719654f8e2e08688a40f17949f24fe38be22b22159c6730565397e09381908fe709e454083f7839a0a4a1a2c28d0c9d0a5e0cb82d882c30fdc4068aff02c217ac1fb868d0cb20f1492883450fc21fcc4268cd30cd20a5a1a2c16107ee17ac3468659078a330466b87e10da2208c3f988150f86213466985710cde0d147dd8bc2868b197434a83c5050a193c1a2846527d613bc647814925321afa647c65d0bf2400a14bc5710b820a5a1fbce5f27c50a5e8118d7d0b79058658d83f702c2323c66a92450cb23f8c68481d5240e1b4431186271416046414b87630fd2381c5555207a4b61ecc4af94010232481aa00d2a113613f8e1368c6a9b331a3c6764c8f901a323a6bdc10f03151386270890c991f05849228b1b1a1233b40ea868f2469058664783370cb20f140b093e5106e0f942148cff14162c6c65a84471af5058664783f707fe0d4c1fd836119fe321c66a8659280205840958a0b19223f8c08c84b31b3245caa00cc9119da4fe62599342a7eb073495053f38cca45f2647c33707ee4fac4068cff190e19742fc900306a633549f686bb191e33b49a1c68f26854fb6635826d16354fae40683e8a7d3067c645817ca7bb49e4505533f8be22c62643c5f11635224e9d6818a88031a5401c828b0f210fde6438e5f0a0a11c427d8149078a4cfc9ee924519fe0fdc92285050cbe10049f58d1127d2224a9f5c98b141209b44e893e98d76245a9f3c22f05314cfe6438e5f078a4f749228cff267e0fde65a83f714154cfe92283511a122c6c64881d5097248d430d933ea7bb321c72f8659078a0d7467f93e506ae20dc22c8cb51636282c7f18d7b8ff6025c6bd4c87990e494423793dca7cb17bc2f88af2a0cb11bc8324c8799fe4f8c64350ad8cca2f6a643d251066e0fa41a893e50d1e11bc6438659215a3422643c4b120e2321a9f2cb0323f633829f1c35d27af0cdc1f44fcf9f9e186c31393ba9147043c45153d5a3fa204c31593d6a3f707542f891fb27aa4f8631093b4a03b407433e53dda0ca34429edc19f0a79491658d85f51a11224e32c8c6b163634240ea889327b63d72449c10f24890fde32c8b1b1a12025c0ea83f711261e8431187e0a7b71c94394925b0d32189c14b4c8b8cb21c94394925b0d32189c14a4c878972321c6458ae70bea) (ReplayFast.packedGroup 6 0x6dc64786bb051906de0db82e302be14249af880c8503198c845884c836f06dc0ab8b70836f0a041a9815724c22d9414092071b32055c17186571196232441187c3285205240db429788660f9a146cabd04da2d32140c15716ee055c9308b6502ae2dc414084b3190e4d0a140cb5702af0a34767814f24c20b8c40081570a12057c406936d1076493432684ff011a0a5c36541579b32200444c8659029e49849f682810d0a055c90386990ece0fd45e48b072542073454e43f58ae219646cc92070d321d9c1fa8915176a4a840e38ceb0b210fd632c83f5122b0f343fd43f599364d1463a4281a7da3664400865924c20fd490388230faa245490089490cb2481c41287cb0d321d9c1718467050232c45ec941f029250746bd42818cb2208c3ea828104f22b52140c8230faa0a0456ad1671769245693082e31b86052448a48e38cda238a48ac9491b32481c41287cb1d8a421ca0f826d15ed0fd69f6889907ea0d4c93085e51b3224544a4cb0704da315248ac6591d8a119c9a184b317563fcc64643f5a7da20040a785e505c60a1497283611b3249841fa8cc1127224544a443f59d8a4d0c33683f4929319b49b2846507ea4b820abc14f0cd2491c2b882e30bf214541b08353107616449b38157069a502ca0d81bb15aa16ea342c14f0cd2491c2b8926105c60a149b292e526d6370c0ad89490ae24d94142866924c20b8c75e86a50d0a1a0c24c85bd055a0b529b5c2e3050a4b9492385710bf20d842c8834d2816506c0dd8307284d4d7e926864d09fe4b7e2198ecca403326c6608cd322cf0f3442650879882507c62a4801829e4fb42e085c71132179434686590fba20048b38aeb210e2c5a8b3c68d0cb21f74400826d186a319c843c603210d3b1657f826d189535ee13c92a1052a071c08785910d62062a365d41d036e1b2a56bc60319f520ee28a85f906a60d849b3883a942f2b5c1388a169133053c767889892932524675c6a50da525262e085710b223af44248383037616f2471c4cf02c1226662e826d16190fd62588161857e1a220a7c28d170a0fd493082e3029e057c0b0828d0a123c0c90388e316c9224e352832a8adb12d4049429785c60a5c44c80c51b9a0b621facb77051b05840a7828d1a022e0432c920705c6057c28488250f4632dc223818d08ee023c27f83c507e90a360a78ceb02c20a34171815f2532481c28492610ada224c34688e3a75e062a449c4b505c6057c94c8509215a2f6c13c8d7b277515b632c8cd50d1a1b4492d889317850a360a7815f02c2481c67592990ada33fc3468bd3128a25249f988e3096e0a2c1468849190933ae0b0814f101a197417186950a121afc35b815f052e2dd444c80c506260b625c0c68d1a212dd6171815f1b852dbe21983e490eb1a343ee46cb90ea3af427f414f829e1b2c5b84b5b90321fbc2cc46cb829e1b2c5c247f38ae21fca365c14f24c22ddc5b284b524c205840a78b5b16c906de926828b051a21220a7c1610d96053c0db8cee96d718345aac25d04092cb61c183c28feb09e491841b799d61fd45968d110962119c32c93e5104a1f2c171942302922d5465b920527b2145c0db8bdc96ab33ac9f288250f96508c0a48dc2965b1fd49f29342836f0a040db8d0e8feb498466b414f82c2053c66f87f5096a481c32c8d99165a187c72a4b2da40e12d46cc92e08feb4984660414f82c21fd40a792071e3d250e15e8eb68fe70e0c30641b7870619bc76284a4829f33fc65f868f165a1fcc32c868f104a1f2c23391f501061b4492d88230ed205b41628b8b12862f4c13c8665054e0a4c91881b7008e053a3f9c659197e1b4492d8aef0fe62ec2596c2850d1e196465f88250f9633fc23382e3165a329a471c2e324991fd69308aed0d1e19643fa8aff178609e4368925b0526073454947f58fea4984576868f0cb20b8c1428cd5079a20943e588e309622d5423292d5249a145c8b34b5585c62cb68fa81492499238e32c868f104a1f2c6e18149240247d23fad261193515b69308cca829f1a3c3fa91f50ada03fc0a746cb82c21b2c55a926116a2238c5b58b2d16ba2d545b18b6f1702119c1e693f8965b1b2c0b0926111c62dac55a8b5116da3f245ba8b2d25be2c92596cab516da3f249af8b2d25be2c7a596c46727f220bc1e687b726d62cb29afcab525be2c825bac6cb02c249844718ab516a22db47e4935f0cf62c8a5b5cb51164e2dd45b08b6b16cd1b2e47181610d951ed63da8484a7f3110c24283f30f6b1e843da52018c3e45f274dc68d27e52dae3328e9a8d9749845b586cb24024f9467793f9192548069039200a5d71ec44175201896a36649f98bc91e3f12d49a146cba4c22dac65f86ca9d373a6c41746cb9e3e34020a7c14f0e3e1b2a5b5cccb15da335ca108d9927e62f0a576caed0bee17a457d4aed992e17ac5764ab9a4024bb2471d26111c62d440b094251f922ad45b682850d2a1f744098b5b15722dba5adcab526852ae693892e125d62daa55acab516b62ae2a14ce4f16be0f345c15425a4c22d92471c16111c6498466b82e327ca196467588250f960a14926814919de508e7278cb7079a3442159c2ff0565507e23391f4a82b008401b8366a67f1a3c3468cdaa5d7119463d48e382c2238c6cc8659240e3c7c25a8e55222f187c9704c7b8cba4baa471d2611b32)))) (q (q (ReplayFast.packedGroup 6 0x21060cb88408897038c22552878d724a1a712c0e11c495186281946082bb14240ae53638bf64d8a876c65921d94aae34a92aaa91719b435c82bf09bd522692880bca7ff01849ff4dab808636aa3a0c7410dca01c400381f89c1f0cc41c7923f1cd200540028e0ea90f020c96353e784661b4492d93e6a2e7195c8b95485870613441e1548389961a0aa40c1192695137e26f8686a4bb01641b34cc7899a1552640d25d2695221626b888498f3320463c84b9198d32ce2f285ef196551fe0508242a8fb3c2485190bd2152415c1089138a8f7022c04684fea8f312aca2284a8a8ef2bf4a175475a5aa51ce3268eb6a8e318fc320810c9b9b0b8c04580c901963734a06546f81e602c27edc0cb1fb551b633984aaa8d713347b64ba98a122ea2a34c5b30c9d384e1738e12a8cf119c2444bc18ce216f25d1cba3178111d623884751a2d0fa61f480bca6c715d40ee859097534d8c5d48038a7c34f8463654658072056c16c54639a4a4e1a5a4c673169151862918e80a8bf11bc9be46ff825e1bfaa2ec5230aad516e348868d1849516634786911825515e2fb85eb187940563379014a23b1aa40c84fbd9f7a08a488e4bf5811a2fd216bc19705ad4e9634993a484c3098406d5121a242089c1178fd2a2433f041149120a07702f481d8718a8ab0bbc59753a595fa23720aec15d2749237623b88dc9c8f088c27e412f825e391a725c0331c954c7e069818d0322022c9558103263e016405e8bf5866e00e25f9cbf317ea12dc6034bf3896a2fca955c03700661a4c68b92ab01ae514e9df80bca8330d0c1f14ba3a83212e45d154519e9a084c8aa544fa40a34327e4c6591f9151369bc8eb72897096c103544982fe051aa23c3192135511621b8388a86750cc58e53e1984e0bbc5ee4ba98a1211fc0ae8ba925b72dbc27f4ba98a124f8427d83e502ba48e25d3c08708424b6a5d1cba3174e12d45d454438bee2a1aa20c44307f150fe0208e30a87b19c457e864ea7f34fe4513543b807e01caa12ca4f14c20bbc5384f23a84a3c8c109910a97e712e45f95439839a2b32a1bc197095950d606280c3062150ce6888219184d50be339901495c72b9425a8ae29cab194ca098e5495fb0a1ca1740cf80d203440674ae995d22c2c2598afca8630b0c0a3506b8ca641aaa17c2890071116e216845aa85b3d6c109915e90f3006443c542b84ba081aa14c61f0909509e2218542a84b08541078f32a8473d44a10c21322b1507e424941d8ce611ec144864e8247144c239803902461252a0dd0dd28354de633982b69cb730345668b64985b196472d4bc1a6f22f02615cc2b186631242598c5a985730ac25b84b51859506e6498cd709663402a05c28f0675500e2879080a7f32b3452853ed820a041c32753e18a1213e25c6c27b04f22e3229fc6170a7d4f6613d84b520854ed61388a36819f033c18882b0a75f02840c653a588fe13ea9c2c4b716c93c5e78b8678a65f17bc49a5069a0d23302181c301060548be8fd8b82a453195446c43dba4524cbc1ed922ea6bf4e14675935f16354e160548ceb1c7a36649af8b8303aa48d299ec66f0b7521de43b8292a43f03140618312864b0b8c17f83249d371a3466a4e3d8a46203258cc50f0d72132c2ae46858b8a1a0a227c4531c79053e22a844f01b502a6342814f19ea053c3428d0924c202a4342814f1d362c643298b7d162639740e68aa69d3717ac5894b19896a333a4a4c279270a4fca342c94919fe4cf43428b0d12932c6432689490a263a6c2588e72929325240548e9b096a335274dcb19129202a474d8285163607548ae8bda9d372e0c4a4d261267a02a458c8285129212d457f85e70d1a487c5e14949a67a02a458c828504ee252474d8aca9293179c4a4533d957a2c641428b2f0152199499e8a369d37179c74d53858962491c24a536d896a2d929b5c68d280540a69f085808edf15dc3b74b19963233fc9b58b1920511a162f3868d0d0940a62f3868d0caa2c3436887e720514dae58c8b76a67b158c2f3933c86430c842c05365a76a4ff258cd2611631458e36887e724b60a4c3158580a16f130c75c4b198152194c58c8d99216e194c57f8cd522c62d9258cc2e326c902a6054814f1632342a9b2c15f24992c660548b1d015234440548b1917022e14342c1d50d092c662fa85e716314d7e32a8b028deb1bd422653458c961832982c7c325d90c863f48320a5cf043c8b34d3784f234da054cecf0151491e0879230a10f075484352458292062a900d3a51c0d459e2628eb8a11717143695087a60a2af2814c1d527f93fce223832c815302a40a78ebd98c609b45894dc3898a4e1475c4d7b899e1a22054c655029e33ac0548d991af609b458d8abd0ac61f843f48e0714411a1632a86849af7195456f8c6b22c62d32675c5e5248932c609384db092902a60af8509015219ac23b84ff22d2134c25540a98a12057c171936308ee39249b683df249a02a4a044ca9857e1a1a581c68d11b102a609280a9031d2bc695093a525cd2b56347868d16051e163c2831a929307549da92e6922b1a3c3468ce09197227c81447858f0a0a5244cc5670cce180c3e4c1f10b3117763e485dc87e70f341f9483b8a660fca400c27927811b2e5788ca88d0b48cc9fe43f5895212ac21b852e836f11141f9415784ba403a0a7c157029e) (q (ReplayFast.packedGroup 6 0x14c411080e1035a1cb497486bd0a16230c248855d2966101c4c78153080e0164248886c931f01642c78d9690db023c11c89dd06d2162c436898e93bb023c11c834f0bfd276e0188368936f00f404c486d811e4484797839122651c464618491091a24ba37ec6fd01c2088418b8531035a1cb4974803d01321cbc983826b00e11bf611086fd200221b237ec50b0d7a230c24885570aba38fc2918529241e0cd4216924300d60c5c298822101c206b439692e90e5e398c24694b30cbe26dc090808f0b760cd4216924300d6016407080390dfa0cd40358059007210b49218711037e054c77846fda606001408080990dfa06fc780822b1df926de02c81030802345a4cac0e1062e14c411081ad0e5e4c1ca638e3f0f7a230c24894b3090226542be89b70cea174c69c49b7844238fc4618491296626da4cac0e1062e14c411081ad0e5e4c1ca638e3f0f7a230c24894b3132a26de0a28127058227724cac491021e051415e8127134626544ed86650d7a142c298865f090219e469c88130b161d7c48b934b136d38fe18b8531044203840d6872f0f7a4c1c35e850b118612442ae94b309020e2c1d894c71a7312ec7b74d298a161af446184910aae34e42ae48a7837e38fa302c03d013208a48a545bb85ce0632205c43309ee0f9a150c3912091088611088c284c3138c0b2422184c252cc0b681710dfa102ca5e86bd062e142c32f8491091a155c0cb8d29058a0b7c48b830105fe0cac1108103114d08861c58407085a01640708531054201840d5872f0e5a1cac98392e304423b2419a9243241e0da4807858b0b0e183c2dd4221885a3c040408229048e08843c586050c1e3c32694d4b304c212446948eed863a05123abc75704e934a628586bd0922155c0b688330cbe52f420580e1296605c437e826100b20c5c29886b7080e0a840d5872f1cc634a2764c059071600f476494d10722162ca5b8369006e4fea764c03d00e24284109928d214d34a62038197085a0e2c098829b062a031422e42a18716531419a8ec920b10986a598261118612440a242618d7a142c73c88c30d7a05b419382df106605b435e865f297a102c1c594b302e210b41938059091a0b94359854900320c5c298848104c23c2c1a782a11a523bb4725859121563bfe2b8920e9ddb0b9435986fd10fa15d42c89381037e490c783905521763d3c8534d29890214c418b80e1296605c420594bd0a921af4216832705ca098478582a1091a34a401e86bd064e0b7c17294bd085a102c1c5817502e20384a5983170a6234a4776872f03553bb62c6834f085a05b437e865f260e428403888290a4609dca2c9207246209ac55e4d299dda3c1c78281ab292a1cbc77f8e63053e04c2150c0e106e253442c694c5299e00140d5872f0e5a4c1c73187bd25d252dc1c88d291dfa3c1409884bd08960a8499754b79e12532c85150ab81f6533a43ec2df00720af443e4f0b80b200641c580e1062e0da401b8031006a0cd4a5b82c103561cbc98390a10ba65342130c48d00b21af432f94bd08160e2ca59816d02e21bf4216832705be0b942a48019062e0d2c1ae845504c20b0415e85d3004a00e4a6890ab1e1542fe939947ca15742fc82c90c31e9e490c93990aa9e170e2c2e98f0aa9a343241c88f0a84c315241c58531005a03ec08294cf085a490c907864f0a5216ac2d78260a99f038445b94c4a1433c1c850803d2997085403854c59dda415c1c890548dfb110437e440b918612440b694b3062e14c424094c50206142c35e85571dbe065420554c582e20384a6594c4a99b1cc40d554cb83561cbc3de84baa9930cbc20e8376a98f00f403954c581c23c2401e94c3916206aaa60c0c301ae1172a5fc4291d9952f635e89218a162482a5ac01f296952ee13f82caa97306540b154b780b600e41a794a88df73dec37d8f7ea96b00d41b4540b806e00d4a05535da6ba04b2a59c6bd0a16135ca58d27d0ab936560778d94a95f15c42e08590a95b004400b882a9b7b0e346de482d876a20b2a55c4ff25be13eaa53c427083614ea9eac06100c60a9a6c4c2a7294e01846c4502985be13ec27f843306060b620f4c1e90c3a40a20f4d3d50cf1066602d819903d152a602d81e8a9071ae4a414d7b8cd635eaa53d303054d529621983e2a947193432084a8a9430c140b5549f88f612aaa4ec4dd0aa929e602d8bf494ef29dc3018a78a93716548cd46c184921b02542c5e50bde2a12a4cd2730411525e044823910e152562d48dd88e9f03dc03381970e9d4dbe20e832f06e903fe07f81509ddf14d4777527181ea10a41fe80af00460f8a48cc9190f0520e62828838919711242f688ca9ce703a403a4e6d8dca01ca3fdc5ef0ff537d6284815f05c639b24a8c2ef1165150640d87db034203c42a0492f8a2639ca48cc7731165230608c88ae917f144c093936e916709ec16548b1a61201ca2a2d4970cde2544497866f1162006448c867309860d446fa810f06ae22cc13c854525a522ce46a918111c122c645888c088c712e42319270916322c41a883571166460445f492fa92a2514a4b866100ce04fc087892f096a19dc40987b10915525e335895aa92b00642688918a9273ccc2ca8f46a923141427c5349a69219daa47c27f05de0a8a2a8c0430aa10cc620b8330a90719aca414cb18a2632c2a46c6bd1171) (ReplayFast.packedGroup 6 0x2d0c25a81191399536e62489d302322d2aa6cc6912461518e57e8eb6907f01fc12985db084220fca3154d78dde398c6a454d59e1a350aa69c65d0d8953460118388a70302149c054cf80b60db29acc0df26b1532e028812a9e1b015432e865f1e19531602c812a9e1b0cdc78654b780aa3bd2a59d2b327fe00541ba54a985b6064c16a42c185823b4a279c19509e6059a827d04f1e3951de2978e4701b54dae0848162a3a32f0c60682ef189544f65138a1314d13f4633584c50d0513c60b88dfe87ff0ffc27882969f4b00dca54491d82324744918490f8bd24daa483c19f24dd225e237913c90a7214c44b4905888e150a47dc1192461214e429890f120e241447788f584320234044808b012e3f447d283cd029623ea2b7c91d0add1776347869111e913a61e685e90bba13a2723c693019a0324046808b1c8d51be1d0813ea833022435286a904814e0612892caa41317f4904533d812e0fe2994c5f906a64d9a984c28525c94a66045928b850a0b6a8edc46f098212aa8b6c1710349452e248836aa267022c88dc2e105b13a7e2fc8e9ea22b48b46f08410a21f04842638142a1771a342f487dc9c9300d423e8e49297213e2858c2e1282d42ae34685e5278d429e13e811105293e6e6a88f9b1d4d3cc61c78f30a14318e435786ab01124b9411f80249e633cc47444f9b871e3a227ccc3ad09553c9e1c084aa9c03197432d85d31cc9379e20b837a9b8b280c0e9897c924719944914dad809e01f21d3c4b1021e0e9c09f41ad80e64c240d64dab83a620224cdc65d0cb6172a36ac0e700e50e9e25886ad0c621a8c31b83a70daa36ac93e8dc50aba3a9c6a48e630e5e36540b6899b074212aa6d5c3b91acd27ee0ba862e9337196c32f8b5102323e6c4fd84b71e4d1b56258865d0c62197c31b8e01009e34d425543a789621974318865b0c6e0e9c70084ab075a174a1d3c99b0daa3e6429c84b10c6218dc25584a9074e3b546b38d831d4e371407080f708b603f41f68daa874f0eb41d38ea69acf197432d85d28dab379c36a8e1f1b5a03f46a4870f0e2e1c143e090a11daa359c0218175023942861c583bf097614e470a46d5896218c431b909f071642846e28d490e2e1f0425d85390daa3a9a850c3b9213f19740f186af0d563ef282ad2b90f75379e258865d0c6218dc7008de703c612ac35786ab075a3ef676a823e933712c435686a30a6215747de899b1c021f446f3499b81ee41544dc8ed500fa359c01d80e102ea266c6d64fbd89621ab4351855d0a62197432d80471f7a415476a85d31b0603840ba899b1b8941561c583bf09761eec44e8d491b893ef632e865b1c020efc2e94f998cba197c6618a8b03a62d82548c15f2531160e0e985ed0b061fb43b38a91246d3d0e17c936e9e63016c77a4f2f83623ca612481f89e4f31dc08c89d89e1b100c1b64eed87863bb4785c4091c8938e6072936f07de38e2783c39f1aa13c162b090949e0314a42ab4b038bce2c0a77ac65d0cbe3142228c52708a13bc631886370ef53bb607a80f307850bee10e82fa859b09ec10c82cc9dd74cf483683830ba51f2633387c89d931f4c3ae4ead906613e2314c6291f3135b60108d6c9c7f016475c41e983a607a241ac5fb1069367e34786d09b2f17ec2c84d39a8ee00e216bc19505ad34de23b9418929f34a44a78f2e9a53084c10a911496f7017c5bd4d258d421a7411d903a96f701840328ef4946b017c07482470dd9282635886b303191d5e11082150ead2776237946c933703f494549958d621ad411f498f809251ba4c2c053245521f6a298337017921b62378eac8acb016446141db88764ca200bc22f002e002439e873503b617b42b2909490c71abc356818a900f021404190b08eb3199c0f8948e8dfb195c3ee44d58d7213543414605a2da471c2ca91da8adf3e2c8058171203111b65528a3503aa287a1e5c1cd039e2dea1b9c37316520734563437383a6073c55741eb808a08bc0f5844a8583084c7e642218082532a097c04100e502563988758800352cc0478d29000202f495d812e800321b4285865f11b61af407094b30442230c18b8531035a1cb49748d291c7e265437e84910aba155c216872b02a60254062824505820dcc000809886e7023c89082291dd60e4488d42c1931e078a04ac50b10da197c35e86b711b60384a59822111860c5c29881ad0e5e398c39692e91a5238fc4ca86fd0e2212442ab872b260e245c4198153091a13fc3988eed02d60dcc04a938103c6201c2c681bf0cc20b0469c86051e8609241e4c2130e81025607083cb012a0fb41e4409581c20f2c0b580191cc6016432f8121057a0b04236836910fa15f40d7809488db038401b940b040a198469c89dc8797027c04c8985131600f41e68f28812b023c7de80950793026c01e8eea812b4b640408095079227cc4de821907960f1c1be911a87931a3c1e683c910c628244d8899b0ade1b1c329866508da34da1b9c59325d203840b58d2506e6078c403858d037e19841608d390c0a367c7a146058c0a3cc269cc229013e2b54997898c9a4b082c10382af24e50dce97480e113ba08a4123809f130a25846928373079a3b0a4eed09f20be4424567437381c202041b9910e931f0d7422e437380ca0dcc3c540018102000401e878b1e4e1074794486d8e221bf44ca8e3f062e))) (q (ReplayFast.packedGroup 6 0x20c736c0fb04a64b2a698c00f1f0a3e442128f750106018412980fb006a00cc14d82dd040a4e1c38080d91efe4af43cb82c702aa138c9de8f87065e0df2007d2811efa3dd40078ebf1cda164c12980fb05ba1d061098d310e814a06a828e6c801f39b41c18035003e003c03e80c7248611eca7a84a89cdb00d494083891cda0e6c7c44e6d806a4a7475f93371cda106c7c894eb1f1d4a7601a928107420e22736c03525020e241c58f7504a603ec98192b3247e000c73652819eea094c07d8413086210ac7c38f89010e4cdc9595007874a3e3a3a8c29b04111c86144900684d31c8410e87510e3a4c440da829f104207dc134931480534a7401445b78b5e16dc3274253a5920914019820525924a047c8825904a54b1e1c7950d1d7d4a06964824500664dda771c5ad28d137e6a0490068fff357c6ad81c10386539c7c58021292a3e4406383810ffe01f475f47ff87261ffa68fc41b04b24b72582c2131ce50cce10794fb1ef508b62c9837a80df4ffc1ba400f866a511400795051ef9003e21b8f75094251142c98067001a357c6ad927d1f1201bc99b8f8f0b3e168c4148f9104ae521c0078f771f06013c04582d300fa50f4940406fa4fa3e2420d8f910e123e3a006c00d2a3e3afa006c00d07162c147c49337045a3e140378f7d01ae0e4c7c58f8f1bb2126c2c985a31f1a3e447ba92c104ae003ca438f8303263dda006cb051f12003420c8f8d045a3e14a8e806f1efa2c147c4800d08323e340cb8f831eea0a7c7bc8195258a4cdc29c831926b900365828f8906663e0c0c981971eea4b147c6800d1f164c0c38b877f1dc5003600692c686670ccc7ba806f1efa2c147c4933704aa003a006cb051f124cdc0378f7d2a0e020c001800d1eee064c7ba8f831a3e37e2a83cf8f045a3e1406b95071f2254462d18dd8aa0f2c147c4933700de3df4031825725ba4c1c039800525663dd299bc0ef1ef10cce2c9822d1f0a035c6ec8f8e845b3dd45828f891ef2105c0778e0f1d7e53dc7bc8b051f120e3420b806f1efa018c077822d0e2e398c3cb83750022092496e422d80de3df4098822d06654b1ea7a8ebe960b2c14a9152c188464b047c24b05960a3e0c0c98f75258a4b1c91f8e68a58f3e3c5828f83032e3e340c98f7901ce0ec49638f8525823ddc041806f1efa018c99b86eca583109c20f8f9125823e1a99bc06f259354447be52c7960a3e0c0c98f7701063de407381971f1a3dd40378f7d084654449634b05960a3dd2960c33d0e1137262f8938c960b01bc7be829f026201bc7be87152536084c0378f7d053e261c7bf437787f61172199c29f1f050b760768f78845b064c1168f74853b03a41104253a9fe3e0a06ac5a9040d01be03794f501a901be7bc8f75027e01bc9648f90845b4b14981406f9d7e039c03792c104a608b4001800506ed08b6037825301ce08b4038800d266d08b602f806f01ce094c58292bf1eee09640c98f8281ab03546af8d5b02820aac157822d067e5492116c1411eea035414d81310e1e1c5495e821d095a035415582ad05363de40378195258a06547bb8f831efe0b7416393151b92067c2948a5881ab01bc06180d51abe35646ae8d5b0416081471a8593004206bc0e181c12a0e3dfc7bd807d1f0a0e2c7ba9527032e06547c18f77258a0b74163930314721c3c38b88970a5a4b8c3cb8a5514ae20841bc8467045a0ccc14e552781aa081406180212a0e376c03e406faa3e01baa92d5191f1d547e7c780c31bf5542e2128f9080df0354037820b1eea3e04156950a80df3dd47c785a51f2216a47c284251d7e01bc75f80d52a3d542ea858f7880df3e147c88593053604c438b879706f60df40378011002a0dde1bb92caa6ef4ddc1035523a4fa3afa964d2c91f1d548638b879706f54b0621284271f0a126c7c6425385363dfc129808501aa08140dd8f7b03860084105860101864b0403e950707163e1421294b301de3e241df860ca5833afc9608f8f084a16a47c2550b9d7e0354a85829b2a3f38d4a77550b9f1e3afc0738f8301aa357c6ad92c91f220964a858f850b52081c7bf94e5010a3e342138fa2aa170964212854d1f4536360dd92b0905738d47bd950b0ead15360428f7e86ef094c7bf400790561e2c003854c83fb0cbc1bb400f80c20a7c00792dd25964c4400981fc801f00340078d8ca4433e44062841b084a109c2108f891f0a3e347c3838324a2148c91053778b4a3e3a93bd27700e9346612382270eae34649bb551d89363e2aa8dc01303f154661d685a9254a0e22a8bc2c502da058aa8ac24b0f15544e042825125b954461278f7ea55f0cec957550f848e3dfaa86c38d29ed542e1138f7eaa0f541c0109509874201f2a83c0c7074200dc1c495058b523e3aa79c42329e63e32a81c6151f11540671a8f7aa9ff0ab47c054fd874236b2a7dc7d11f1d53e610782131f1e3dec75f86150fa23e22a7bcf8b29eb04ec7c054bf87f652faa79c41d082e3e1c7c4808d0e9d53c627b92509cff39fc7ba54ef842a3deaa76d2d906f5168630a8f908b3b16842ce54eb873e1c22497c495125e493a611c1cd16f92f666338c2305de2f62a74cbd718c60bbc60f54e7893e126432754e58942128c93954e39896317425a8c6c95ff2c7458684b515fd538607381a2a9530b84a5454df844e08a47ca54dd896a) (q (ReplayFast.packedGroup 6 0x314a8081fb1d7e06cc00380dd018a003411086df0dce4c2c3ad8f7f0d9e05547c140b9801e07ec75f80b929dd06ce007829b03663df47ba81fb1d7e1e347bc41b385363dd400380dd03f63afc05c8f7b23fe088206acf7503f6105c21284231f1200667c880191f1902e60dd8007018a081c7c790510b4a542c7c2400f801e02e47be80d529fe07ec75f880529dd05560d98d18817302e406ac54d1eea001c06e81fb1d7e017c20240b983f6084c75f400f801e07ec75f80d5042a084c05c8f7b03763df206ac00701ba07ec75f805f1eea3e0c2a692dd2622398c0aa8f7d053e0354009812c82ab003c0fd8ebf02aa01047bd81bb000e07de062820482ab07ec75f805f000e03742a692be81ab0a7c0fb40b9800e03140fd8ebf042608147be400f9f06153414d800701ba07ec75f805f0f164b743958e631eea001c06e81fb1d7e017c007800d1ef22b3c18c82f71eee545ca70402983764aba003c0071f1202e40aa8f84800f07e47c38087000e02e439d8f84800f00a406a8f7d049207ec75f821305ba017c00341f981723e1421583331f1d00a605c8f8503f23e24014920e83f307e47c680d51efa092416e81fb1d7e084c73f8f8301723e14035841b082a3e447c3808d1b8100a600680b91f0a01ac0148f9108423e1c9108df0805307e47c680d51efa092416e81fb1d7e084c73f8f8301723e1403580291b8107e606a8f7d04920b740fd8ebf042639fc7c180b91f0a01ac0068419084e107c7c48f911f0e097c6f840b981aa3df412482dd01723e442128252817307e405c8f8883f33dfc06a8f7d010a105c0fd8ebf071e092410982dd00be35aa06ac0d504ba3e44a818f8f03f252fc7c341f981aa3dfc12e8f910bb6096c7c182dd03f2363437d83191ef107e60fd8ebf042a36347bd40d580d2003406a8f891be23e1c1be81f91f090df606a8f8900d2003421580db00623e3c2d483a51bc107e606a8f8901723e44126832f083a021c16e81fb1d7e017c96e92d906fa093416e81fb1d7e017c72686df0b264c841108f7a81ab3e3c06a85a50b41035606a8f85001a18540fc893e81ab16a406a85a9001a10e449f433387620dda163cf4300e90a86020927684d349cc103421d80fa4a94a6841fb9f1e08747c881fb1f0a0eb419a870883f7543c7ba81fb1f124cdca7b820d882e0e341068011296508760fd9502841b0e3403741fb809e369a0fccf91086a3e1c963832f010e019499b84131efe091c3ce40d58ffe03520aac3351f1e1854a758f908173055407b8ebf1f1e10bc7c0821d1efa084c12482dd04d2164c05c8f8b07761a042e9858d1ef606c40fc92c30dbe088205ccf8f0b463e142c9815501ee3afc217821d1efa084c1248f7905ba180421e8d591aba083403b86c10dbe1b9c05c92c30eb60b1c7c681fb062e0c6414d8ed91f0509a60aa842f07c1087606288ce82ab10bc7c7800d04d209247c7821d1f020b7421782a11f160eec34084610ba215242c985a31f1a3e1405c815485433e3c10e927d1d7e3de416e842f041a01dc372873107620a82163cdc904e90a8616e842f001a118443d88790a62036c12f92031f050876217800d043a3df410983331d7d09a67be821d84ba169449f420d872254447c2414f866a53aa05cc4231f0a0e9496040199ef23afc00c814f0053003c017801d006202347c38f8f083a3e142d183a5212d006601480b9001e0034034806b1efa3e143c68f4f0426107400c829b1f063e1c03b8ed90dca0c5c10683150e624b147bb82c5035614c4163414f9ef23afc01480b9082609a47be814f1f060c64272829b043a14c42a4935d03561844002872f0b6a16949838f8505421b5210ec29b1ef20c6475f802907923ddc9cb8715043a4c547bf44e59f060c6475f8029017202ec41543c99abe356c272414f9ef23afc1348f7d0052357c6ad814f079213963798f87083a3e142da94e5040d0f260068029258a3ddc16382c529fe0c520a7c413001a15240a78db10b6a16cc7c2841d1f0e34dc2554269805202e405d800d0f1a3d3c14d8f831db20c5418b82c504d24b147bb82c70a6206ac6d887310b260f22163cad309c6184c73442698826003406d800f1abe356c169820d1f0e10747c284a11bd2404a106c6f31c263b7a014c25d04be3df47a78f82801f00340168027006a3dd40078f8500523ddc1068413084a108c20e84171f223e347c38f8909ee0f8c3798f79029e097412f8f7d1f0649f47a78ebe84a71654a7c8154841b0b742a68f7504a603ec95941558f2a52b41be402982aa3e0c0168029004e00341068f7d0292003c7c28f75006a007c16394f31d7e3de43c6829b04d10b1e0aa8f83005a00a4013800d029200d400f82c7053637e418a42c781063dd416e8e6c84d30c54a04873682ab00a416e820d1efa3dd4272800f1f0a3dd4013802d001a104c20b80db1f1203dc75f8f4f1ef100a616e80291f2208347be814928e23dd40078f8504a603ec006825f1f063dfc14f82c704d24a040aa8423082e138c7c68f89266211ec98c402985ba003c7c28425041a3df42ca8f7501060184129934d0e024a6c3cb94f90051083616e81491a6208340198751250108360078f85006610947c8825d0e420832698c0331a62096ca7f82049a630b742c98f831f1e1694698800f1f0a3e4421292819eea) (ReplayFast.packedGroup 6 0x27062f289c11705472e2f28beca2db0b948b691ca894f129c27c51cb8bca31aa8b6c2e105d2452c35a91cb23e61acc8b682ef2402148c3c2c5e50f0948862f28a0aa40311dc74084f9029220242549227095a071c19e8431248647fe1cf8590a3e717945c151cd84e228e28e5c2e5173e09c4527455387be37dc291855308a6129a4e0c9c102323022612c41525951e165c18cff141630945ed8cd504f2067c08c82ef0f09466664d89e516be300c5da811904f20bbc14a875d0ebe4be43c18951063605240cf9461194d452e8a5916d8bda1794684513788ee0ccc89b89dd0ef63e3c91651638cd612aa8a5c4770d6a0ba41708357069e0d7426383330ef62dbc253513788ee51ec263833328ba3924892c5452739448e7228238894f11dc253511d8c8212aa887c35708ee19ac8b38fd1098a0d3c3bd85c1094e511425542a985520c32866cccf253e280a84bc54526e141ee4ff8b8319e2341c93c8ccc913f227c27f5069821205a2724c121025200e237dc66f0df50836077820c912f197c44b43df87be392251ac08514694186173947e9f231a547c8505f8afa4d7a82ac41d27bd414635e8e78a00f1af493a50038a6200a237fd2bb0dfd3fd606f94c693bb131c4ee40ff82de03fa7f9c2bd29413a1e2828e869e1703d47854fd58cbe517a7e1c2e328c9397632c8e5c9f2f195c8cc4f918d424c7a578c5e715e1237634988dc889f14342274f8f850e4f4a0f7c1ef1a9126564ca81e29b0f0e6c6c34f8d88de4984a48816480af015c9354f8b81c245b27c4c403244a498441e4f878412081c14d8245259526de11489b69a47015419b840306d10dde21483768c7f18fc6914f8584b6082a7c1c33524f515fe32987e10fba1fa440986790c3a15fa314c4b50c513e062628d5e9eff3dfc0544ca989b632a27bfc5fd20053df6409877329753dee334902324464fbc12e8e349ef317bca074f778ae2488c9dc85b89eeb08040e24f438d7a0b9c1954f118a1e1572787c10f24893c0625b882e9d8317f473e4ebf8be21b4275ac65d27953ab626684ac9cf3142c73c44e18b8a138274bc11909151b0e08c8176885f157493e813e84fb343c3018d10822310bc2304017841e06c4031822f008a020439e801725d21cd436181530896076413e85ef022248c273fc66f095539b6625811913a9399e2f689ce9c9b021498e4e0f80b2452a43dc87b29be3e5a6fcc4710982148c6fb8337094d37c672589889bc34bf494742b5856a0adc12d82689ba317bc7f94dc98ac20b3a6b5c6571d2d357e2378eb900b20da46aec3350955356e93482a29ab31aec9c44d1983a648da57acd1915e934de0e98ad29a333464698c271144134667678ade95eb14c457f4ad38cb2458a55ccc49127f0afc49ec4d3268d24e640b82c2922f442c892829f20c10eee1dd8458919f105c707487784f621da465c65d06c24e9244fc16302d2065427c487b811e537c117905e90f300cc01b94151d3e0daa415d4290ced208635e89168fff108c29a837520aa12ea366c18d00a2062a0c7c05700a6063a1ecc1b507b22082129c21904a5075e36886230afd041e083907a8397149c2aa842b095906862598659089217b444f88cb246a4b8419687d7294e072c0eb846908d6068413386cc8f3b0dfc339846f0cbe0d641d0839f15fa1d4c887937924e600e23cac5f30bd234223bdcead26b51d4675a926e8e83040c0b2473b80a24732390c051015d1c0625888908df713443bd46cf8d9e08541078f108d9f3c3c10990cc8c271a449e345dfa2ee450c1088f728b6716441d08f6c8b43188c8fe43e185d2062a014c0290c42187466f83e119ca2dc42a6ca9d03a6480414944e588f20e1425543fd8d521ad478043e196e20f843328bc90cc633a4266854d09ca0ff22a6c54d07c2198c67485710cba19842dc83fd0cc633a41c18c7f070e0e1449e8665179224e433084b71982016c21c846f15fa399c2db454d899a0f843328bc90cc633a42b88a9d0cc20ff427285b90b2233b492885fb160e073489191430bb644da272c5a90b86277483443e18cca2f243318ce90ae2198430d86530b7e0e0c63f8b7107fa12dc66083e106ba496c8f98ca0805300a466f443985560804946887d285e4aba014cb710cc633a43328bc90c022a741fe80291982230c08784391fea339221cc57106ba0d5c1f08ca118fe1d8c22285ef1ba100a6258893d0cc633a449c8661096e31fc1c184ab0c6e1914326847b080a3394014826b160d10162f681e88053170c91185fb00524fba1feca9d0cc633a43328bc90c3e187433e88130fca1d7c3d88e0719ca15c41f0848519810f8646193c5021e4d2c60943c98c3622421d2cb0b088e2bd21bec3a90b5248b205cc0b91f86089c7ea43238d4a1acc19140a583b60292199c4c71d710bde08c92d709150b762fb8ec084a717942ef42218c0618620fdc215073107e634781b38cae2ae20aac40327ad03561738326817308bc114912280331a9c88e400f87fa48ac01191ca801b03bc6eb4007aa1e001c0fd8ebf042602e47be4007801e07ec00380f900323e1c7bc80d51f0a3dd475f800d1efa055436f889d2586401c91685932a3639a200ccf7503f6108420f801882ab3de40068f7d1eea07ec75f800701f2003c06a8f8501ba01c4002920f0b261d02006c1b3000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc128853b0962131c468453b922631744ea8653104a1c9c3ee87d72426312ca718e6d0d864fcc7fc853b2082067461244878056296c32982e105d21a443ee87d7123a20cc28b848716ee267c9ed84b1096a484c5b2448794b6052401584870962131c3488761038e194c13d86d10f661f7440982e9167a20ac4f744878d2200ac17082e914b61d840e3865310464be40a488b305da09ec48e852d26d620cc23b84ab24262cf44fe848713de12d42db93a6967b194c412872705d223ec7be81791677023c11c4a5b85d20b8448e88330a2e052410d82e5005628346808b8518da309c0cf86590d22024c41284b10e4e484c3618cd693c7131c909491d88ee12a4268891c938f28345c28c2719ae10fe348843e923b11dc17084a9096200ac4e3867d10262724258821b05c20ba448e8c19098e45b248ec02b12392726329933b1671271e17282e105d2086c0158b85096219645068d0118da309c649819f0d2240aa48ec6911121232e556827118d921ae070809c90a30bbca5d448785de26ca10dc21b07bf19ac23b8523099612a210dc2e105d2086c01582e507be2ce417282e105d200ac10d83df0d521ad42438c0d07be27143ecc7d90232189c7cb82948fb319642a9c8250f6e24721efc6a90d6a121c1ef899f0d224ed459e8b43167e195c3f087e90aa62cec924908b168a37245a345538dfa1f5c32b8443096645cc2a1817510a10f7e24383de8a7b271c25989cc890f19ac23b91671fa2131488791630ef6357c21883831bb10f7e32c8691127e205c1ef876110461da44ea8dc512fa26cc2e08759140d0f7e13d86590d2223ec34c92310f1239b47be91d10635086e354881705ca0b84174802b09a6086a1eec64b0569086e10d86b50d520f742e083df094e154c28b8487276a2d32243d45b0a7a121c3c244a788ee129a3c2c271154d121e2438a0b138a371413d9364890f516c243878519fe2a8466581d31b851e1632c819f24ca34dc2248a7c8a7b29c469b8c6287bb1ad410d83dd07be19ac23b83890955121e32c8119104a48c43db862d04f6121c5fc84b3183110fe08c904a86fb195c32c8a2c84370f7433586a9211610fc369402b8d5214f449f837d0a460ba48a585ef0056086c65b471d8bca325a2a0c289109100ae174914b06fa148c015835314b5118e5058cff24f2335221fc4771bb20ed4255402b86fa14ac29182e105d214f4339914b08ee1ad4a3d86a90056425c49f84ab087e4d6c19e84630c960f944658a5a88c748b4354893f08ee1a8463d8a5a887f14b433986af0d424dac0b188dd067e007ca2285711b690bde3399169095500ae015837d0a46452c26982e914b5086e45a8b5e819f43345be40478bce32d2015c37d09361ad417082e90962148c28b853d229617bc23b947b09c60b9426980cf02762dec01582f70f0a011c2b890df1195011e3ec89d5141627144be89ef133e27f44ef8a0710d609ec46691ef08c641ac82180470226204c40d854108d207243b987db0d8e14ec38e843f01fe4b7410d8e568fb31f64468cc4b24da2d323ecc89f27b61f6440a86770cc647bc646489f96ee49b4665478585ca0b84174914b06fa148c28b8b85141a1e14613934b0232335a3c2c7650fb634049ed8c6c85ef0bdc65b402b88ee0ba417086b5006e00ac01a802317ea227a17bcb5f0cfa204c3d889e51d2e326a067d14b06fa148c26986b505c20ba4258852d0a7a19cc2f7847728f60b9435786a1019e1e14325936b26b60cdc4658b5f116a30044f182f7193122d665389e524f2326a3c2cc7b05690df629e867308ee1ad4a3d86a10d6613e496a91eb00d60cf45bc837d099e22d463d8d4d295d0df65bc878508ee1ad427c853d05d20b8474091eb067a01ac96a84b10ce60a6c8a585ef28f60b9411288d106fa0ea415882bb0c962bf49b588cb03be530409d813900aa185c73d8c3f186e2cf493689c89cf73b747ef83191cf640c27efc6cf1e3243c482d913921ad39ee18c8fdf1c5a41fa468c4770d6a13e48f5833d00d651ec35086b311a231ec9f78d4d83be2bf2468c6b511a12de629e82e922962de22dbc6af0d4216dc15d4b7988ee4b5426984cd14b717b42f2907a8f0b14f423b82e905c21ad474092d5096247ac0a484f90ce60b9435786a105da43540c9825b26d6058c15b8033003e1e14268882716f2134c09d81e7129e26844598775102a19f479a85e71549268652d85e714b91e1635782e10d6a3a04174819326d623742b888d08a7b1e14258914b05d20b841729199134239ec29e82ef1366474408c88cd09a62f7229ec785099a14f44d082e9229635347becccb033e27ba6a6c53d1cf6268417082e922961e148cc84b109c6134c6a68119033e23346804d4d84f628344d988cd0db619ec6a68f7c8a7b0b84174914b0f0a466473d827b134212c423b86b506361e0c3c3875f0ee61f6c14a88b30292518427d85170a7a332c812c11913f939ee59789a105c20ba48a58785233212c417790251cf6267c0cf84cd16ed40963c284d31709268617289a116992e6664086c293430b943c284d318da0b943c282e105d2452c8cc84b1204a26849368b98a04b19947369024a3332ce425884d3181a466408c89c4a3332334613516d938a303493c8c268f0b452c2f782e905c20b948b691cb23321aa435a85530f09) (ReplayFast.packedGroup 6 0xb9417081f9125a24e459d86a90d6a0ba4015809509622474461810f17e231b414a875d0f86275462a814b0aae145c275861f0a8d2cee13b827904f6237c5c34ab991be247c57e4a5b8052151a49cc93903f20254258863d0d521ad48ed89c7a41e15724c3d4451ed924e60fc855f125a0b94170802b118615c4a2c810f12722fa462f827b0bca48c249cc659206924b61728b4c923f0cd44ee491d9186043c237866b2906458c1cf8335095251142e0861304ee247414a8b4c923b31ac3b187e91dc2318a468c5c11083311468c8a6283f302540fc84b10d6a1aa42ab483f829604645cc4809a6c621220fcc517012a00ac17482e105ca1aa4404883f127e27545f88c55189631b40a584b7186a114c62085ef03f120fe01582e10a2e0ba41728b9f13aa2fc45a68c55189639b4233814b09d63f143e34809812a12c43c6c6b50d5215723aacb8711822cc204ac6b50d52133404a855c8e2b2ae45a58c5329b6024a068c67300d201ac06884ab062224b22cbc0cb15fa165a29dcb39138a046460642fb965e26cc08c8bc28553016c2c68d3482cf31545a68c4b1cda024a04ac2e100560ba42788167099a0aa404a9057053614c41728225216a1d5429d878d1e1203a43ab880902620bec38a4809a16a42f415690a9042629444048a268f1b04d484d900b01da03f49ae47558496092485e82ad215114ee170802b05d213c40b384cd0552025482b829b0d6a1aa411287551e1204d42ab909b288e402c71690bd1f5a49c4420853a8eab0b8401582e909e2059c26682a9012a415c14d8755217a0ab4854878d21351d56170802b05d213c40b384cd0552511a04ac4cd05c200ac17484f102ce0aa429882e5061a42f485a944704960b943548225012a24e43aa8f091b4e04d484d803b00923eb42b78dfe8eab0b94161822501d21d5c10990a3215238d412e8d45037616a4811805b03cd02561258095213513c626683fc8553133415484f11fb2133427882e90d521d540a2409581da09d404a81aa89e30aa426682e909e23c2c7db44f18a62133415484f101ce20fc7ce823d0e2a398c91f929b0e5e1b940d582e105ca0a7418c8fc11fc24a341868fd31f960a6c1098986907f0ba478544f189e21334154872f1cc608f417486a91df21d547ce44f18a62133415484f1021e0aa4266853105d21aa409f875502923edc2b788d08eab20f42278ed489e320fc11e8e630e5e1d5409a901909e2234607681a48eab0ba47858ed089e305241748f0b0add0aa615484cd0a620ba435a86a9044a13c43aa81711f1637fc3978043007a398c11e883f9ff204d477c4755899a417411e870f247e4ba4372842f026a3c6c3aa8ff507da0e2c415d2552989165e339859728c50aa601582e905c20b9411284cd24161aa473c88c31066159429882a9026a42d426685310aca230c3548e7924160aa409a8f0b1fb2230c09a84cd0a6213c683c823d1cc61cbc7c590ea85533c2c23786af0d42051446882a910550f6606f8d9a85530484237806b0946483c19a82a91bd24df43099103231247647f691e702e2038441f42a9828a048415484f11c9249cc1ec44f1805e0a3c15583d989e23e747f08fd307b23f2a278c91d1df2417401e84f0923b08f4731872f1f1643cc87083d921b123460a28f0b10660484237909b1f5a038446884a3241e0cd4035891d0552247c017828f21920aac9fd947c923f048435786a11c92015c85f491d8d42184c86448d188de20ae8b189dd0585184e23788970b3e39fa2b6c421259510fe1f7843e8a77426c82b90c5174e432a21fc41507d5086e237921082c74e640a587af0f6e4be440d8e8b0595024e96b9398805700ac26686a90d6a5174015c2e505c20ba4015821b012619cc0b1843f0cc215b45bb853b183115b6172856d0c262d322b6c6b505ca0b8417484770056086c049867302c610fc2b6882b0c27024c33982e505c20ba435a802b043619840b1843f0a762e4c13c8333021e151a29dc69104f614ec309482ba8aa2ce22b6c653061a20ac4cf856d169920ae4688bf110562e7a468c653061a15b44e289b310571a444a4456d833e37cc90e443f941a34045c28c6d184e2f740cf865911a10bde087833282c70b9417082e90056086c04986610cde19cc0b18b7713fa30646658b8d0d2223ea0b1c9c71f92058c348916d1671058e0b189d5169a247c625416382c6267c95a89ee82c7067c72a8b89096a4742049c21b05ca0b84174802b08ee1ad40b184fb0a2e024c4e38fc908ee0bdc5bb899f169a2ce45b2819f0d2215b217bc2f713fa306421f8cca85ef45b434882f70fba1f5c409891f18964f6ca0d86fb25a6334a17bc9c513de1a4425a91172569024e17282e105d200ac10d86b502c64d6c23b84fb01261abc35084c7066604840949097021e2fd417b81bf10562d348318bf090570ba4170882b133e418c4e2482b8ca60b844158b7716722cbc0cf88d18d220bbc5c4482b85c220ac60c8b8d29b120ae0cf8c8b167605f2049c517141a34045c28c6d184e067c32c827b0d22024c29dc4b1248e484a17bc4770d6a0cdc35786a10d5244dc1a882f6890f49cc15c416385d20b8448e88330436058c59c8c1913c645b20b1ca5b0ca60b84174891d0a5a058c07d84f71066145c0a4821b05ca00ac348882325f2121c4ea8b4d185a)) (q (ReplayFast.packedGroup 6 0x3e3c0cdc33313ba0cd4724417991de23ac23784b109723ae45ef835106ae0d1c5f08be91c9217cc8c0894917d63e3c5c3405d85c20ba44e28163022e01740bbc19f1f9e19f440d87db0c2d01760b184b902ee12c425c8095224a067c0b1811700ba498c3c187230ebe05f414c808f038e08e20bbc02b05c202242ee88f104720d441ab81c711e623e42f98ad280bb0bb423786b51d7200ac1708163022e0b9435786a1087e05dc0be808f033619bca2c8bf906ae05e4a74894900ba2e3a0cdc12105c21abc350940b00ae08e20bcc2e105f505de392925b102a3b920b1c2e1167205e404a802b05d20b9408b82e10d6a1acc112821f1686121c5b38b6108ce052c45d86910cea194c24487af0f721edc3e187291036209472784eb02ee05ec1e283f10a2e107c0478b59082214ec29f816902c6402c5a884b726b20ecc76b4163833612c433d816305e23fc229fc47b242212c433e453b8336052ca62847b0206484425881390cf6058c82982f185e23e8a243c179012a00ac10f8b67029622f41728b43128a1ad435786a108de0ccc09084c70252121c29d88130a7e2ae47dd8b268a7f22f44a2876f25a62dca29dc7730f8a52ec1658b270c5a3ffc96a4487917a251417682ef087e2c9a10fc02b16e20b9408b8179043e067c496443f825211bc33989dd15720cd432584871c91087e348865324de1d4439287290e4e1ecc3ef8787043e2d3418d82ef0a7e2d944368b2e843f12d49cc417985d2267a08bc9db012a087c08b936d16ed045e4ed8095043e0ba408b889f132d045e10f802b16e20b9410f8b4d0a76087c4ed8b6505d208944cf88c7022e052c0cf867d1f4e204c40d82f10e461f143ed81791c9e150c071843e93b71ad417b4463803a276a10fc10f0d6a0ccc10f82e905ca39b210fc53b021e194c04a802b0d6a290c85b89df0232087c53f846314aa052c65d81e915112a362f68bba88c7277c0878a430d6a42dc08c821f08c617b454644638056043c29d8a430d6a42dc4ef8119043e118c2f68cba88c70254174846303a6033a231cacd0ece2074231861f0cf1118e566875d0f86052c7f584ef0bae118a53fc6911253330c68c8a8a843f277c08c80950d6a043c52190b70a76087c3298a7f2676204c59e892917712cf63598a430a761a4401586b5021e42dc53f8761038e2cdc4ef86532676204c08c8a5502964b4c65e4929812a25144948b3525a6331259bc5c327dd29fe4ef8119021e290c35a90b70bde09c41a98a7e966b170c59a49efa256083c8aa49df821e025417486b513be12c475c89fd096a27ba59ac6af0d424d8c2b8941e93bf0ba401589f5021e0ba435a833313be27ba521c02b05d22cd4521811913be27d2521c6b5021e0ccc17489ef00561ad4087833319822cd429d8b37029609ec33e90431026071c3918a42966f02541749025012a1ad4087833319952cd633a80950d6a043c199941a9233246418d4a558d221d8434c81c70e52290e11c808f1ca1185e30b8542938f112477b49bd8bca224229dc10f0d6a0ccc1708b3905c20ba429d802b138e04644de89df88ce3bca4e3c2e105d21ad4172827f05c21e3229dc6b505ca0b84174827f012a043c2588eb90a761e361388a548a7712d44df81191669087e35a810f0666087c17082e90a7514fe28b853e8db7159c3e4427f821e26d4598811906662f8a10fc2e505d2025410f827f29ba00ac332867710261ec436d8119105e2d0236dc2e905ca20bc4e5427f80560b94174821f0d22043c35a827f0666059a13fc6b505ca19d404a865309623ae4615878d0fba17bc2f68c3706a6311210fc27f0cca089417789c70cf61b6c40988111a921dcc3b4870f23da0a8c971824f036a42ac10f49c785ca19d4258829b021e24e616181408f1b204c7dd42ab8cca0aaa17dc35706a22cf20fcc5270aad0346233934e812b034404a84b100560ba417086b50d5207e45c982fb0f1a155a17dc10f11860bea3c6c517165e09ec4d98bc902961a449a5875d0f864be42768e572462175c5ed41f983f200ac174878d276a09fc138897d153a052c4a8877524b60a54a40810f11862a4a3c6c1f90b6f0b841388a6089e3179437e431184e2290a155c27f0a8d034604a84b10d6a1aa406889dd138e1aa40688e790a4e277404a84b1066a230c0908673273a159423782e109e224fc17286af0d420e0c7c78039017e032c30783110b6e192c3c6845d06ba3bac155842fa4fa05121fec27112f506ce188947481a30344087842e81a300ac17486a9127e034404a853107fa145c49c81b3198233bc0148b71200a52020d9c6910296277c9a58b8516ca12dc0d985ef16ae113c5af49df8eba1d9c3e1881d09d6187c233867919ad24e63488a0d133e21bc13d9231089e24062f789e490df27bc25b89de87fb1aa404a84b10d6a155a068c6a9127e0b844808095096200ac17482e105ca1ad435786a10d520ff4a2c855d01a224e452f8b370cb210bc0878b3f183a074c14c876710dd10be04a84b10d6a1aa42174939812a12c435a86a9085e1ad417080950d421abc17484b10d52157417283fd01a22cfc5308b39183e24e40f44b3f967e19cca62847b283a3bfc2554b3f8aca04847478ab881a312c40684b3d8bda17bc5fe49398bda307a1fec09509620ff248ec141028a012c09541f98d42) (q (ReplayFast.packedGroup 6 0x2d3211ac5ed046905ee170817b012a00ac29f82ca89db13b47e8453f8d5209c449f8a23146228bc512819f02960c42276c4d3127e19ac237916309da502c1cf944485970ba416544ef85de45e43ac44ed8cd611bc26284a8887f1954581417b80522e120b1c02902f62e14172802902f6058c63642f1915e497c428416385e20254014802b02f6058c170843f04e2297a21fd34b0eca1c9c196814b19dd0cb67ae8d0085e300a40bd81630232276c66b419d866633220bdc1630cde025401582e50d6a1aa435982f10d1e13bc196819d09621a0c2e0817b087e043c08c916712521ad4172809502c60bc4277832d0d52067425886b3005605ec21f810f22ce046433786830b82052c32c8a5509d717b4667443f829614fa0bdc66f09621a0c2e0814b04f61a3c84585b726961d743b287c30e4e49bc0bd808f087e299c68c8c56887f12c4347853524624bb427584ed08ca0f1421f8f810952485420845b7821e04648b38840833b0cb4277816305e21a3c04a802b05d20b8417286b50d5e1a8435485b7033a043c08c916711a2205a0cec19d0bae3f440498c428baf17045338c5703a617b443b419d8296024c9a5875d0eca4be439388b324de0bb40ce8c4b09a64d1c40b85c10cde11bc8b391630c2604d445385a920d251f22dbc2f102c60cb40a584ef012a16dc29fc53f19023d7229fc6a9102e052c34785c10cb21aa449f934b0eba496c97c88510a7e2f2a2dbc2f102c60cb40a584ef012a1ad4354810f0232459c2db893f102e2ee42e08a8b05de36ac66145b78d6a043c8b384ef02c60464178832d02961964354819f0b6e170449f8a5506222a322dbc6a9102d0cb6277816305e2025417482e105ca1ad435486b3044a16dc19685dd0d1e205c2e085d68bbb1a3c40b908b0b8219642ee89c704e226822eeca531a322fda196c27f17ce1a3c8458bdf089223a447686590bba2fa42f68d19104a0cb49c687db033a0934a5392928bbb1704a578fd1038e3d7c5f145b789de0bc4347866f05c20b9435484b10d0617042db8be91a3229422ebca591a323052277c2e105ca13bc5988271144913be1788163012a0b942778b4c8a7f17b436844ef84e2052c3548a31033e0c4449f8a2286230bbc3c0885085e300ac17082e50d520bc45f28b4114ca1a4440b85c11a32313a178c6a902c6025401582e105e224fc40b85c1062209c454a4311862209c454b43118cb217b418883f184e2295a188c691243a0bee177831085e31aa45998b670d2224fc40b8b250b820bbc5b485ed0caa48720b1c2e500560ba40b189cb034309c44b841638d520b9417480950052058c0d0827112e5068635482e505d200a40b181a1059709c44b141a183420ba401486a905ca0ff40b141a18d521ad417282e105d200a40b1868f2116205c2e0827112ce09ec0d042ab9a3226b20d0c96b108e210c4ba85ed034248c4973896e82c71a3c4c989d3102e170408bc9691cce34dc4e7405d93ba05e443640298556058c02e827b0d22045c04a802b26961d743e192f905960bc42a3861f0052052c9188e5709de175c67f42f1a6961d9c40e91ee8597025417489fd02c6045c02e934b0ece20748f782ab82c6017413d8691022e00ac17486b50d5e1a8417882cb05560bec1f8853f06ae15fe918855386a225fa29fc46f10aa215c29f89a287e34d2c3b2872704f61a44483923118fe0d5c2f68ce485f7058c08b805d05964d2c3b2872705e200ac1f8890705f50fc608b816305e20ba48ee805d04f61a4491882ab26961d9c40e885b10b2275c4d385ed13d22cd496989ea85f7477466042cb85e2058c02e827b0d22045c17282fb246247741f882cb087f17b462243f18bda30ba165c163022e01749a5875d25f2025401582e505d209ec34892310d6a1abc35084c3216e0d4489283f10aa615fc4e78c4f1216052c16582ed087d15fe2f985e718790fc69a587650e4e1d743e1827b0d2248c417482e50cca4eec2f689cf189e30ec0a5926f02f614d41f884ec8aa72e742f98b968a7f2774436819b066a3e3ca22453b89a2050448e803308f6041437d944c85f70b94178816300ba09ec348811724620bec1ab835d0bde30a217dd1dd18950bc61788095128a058c02e811700564d2c3b3881d05f614ec0a58c7d12660aac5e28b3525a6336229dc163022e01749a58767103a0bc404a894505d2276443082ab13562cd496989f685f70254174853b05f627f229dc163022e017413d802b14b50bee0b1811700ba4d2c3ae827b0eca1c9c3e182f10d220254918817b190a0d5c17d83f11c9e332a17dc163012a0ba41ab835311690bc604a8cf50bda058c02e811720c50176178816305c2025402e802b181e1a3c08b82fb182a121c2f7835d17f5121e329903e85f717b42bf42f182c60b8404a805d0056303c34782e9137e045c60388cd17e6087c2f685ef182a0d4c5fd421f8ca6154a0bbc6651dcd017610f82e100ba045c0b18177096a1e320bbc2e905c223340bb89ba843f01741708163022e0b948ee8be282f30cd4a22405d80560b840b1811705ca1ad435786a100ba2f943478179043e3b6c5c3421f80560b8408b81630d421abc35a82e500ba2f9434781791f9e23bc475821f17d6198c9dd8b3b066604840948e8f17d2179c5f6421f8d421abc35a82e505c2017447788eb08de) (ReplayFast.packedGroup 6 0xeb43868ecb040d04b614d83a1071606ec0268067045a081ca25942b019603640f3834906a621241f280fb025a47548c191b5083603c49c0412d825a105c03087171cc61e5c9b79185236e09160789512845b0e2c2c98245045a094638b87971bcd08b629e85ad0536027c02694d30376019c56781e70ef23694116900c848b02ec1d090fa845b0d240458849021650f205dc38b24fa0e841db822d055e0914990853d0b260a6c077809f009a019c29f834906a60504946857f01fa1de438b879704a202ec21a869307c509466f39183236a471c20a9380848b0e2c93e83a1076e08b4157829b01de027c026806701b2091412e825b10fa15fc05d825101fa47648e99189237e10749c042af81de01840dd8205100a3514122825d0b2609448e99189237e479c20b808529da347a128c0ef00c214e41069183236a4754042831908364a8a116c09f074249f40dd9045239e03f41168205230e091412e808501da4acc21291e2845b49f41c583a1239e0edc04f90451a921c5c3cb936f23ae3aa40268067017706ec5fa828929a6079c0a0858906a60abc327847f27ad027e93e809f026a469a04fc09f020603ec2eb86130bba0a6c1db83a1071606ec026812d1cc61cbc05d91d3218614e46ca8f8b02da3f94079872106a6079a05dc0fb053604b438b879701de040c0dd8417045a201c7c3409f80ce06ec53c86130bba0a6c1d0927d071601342db80cb2642164c04f91cf23ae1074128409f813e01fc04581350c26177414d85d7076e0e8407786172335027e06593210b260324044808b0c26177414d85d7074249f41c580bb04a2473c04f8225172109461bd8793247e04c204fc0b723063f948e390c304a20fbc0b891b51a3a027a30bc417041a4b2c08090c88c2704d483e45dd874206ec0338d4523e21bea2ebc13521dd16de42481e68a7b14f429f457fa0664124822903d0aa7092c106453f809a1b1229ec3a10e19146688390fb0b2a436a052c0a5017913a62b3860309d113d63479036881b103472244ef80a6079a1fec691184d0fc632c811910890eb621a942b07ce11fc771421d875a54642d48037043a031410342d383260b4c9b543d1871e1b02196c0c301ae118218dd11f04523efa188cf250ced0bee32f8dca85e3261c91342cb896e12d457242ab8556440429991e483ef07dc03e4235954208d467a42ab8a6a4792152c66b0b9509fe8438a37046b073c70e41f588ee12a20d0c3d106190676281852509f901c601f80e700e105ee02d86c482cf021412392dc82c72bd457c4117948a293425a8a40822713d441984f30929024e0e98876805717bc411402981260ba4014802b07fa045a068d205079a20ea04ac3530ba100ae04a80290056024c08b817b02c60b840688c170d6a044c6648167021e06720b3ccdd029609ec34882f102ce2f42089ccdd02960464a4087650e4e0cb2068c0290056024c08b80d104e22a6a068c0d102960682068c17b01a2046408b819f005200ac04982e10d861c9492d87b328ce520460840d181a2044c0d0c2e1012600a461341138d6a058c0498117033e00a4015817b0d2209ec0898ce71536059c5e3866703e20bbc0fa416780ba0ccc1ab810f0afd044e0bd81170296067c01480930cb2058c1888a5517ba01741ab855281a300a466b8093822e05ec0b182e10d5e1a8435484ed01a2059c0498113034230320facd5b0635068635482e505c2058c0bd81170d421abc27680d102ce024c089893f033e052c8e889188227067c41f811908ce4d3c08c88af127e4732049c1670d1e045c17486a90d421abc170816309da05ec49f80930342044c4b289a324920aaa0d0c1a112dd044e13c868f08ce09c44b589772492199c11a897481271aa449f8167022e034417486a10d5e0b840b184ed02f60b2c4b3884712de25dc4b2827b05de12cc13f866701261dac3c187d7291e0a94089831b03ea361428c9372859709c408b427f81a212cc97581668343275c9248d1913d1059e08b802b05d2068406886a90d421abc170816309da045c0158167180a32f4544819f0d5224fc2778bb682cf034408b819f00561aa4170817b127e0fc4a40875f0f060bec18d40d18056025417486a90d421abc170816309da045c0bd80d119b2303c54a89f1197252043ae87690eb224fc5e240d18d521a8435784ed18321a3c35480d113ce27dc2338167127e26ac9a589730eba1da43ac416790be217413d86590236044c49f89ab0cce25cc3ac876b0ebe1dcc40592a123da15ac2b485670d8e1d3495440d18d52052c0688cc5127e2ee44a8877515161db43ac411782f6058c014809500560ba417082e50d5e1a84354811717ce31344e68c5b09da310c068d4810232034208bc11700560b9462a411785ca00a40b3816318ca1a3c0bd8659022e40dc630411785ca00a40b1811702ce3124632868f02f619641ab8c33089209fc9c6860318d109fe2f7835d187d059e0b1811705ca1aa435086af05c213b4625411788ce1a3c04a82e505d205ec0b182e10d52059c259827f0a7e0b2c29e9249022d14fe5f58bdf127e49245c38be904f2199c11a42cb829620fca408535260a1d7213fc02905ca31b20b3c2e505d200ac11282e10052120435a86a902ce24fc38a8bee82cf09fc240816684ff26d413f875527364e620bdc2e502f6)))) (q (q (ReplayFast.packedGroup 6 0x15c4337846f0aca0d3c23e4315862a201a494c5291cf12476263835e859f247416740078232001a48ec62509090b761e682dc8dff1bfc43e4123869e048a48cc26d141d2446348868d15a1242e1748eb48e3b17bc38e48c988f6232243cc34f10f1241e28786bd24b123e62fd88da906337dc8b4883091e717942f88b1491e317942f78cae91cb1a3468648e188e623822acc8f1075e4fbc35886a50aba23942ac48f1a7de1ac4352855d0aae0e6c7bb48ef8b120dea476c6f726f123ae3468aaa91d3510c51048e589363dda18ec31d1ae921e62b8836310f1080e101860e91c31e7444248d589a23c9a182c69118190ac618282b091a332fc25a8aec919319cca3c48c7a4ae08fa45ec6f711bd15ce339846f111d0bc62b982f088831bdc01c837b08f6110408648bba182307a45cc5030d6d22c61738e5e915720e4219877a82b30b9c28481590d9a02c42dd48a38282051402590ce8ef711c4282877a913f01540c8488f8cbe193c34f84949113197c34984710c9d21ee71f803890f3197c239876c86131e546564307860e0c2406d4877805209021afc51106be12541a5879c86bf0d7c23945778af215da430cdad027d15de32485770f3a1252277c23b09de08fa42fc56506d120c6291883090bb0d1c3ce485b85120ada42cc5ef1b3d215e15e8f4290ab08045e0484f8d1a3422424c38313b9211e23c87828c27184c637484386061d72420c511066520fe29181f4907714342ae483385d2205e0558515031920266448b570bda07a453e48078d7a03523fbc7f71925201635e832a8fef07cc6448bab0bda4e8a3efc65521291f5e0628dec8f8b345c2dd47af915e185e087929488730ba430b401b803610e21d6c01b0759091600d824486f7006c1bd42518036094223ec01b08f9066e00d819a80af006c02b479d803639222cbc01b0b2d068600d81a08f23006c404478d80361e723c3c01b10f1041e00d81068edf006c3b7478380364df23c0c01b255d1de600d94628eeb006c858476d803650f23b5c01b1d1d1d9600d94768ebb006ca0b4759803640a23aac01b17511d4600d8fc28e9b006c7ea471580362fd2386c01b27490c0e00d83028247006c09146f780362bf2363c01b2811100600d84008d8b006c74f46c380361e42360c01b109119ee00d8dc081b7006c06d4039803600e2239c01b08e5191e3fb87f08c53530445c45bd83e62242167d2e10c3e4f1a0c3c5bd0c3a187c0c382ce8c2f17f405582408c27111c63b45d7896a22422dbc6631269127657583f716ad07ce3468c9081a717442c840c187de07ca00dc5d71d9e006a035c61b0c4a4d2200dc01b111101a6326911c8037006c86f40678bd2443200dc01b00d5009e1078d328037175c00d82bd0b6d006e309801b109e009c47088e5115618a40e988a2804f175c28782e70d7a034c32e86b70bf609ac447401b8c26019c03488e50bae0b940b686bd01a6009c00d88ab089e18a446a812b0bde197c28581e90d6e17ec47040698c2e16da033c06900ce1274791806900ce030424e801b02da02b4309853107161b3c32385d7062e019c763887b01ce4d740d580051161191e2eb82bd111d18a626e89588c2f0af42eb461389ba2564087895b1f76204c3af88af1191177611391ec8baf244413888888a8b0ba42fd940280d7151403584d126e2376a2dec5f30c5116de26e8067028916be2b08b5a8443179411045ad842a3cea2bfc6630cca29222a0c27d2389055e32586410c8e19342de8157268914fe7cb82950c4e18b4817453d8216062a23fc66d195111f632e86952802406a21cc65f27da123402b44358aea06ec2c843e3809601f20fec1fd02e605c480b41fd800e05bc7da41f7a20a14e48f0400b801602f204fc36b06ce17e49f7406f80ce01340dd94d3013e01f40fb80bf018a031c990867100de16bc19a8afd08720dec454946280df0f8c02681bb013e07dc03e80c5264201bc2d281e1044a07f414d8ed5026a04ec84791031fda38b482443e38376027c026807d018a4c8403785a503ee0f8c877804d03c2089414d8ed520fa38b47ee43e3813e013403e80c5264201bc2d283e3026e40b21f1c04d013e01f4062932100de16948d581fd813e013403e81bb03ee02fca69806709620eb2037c04d013e01f40629321037607dc6c681fc802352cc008806e875b19cc2558f6d0c8a19341bdcb491a710abe11f86a50ab9091623f824484a31bec23c9046848b11f401c422d808605d471c409f8772027a0fec1bb0e1a079a096c417083610548e440bb943e09b4537409fa4fa02ec846804d0376079c0dd822d2856164c096838b0742027c05d9085082e091404580891ff6422483a90591f3e07f40788043045205cc37b878e848b08b412e8e35037602ec02694d300ce2124a1585ad1b8e5072116c04d29a606ec033822d0a7a081ca2580cb01b221f40f38589283d08b60dd8d45074201340f385890c1904b60dd804d1afa08b410280d903ce0cdc096422d866e06ec026853d040e03640f3812d86a60f9205dc09f074249f41c581bb017604b410288051a8a097487d859300c208b420b825106f64b646a49027048a40ca116d04523c635242129520825b027c1d0927d07160134a6981bb00ce0a6c0969045239e3aa43bc81e70e2e0d241a9879726de475c0468bf50a82) (q (ReplayFast.packedGroup 6 0x3445d2426f8d1a043c2f2817d926a121c3318b27165612e442e8b1e82972e6c25c83571729045611285dd24c21a34448867d0bd225bc409881b103a2e5c5d888d711a62c8439187db0f12067c9ed92630a86145c20c8a3f049609bc3768dd7272a1bac0be811507d639440a48839175e052c17e417d8cfa204c391901d089605f248acbad096a2ec2455c19f263521069898bba8fcb177452e47af92d622422eeca2d1706248c3d781cd0cca09e42a385dd0fca25e408c8a8e8fcb28b45c182790cca151c08788c30fc91ebe5168b8304f219943d78547021e17743f2898b023224522eeca2d17061ebc33288410cf2204c408875f0ee61da42ee866504f2151c08793691b32321c9d1484195b6199433c88130ebe21023f2c7e5145a1ebc5c186650cf2204c3af88110ed21dcc2ee8adb10834fd453647e5945a1ebc3f28b830cca19e4409879f0ebe4a84054884110361f6c45582311612262c93c819f15f60d741ab894509722952455ca2d0f5e2e0c332867904f2151c08788130ebe02a49d188ab27ea27fc5298a2d0f5e2e0c332867910261d7c13c8547021e4e8c45593f512f1294e4608a8e93ff1994516867910261d7c5c187af04f2151c08780a9274622ac9fa868f153228b45c182790cca151c08789e291572c244c58ad524f2278c57d484195b631644e89279188e0d7461e9457012e0d5ca208c308fcb19943f2867910261d7c3d78a2d170609e42a3810f108222ac52989ff1182230c6664a5384f219942a3810f0cf2204c3af91fb1316230448ac8c315f522ae48a86650cf2204c3af905f14c9210651687af0fca2e0c48a82790cca151c087867910261d7c45580a914a627fc46088411999294e8fd8b09131649e44208afa922b199433c88130ebe1dcc40887690bb922ae51687af17061f9436588ab01522452455c6cb1246199433c88130ee61d7c455891127451f965168a5318bd075e33c8813102a1f940eb4a53945a1ebc9178ada932f022411f47af932e1ebc5168665170609e4529835d0a8e4d5c5054a53945a2e0c13c87af132e199433c854710261d7c52d8a530232297a529c9ff0cca19e4409875f14a62e0a52dc665170609e42a3810f1081294e52d8978932f28b43d78a530cca19e4409875f1706299c2f786650cf2204c3af899694a7294c01484c70cca19e440985fb145a2e0c49181c70ebe22bc08787af0cea090c41e943094cf27844608c9694a71ebc516897f122b199433c88130ebe2e0c457810f122a265e4cb93a2922b199433c88130fca20544f193a303ae24523d7ca2d0cca19e4409875f14a61ebc5c14a53945a32d42f78a532746366471e945a94a728b41748a530bf62b1c5c14a53945a2b445168ab11946498464b84b50cca19e4409875f14ce294a558ca2d0cca19e440987e5102a2ac467885f303ad2ac65168ab115a32e0c2f182e9158f248c0e3823a956349843328ab1096a2ae674d8934956328b4332867910261d7c5338b830cca2ac2529cb8319464fcc78f869114a64da45ff4ab1a2fa516c9b48d98920b3de448294a7049a4ab2551c08904812a6e1a88df8939f170c4e7400f899a37dc291800f0aa92a5e8b49070951b481c9d14a8b8bca5042544cf491ea6176c79f4a79824e0b849728a790f3929fe1708a788fd71a343f54a7985164934a54874094df11c496d883894cf4eb45c14a5d887e2f5a516c68d0ef717949d145dda542177451693f50ef5177650e85dd14b9299655193f5161d297e6668a8f14b7074c9504a598ca621d62f2887494af194c3684a2da542083c7dc485d8b86217237ec6fd145926f634689bc94271a349d141cf942644f40e78ab094a3025c5284a559612509c57948aba54e22aa529ccdb19c2061c64f4a51888a0fe2526c5eb0bd22b0a178c57105e1292632c90ba830f12d40c34a4385ca4eba10dc4c1043526de06f89b68b43186c2d04787805e1e1a520c38b1e61276e07789da919f039c46746c5869a1b123f9c5c30fe50a0e2e18282945f1af47884a258a52331a50fc69f1f210126350869f0092012c0c849fd8cb24cea4f8c65927cd27ae346937a83af19540eb49e980be4afa3acd47b0eb1279e3358f8093bf17047bd45a18d2e16823c3c0210f0d24be076951488eb11d4497475781d21d5a4edc4171b791d86348876085970b2c5744775a2661dd23aed40d0eb922ae2ee8c1a8ef70bbc56842cb95c60b2c25c8af880d72244035834487cb1dec1f280d7249e22aa246c64f0676123492e49d9870a16fa4ebd45b1121274e2878e13020616ea29ec6b10d3a193c9f6853c82b3030c0ac49cf85062d543f949cd8d4a1aa411d49cb936a19bc1c18f772939271e04783f885f7178c17d897e89bb13744e2c6bd0ab926fe35e844e93772c9c25a8b22936b1fcc141825d25dd26b69ee8cfe934f2f2c5dd8b2924f226b24d0c2f9299121761c193630ae22dac14144d989b2217424a49978d1a256474d8f031182282a0abc63902ad264e348868d14b9261e233939e92ef1a3474d84b519fd25d666984b519f525ce5e684b5177925be4d285e9136125ae5e984b51785256e4ad8ac70bce2b224adc5eb0bea2f52421c2df108525663468bda850719bc14149518a4639e2463c8c7047525263bd9212928b251457085e915cd25162f585f718e124ce2fe82fa925b) (ReplayFast.packedGroup 6 0xa0410f8b2e850325640c48653136226444d28965050226043688935039a4ce2140c0d10cba0b942fd8add1352119c1e687b5050226ba3dac5fb166e268c25b87b5036d206e3ed818903f619d4329881b17722efc5d684470d1a4e344b988910c021fcc5d141898bca062240dc81b0fb620d45938f030bad20d608c9279090e1a345e7481b8fb603444d889a51356179425a84470cfa20d440982e50bf61e7c3be47db83f6194c3328679102a1f6c38e8e9b0da11f6e332867910261d7c4b188c11202258c332867910261d7c46088150ca61f6c9e689788fb7258c332867910261d7c46080d10fb61af440a82790cba194c1fb8a1313160b942fd88b91b3e27ca3edc66503f61f6c38e8ab88fb7199433c88130ebe258c460890112c6199433c88130ebe23044f289630cca19e4409875f118209e4408876927aa206c3ed88190dae205406883170ca64f344fc88651209258e5c185e50cca3c0c49a492d82324d3c4604905896a2412441c4450ef907ee1ab81fa908326f45c14835a40e194c33e88131082220c41a8ac914922b0a441caaf0fd62e0a420ca110fd6292a0fdc1fb0bf616f4068477d938e090a2dec2e5047511d633293b727e907ee3be8475098e481c0fd85bd04d6210425c81f327462b02420cac50cca3b9c9d1810f0d1e484c58045bd88b220d442085bd08923a8c4484841958a2b9457793f3088a3a8a0fdc1fb04d62acc25c8ab6906b073472e41fb8cfa2ad440c879908b216f44488835169e07ec70b483584d62ada3bec4c708ea23a422c877d106a1a3c30d862703e6151c4b7810f1d46484c25c8a94906b22449d18a45097228f23bec8e9146228a4441879f12c5186689582151e9911d61ab80d120a252f4216845d01ea20d423a457f8bf6090a23ac0d1297a4144216845d017e15fc49680d109ae52f4a60850b08ea11544d9457fa40e0344a5e9051085a117406280f70efa230c08780f501ba10f433a85d10416253c420857f0cf2204c40c875f0f3e1b5c4b186191dce0a641268a771a2636da3bec0d1297a4144216845d01ee135c3be80bf118604a4090876b021e03d421e83170cea19f440988190ebe1b5c9038619049a28ac2e88a511d4a225a528c0d1297a03d426b9121157928ae89f8fed1ede08bc3ab49b3a40e36644d98aca92c728ac5078a2914a2258a581d3a317852b2e9d18bb4936736649d18bab088a194c9d187e10f4226cc99e8aca95fb3b5411c4af98d6a090a57ac65311d2367c54e4af3868a12dc0f94aed926e2b2a56ec6bd117128562f28fe28beb17cc2fa8a14950728642fb8a8281772b7405d41c383861dac06582068b3f167c7b6457b805e00c42bd40b381661572401c80309510a7e14f8f5a95d320f409f4add84e22b72573ccab19c60f346834ae3a49a2b1c4014ae1837e37924b9c89112e624d2323c3cd0c8d2b761358adc940317c42f68a188c8f21343238898926f3eec97f8898924b33cc500819f18c102c60c880b1031523f62f28f3491eb255443488fd114a249447a893695b71cec2ae4107820e12a2569d207112125ce331866512e502c602a80b095a319547824ac785aa064c9264ab18762157254bc0d10c164f842a040b1832202c40618d169513036489342ef983231741778bd294df3f9c66a45c99eb646f41c791b48a8317242a044a78a46129a536d3a317ad226e44d93b294cf0dfc2574219914a086447e4945a3d22512532c5ef0bda32aa52fc6b90d0d22e634988b894bb46ec7ac838f2365296e32a8d2c94ab43d430a90f094a7180c68243a98c82193425483a9095d2936a098678867f0cfc2554a3f866a217a455c8ab0c0d27fe1c281568edf19bc3b785be93970cd492149bba2020e3c87d4847a02a211c01c49a7806a0daa4b7c449088a2a024adcf6f22063fb46d990c8928b31cc2238c82922b4f5c05e92bb250a495a14fcefb053e3cf246bc8d71e65243e28588da91af453c1c7915291a74b4419345ad8b5a083c1098f2c8b5b16b488948bd81c24a8a115d10b1f8e08ac8a248ab84262a2212ac24f04ae09548bf425f84be4c8a160d04f00020b02420cf1d00023b4a41fd1e70c2a477a40ecf51234e0e3c8cd47e581b24bd23c4c673099a20fa393c4c910611c8e34985091d69185e3b588bc8bbb09b458b445588e229bc19b84fe85fb198c4ba41898bde2eca0a5c5f1126903462ee8bdb0bba1a342f2814b05ba03443f281890b86272a16ec891178612dc5d5426f8a4637dc23b8a96831317943469413126905f625b926c82971774068868d1186043c2f28487165d045e05684550ab904560c4848681a3045c08a80d10bba19d44de83531745045e08a85dd0d1a19d40a588411376179c69b81168297045406885dd0d1a194c33e88130fba179c4ad8b29134e2eec30b88cc822b03441ae87e481a31f9434685dd01a226f448a85e90bba194c3f086d70cea2e8c49a866312e61fcc08b86011ef209c45cd40d18bba1f94930868d022a293449a88910c3e12c40a5817d021e484c1ab80d1174212e45d840d18d1a194c06889ab158a0b745e2417d8ca620943938487164e2c844c888ab155d04562ee87e524c20454137817d176212e41ab8ba082fb12c4909868d0ca617a4412893502fa1e8c30f835701a226ac5e283cd265a243a068c68d0ca617a441287a30972))) (q (ReplayFast.packedGroup 6 0x3b1447d828080d719f440987b100d60b3c44888dd050a0c12069c2fd09920b2c1ab80d305fa02a42de875085970bf4930867501a6049c17e86bf05960ba439190dd0cfa204c3d88d99112223c4331871d105e42ac2f78c9e8597481c054945b112219d4165826d1855034e17e926105fa13241e4945b240e0f9425880d3001e1c9c29e85170aaa0e6c756453d8ca624d430f86632716513c80143c981a6049c17e920707ca12c40078dcd05c6143c32987271b32072c94b8307280e043c1e443e585fa0f94264c2e909910f961f28750899317ec11d43e5824e0bf46e6800f01a61c9c1f285fb09920b8c0e5929728fe0c1a092c125113d034e09386750bba034ca2d92070a7a24d2364c4cd106119de6cc88908bbb0bf4171800f050a1a54339850f0cba0cee19d8de324ba227a1e4c4870fba204c78b42fd85fa0d5c17e805d001d0bf61e485dd12ee0bf445c89348bbb003c1e484b1106222e42ee40d38bf61b2406943c987921c748f988f124da198c2f790ab13c10d167368b4c80d701ac448868f0d1a2db480883448bbb366449a8663140e2dfc10f8cd28b7b0bf44688977126914f633184758bba319a1e4c3c9278e1a347818e9b24da282a093c00f024e11d417385bd0ae20d6c59b86710d621d649c983490cba1bdc29e86c08b7b003c23a8127057a0b9c32e84d10ce60ce41ee88930a75094e1298aaa87bb192432183dc8a770ee42c84475824e0d5c00782c9024d0f966cc8ad285930af429d415986c60d3c30b41439292484c19b83e4824f050c16481590b7a12c400782bd024e1f144c781468593003c2de84b102863fcc164895f13ba0fd48b4894885930af43be41438b7a003c16485fb05ca090c0a19061014e01f423a4143859216f400785fb05ca090c41e8142859319d400785bd12be194c33b8c7916a20b2c5f982bd04f60b24176816a8cef003c2de84b10d7a0af433b86b5114615723e2c51311611ed69f694c48f5f0d8c1a786710ae21bdc44493d720761d6443c47758152275a2dec5bd0ee91df626b88a329791dd6007895f0ea11d661438f74895f211c01c864d070a12ba1fac46f098e19cc1fa4751a40e275a3a7d3d7017916f62fd85bc8e27143c4e987c48d9313341784677857a20122acc28515c6193a23ac4b10671050e258882b057a050a19cc2bd02890b7619c8d5c83f7507436041b9876a2ac20acc5fb05ce08ea007c1fb24c2003c0c4815912b21eba0acc1fb01a2197428786bd02b20b742fd88db20c239f49eb8643017a365c176825f184237ec488871b0ee21c64389882d010e10840dc86c885bb481c007895905ba24d43309413062b170c2ac415983f6034417386bd0e46056432e8add106a178c349800f12b2162c18a8e1300b224d433094132816156404f424586b60d243a8400f848a003c33286530cf2204c54287dd0d1e1a3454c44558bca2192007c47503f60344007845528b609143328a85126911562fd850920c20ba40af87750d9a11541b383390eb111d60fd800f015209143329207132624d2007c1fb0cba143c23a84b1001e17ec06888db20c2401c5178643085a36a46cb412386c6048a2afc55f0cf1003e00782450cca19e440a8af488eb07ec28786650cba19dc408876908ea17ec3a780d127ae236c83088210c8602f46cb82ed04be308440d8dfb12223ee438d87710e321c4c4168087084206e62c981b88e9f1d3c23ad2070cca19dc40a865308ea184e6cc86d08abf366440a8a5688eb199433b881503f603443ed883528b6481c52b4315a66a031418a42458f6a0914332877d0c2609140fd80d108ea17ec32e896327ae4184332867910221da448289070cea157c59b941a8abf07ec06884750bf619744b1824527ae4184332867910221da448289070c2612d499f88130f6212c413c86531106119c40584890abe043c6cb8dfb027d244628786bd120e401c51794b1085a11741d887529107336c49b8cd88efb1c741a289348c2709140fd80d108ea17ec32e896327ae4184332867710221da448289071b32184c9f793630c1608243be8a6f2286083c8bb477d8cca19dc40c87ef10261ec4417877d193a226464f477d8cca4cba309c67710261e7c2fd81fb01a241841748dfb12221c744b78b3719361df4441861292df19d42e8860b14de0ed47b882152281244633b88130f6220bc6508d99265d241632180bd1b2e0bb46fd930d1f71091623a81fb0cca194c33c88150e9e0344122945b0da222e62f285ef196921962f78bfe848b14242fd906105d21c8ca0c815f0eea505436682450eb11d3e0fd85090d2617ec32e88db01a111d63a7847528b22a323a7c9630cca3e4c007867512c611d457f920712224fca007c1fb12c6199433c88130ebe0344457810f001e384a23ac9630cca3e4c0fd80a901a211d42588a2f0d2a19744838835200e0a5c80089630cca19e44088769160e201c17683011f721d3c7618af7079a2c6a23ac65d03f603440548695120e20d4903896308ea2b549f948358152143c173815f14121b349158f431bea28ba3bac5091c8e057c1ad8349101a1dd4363819706021cda40dc5fb20c22e0c173865d120e2b7432193d716e2365c6fd8771079a2d7a3edc2e70cba241c56e93d7017a287c94293348f6b49840fd4281896e2d5a0fdc1fb0fb6206c5e189590312) (q (ReplayFast.packedGroup 6 0xda470783ed0a3e407a210c24d01ee3ccc07a8fc7007a020486980dd018e02fc7148e2b07360cd49218421093612648ab9067084e27a46c28f2301f606fc39144218736031c19a9243049a03dc79980f51f8e00f404090d31c5238ac3a19067100610848a883fb2416148c22c4803866a037405f89e91b0a3c8c07d82370e451d0e07b8f3321a64554126805f01ea3f1c04080dd0186455c29a84271ac61d0c0b6817109c6200c85248ff8e5603a429c8271035523ee6d28da30d6d238633486828d4317ec47083530d423b543a946a18d4208fa470c6a10b1a1b8a40bd29505d2205c081808b08720d3445947298e52467c81c453f8cae14fa42dc3fb24160ddc22c8d6d06ca52d4701923a835b039c0d6479b8b1a0d922edca5d0bb6216a25fc7bf097d1dc627b94a48b5f198c2d792d28e971d2c3b88f19071a3c6a3b8c38f072243fa3a5d0f71e2a0e4c87c45db87260e448d8446d82e23f721d2d1a71fba0e9489643cb8cf2205432989351d7e0a021d2c22f074906d623681b507964f4455d41b5954a0f2c588402380461a5401a8037036a097c47041b5804621f447d87490f36095c03188ff0ee210843a58d2525e606d42ed927f044a393247fc023006a00dc38a48fb804600d401b92d111c31c5405e487d8d2a01f4063928310f9211e01889ff108d232632988c889bf1ae426f48d18cd24f8a464c699266624d245cc4d3028122d63d8875f1e6d22ce0ef81dd0071083e4dd8f1c8363039c03b40178362005c1078f28839f073c89e8b45039a2b62458c4ab095a11dc92548af8b82365a035c05b00d5228e044808d08211f1e25088288ac7158c8fa87c70fce34aa44fc30d0179213635e865d1099211632c88449127226476488ae8b3715842cd4237894612840df405380a63a144c28237242d220e6b692b090f3038c0b3486f89a6203a432d26127e2391242dcf55071a3d5a429c01f134d21362fc91f6906b25e44b3897112c225b48398964906319b452f4423a29e108c8ab45598caa156210cc21912a920b631486d08a87067c2a144e999f233745a984e919f9165e1ad83490b2e1b020fec1fd213207f47d590089057512c16a4585869e1e72220c65d069a0d842c284408d8b4d8c01c81df0d890ad633986f70569165e3ca8597040d206e0ee83d090170d8c23947db837e08ea3d7c9dd06fe1e723cac67310b51e366838ae710991df61a788e088a3114406d42c99e860b223bac50b03351dce68894331a1e159c4f5475986ba003a3a8c5d700b91c8e02d80388d93171c47146778cb228ca129c7d504a510be501842f16f9094e1298a208beb195c2fa46298be2179450e45f58cb22d922eec34d06c21bda217c119199d0b26164842f297906cea4580cd01960324046808b09a624fc34d86a70d52088c98481b28baf11bc7c7819a86571a94359832a8a4b36841b4419d8a06149479c819c8b7b158452d4559887e48d47828b8303aa2c520e7c57d039d14f600e803106d5136623984d8893b1d7c3b9849c84a72aa41298a6082b7056c27ac11f031513b62038409143e241a264c0371fed12769a58f0f1165115e0ca86288793078c02342f7a36a16548af417785ee05da0ebc5ed03ad0cee4c5926d15f50c16182800f079232b2182c3c9001e115c182849d0676230c0878404893b003c4bf44578bde003c1e48a03199e115c5be448780520baa1e4c4870bda0f245af44878be6075e32981d70c3a186c84a442f89ae10ba164c4cd0592228c4e286b51009115e08c8405890e186c313854687cb00d446441878426061a1e8c5790eb10c8632d84ec859f17bc47f42ab8caa13d213dc78d13b9087e2e189b4830f105c1e841158a2e0aaa049c27904f628e2023c04724c20454182800f043e024c16781d3030e329c64d8cb5096a158c2f38320830f074c3ca81870ac60c848fe866512be25aa0c3ccff030e335210fc115001e32b44278cf5199e1e542eb4047822a0c140078047080a2a9a023c00f043e0cec0f48795008d0cee656884f19ea1e5444893a3126a12e45eb86630676322210fc8b50f2a07a4427821f1405045608a83e5080b10fc55543e5860a101408ac305001e04546568795109e4e8c42b8bd6822b003c6568795109e280c08a884f043f087c667409388ae0f94543809318050f961f28a93030e2a8222bc5f3150e329c6018c9b03a64f621f2c5f303d10f260f48a8686772124682431592fe24d2182cb83001e10fc5be42fd8b42194c91985a10b02187449a42cf95262a840c38a8681f3115c03d80f8859717d454141278d7a39ba007c00f0bf600a411d40d385d21c8a035c0550481003e0358357024e12c4069806b0ae2003c93089dd10da4f140a183870a2e0b2c297924b019236b43d742cba8b6481c49a861f0ca6230c801810f090e2e0c9028b5e824f034c903806b0ae2003c9e289d680d7034c03582cb001e049c33883150cea538c1368afe80d70b2c0699207001e049c03582cf28b6194c368893524b6188476284b7093a29f2167c6710cba1a5414282e30152143c19d42cb801e01ac9038775240e1b2433b42818bde2bda035c83701a6049c00786710ae21974035835b0b862cdc14186fb0d3a1acc10084770ab2094405c885304e2525a035d2070ae2197403584b1050220c486e4281a40e2bcc49a862110de) (ReplayFast.packedGroup 6 0x45641cf914f06a20e2c8aa91530902000c3908fc7068e0ee47998331001a48fc3df9151097614cc8ab877101e7429404ec23d20cd01160228003013a10a422f409d813a0e2c02280031b0e453c2489155090245440799157085a117a079c32f0ffe434a04ec459008b000c022914f08563ff202fc22f10fd01161fd9151083a10247e38065098e0fb48ac90d301c2000c0a288f722160114117887907d5004e11e90a4801b0e44197841d279e3fd2001c00d1f8e03cc799800322ae434c009915301ea03748a2805f0a6e106451a81670e624c1c07c400d8006455c869801322a614dc20c80f501ba027422687ab0e6206940a8901f21a60034061816d02e2153a0a8c01322a6000c8ab90d30a6e106407a80dd008605d404e86f501350276006801322a6031c1f683ef07ce4542006c4e3013a0544852816b1f8e05cc80f8059001a138c04e8151214a05ac7e38173203e041400188391aa505ae001800d09c6054441c90a5013a05b4869816f203e0414a654151801a02740b682d3229a000c8ab801322a6037486985372406000c8ab801322a614dc20c872b0f9a147204ec01322a6000c8ab841901ba434c29b851b0efe1ccc0d240038026454c001841b082e08a48ad40038006455424d9067229e03d406e80c7018a0044126860f22b5000e001809d09620034320864d017e013c25583350d8e1bdc941409d80063ccc833801322a6434c29c80f501ba0274731923f0e5e1b9407cc1ab04e206c204ed0d3001a03d4009915301ba4e5c734823d0536001485292cd062e0272001d0d3229a03d406e816b0496000c8aa849b229e004483340038632092c0018fc701ea004c8a98539010222f448480f91205000e07a801322a603740798f3321a60c640a891550d16027400183ba82a3126c2d5409d8a72530a006c0f50026454c06e800d013a45540a88f3303523f1c86985390b3a0e8c20586d5229a1b9418c94cc8b3b38a4715841b082e10548ad914f22a2128425184031ae5102e0d48fc700aa02748aa81511e66434c00991530a72003407a80dd1c5238ac1d186d50dd218543d6915b22b211346d883ed262e16721d1d0d302a23ccc0099153000a0e8c8ad840b0b5716ac8a7440b82a23ccc07a80dd029e419ca118d408777017c49788fe83b310548a841a9a1a60544799803d013a455400680f50026454c29c86d50dc21b9437492e90e621eb47c590a503520fb41f7840a835303d4009915301ba030c28f809b089a407c20a81d882a305448a7800d018e38a4715833507421f1c8ac415181e63f1c04090d3013a4554006801322a603741dd83ed07de454419b82970ee2138c85281710352054408090668353105c03285390e3e0534376872b04ce06a21ddc01322a6105c869809d22aa003407a89db0f521e9c96c898325d235a40798fc721a6147c80f80dd0186026c1dd816d02e2138c2a7c7412149027637983b70a9e0272379c54f229e434c79980130b56454a205c40b22a10eee06e80c30a3e026c82a83ba8b63434c2d5c8cf20cd153e24d800d801a455c0099153084b14dc869400da2ae10948a7854f1f8e434c04080650026454c20c80f501ba031c43c800d0f4a11341f683ef1d9a45422a7c425229e455c032801322a6106406e854f260e059c8a2454f80ca004c8a9841901ba45140b385ab25b2153a2d5d0d301e63ccc07a855180121b522a7c0f50026454c20c8374884b004c8a9861522b645642d1901281eb004c8a980f522aa0e348a79159029e18548ad43bba03e07660ec915081eb456407a814f077510860ba8dcf1a910eee8ad83a38026054e30a915281eb0e2c00988d7013b453c8ac80650026454c20b90d301e63f1c04e92e901e63f1c04080dd228a091c9c3409d809e03d41f683ef22a20cdc04e83670922407a07ac51f026e407a04ec7230aa21634885401381ba03d407b8fc721a63ccc040803d00be10848ad8013053a01cc1ec910b07160e8ca109451013a453c3b7858d25d2174c8a2885b048e454420e9386813b10848ad80f71e6603d47e3801307b2508401e80dd00e60e8ca28838b0b46134c2e840138842456c07b8f3321a603d47e380dd017e38a471586e1260e4ba4009838b07464554401901f013a054c248920f066a053c02c85b10b56027c24c842482a73ccc02f84230f35027679983a322aa00f42a4915907760fb40a9809c87470e44114d159029e453a0ecc16d02e24294081854e82a708a48a24013802603dc0a240138de6004c8a889050e85004e07a8fc721a603dc799842122b6200c80f86f30746419c370873525d21b7c44e803d018e02fc7148e2b067a48b43849243093237a4a119303020a004c02b84c7099a21bc8858a7314ea29ec0a9822f24f20762482c0dd01ee3ccc36f805f260221e6123914490071b849748175136e4512379d14f0dbe227407b8f3300be03d47e38803083a108c8a8854920ce08f437990a490074c1c3cdc87922891d0e24d9156884b4fb402b4421849a03dc799805f01ea3f1c01e808121a60374210914f084a1d0c8aa839125221b523b7c05b007a50842c687231f4a089404e8e2507da407c248879a8e8710848a78425049a180407b8f3300be03d47e3803d010203749c392e913d20ebc07b8f3301ea3f1c86980bf28423c8c2c6805b0e4600d43b785cc8e47))))) (q (q (q (ReplayFast.packedGroup 6 0x10c001915107de03cc79980f5071636b207ac013203e010c8a9915522a20fbc0798f33000638e4a7e914e81e70e4c0f540eba2a6004c80f906701d6039402183ef1a92389c04d40eb807e4542073c40301ce45a407540e78806000c72280130616000c2018e4501ce14240aa40e78006004c073805508060cdc1b6808d1c8a4cd407980f5243612b207ac5fb00260574459876b0a76051a079c00308064cd419b8e4500261dc41f040eb81d6131c912403f807e0e74075c3b7075e453c79985b122a500fe19b8013203e00fc02290671a921c3c91f92e90dca3fd4799804f21a6131c39c851e807f03ac8a983fb007e434a075c1531e66131c03940e788063914185922480e748947e38073066e453c20b804f06ce0fb4009901f21a6419c28f80150dd501ce19b843d229e004c80f838b071a235c8aa804f1f12131c1b38fc721a60fb428f94d720cd01161c5800300e601140b74073a2ae0e2c00180732436138c073837722a5039e009901f0832419c21281ee80e70fb42018fc720ce004c80f8d490e1e4ba428f90d2808b0e2c001849b22aa0e4c8a9920b07f613dca30845a807f10a4001803f1e660ef422e403f8026407c073803f0dca1cc4022805382da05d47858fc6808b10a4001845f0a62069201fc0e70026407c01f8429000601cc1c5845c807b455417a801380a601140098503007a453c07980eb22a2482c1ff855481e700f48a7805322aa0e341c8812f22a500f60098493007a059ca6240eb807a000c009840d1f8e01142818531083a0cbc83390d306ea038414e879327fe05c491f8731214a04c40d5874105e6064c8a6401381d6454c009914f00a6455493e8f33072203ac8a9927d1e6600f47858fc700b23fd436f86e5113a1efc07a84810256040c07940f580a64554967804481d7004c8a7805322aa0e3420b80450a62419c869820d01de0054395809d84ce06aa009c05322aa00f4022853102ce027479983a1298a120483380eb22a6155407a84bb0f762894291889d0e82004a075d06702ce00f4a62804501d63f1c86980011c5238ac0a8821b080e2a6c90b8529090e1d0416290a502e22e2a04ec167007a011404e915307360244a62815106ba03e20a8c39b0856000c22e409d81d63f1c0b3833500a6011404e83ed07de454490d9159073e129a04ec05322aa0e4c7fa86e90f5a1b9439880df007a0114298844d083210548ab91511dbe027485240eb80a6455401e80030e423c2c20183ed22a6454420a816b1e6603ac1c981510f521e9c983898300e601dc00483d52846053c455416b80b2000ca844167800603ec833816b1f8e059c98187170f5a05440b7cdad1e65054601e8f0b22a6000c390805322aa011429880eb072605420b5d0670206429407d80450a624c0c731872f013b3e2c8694053899a011201ec03d1f8e434c0b6804500060274204822900a604be93e8f3280a714c407381a50e5e1cc4983816b081238a47158053228a108c51a409d807a3f1c869817f214a020c0b680450a62454c07781a50e5e4c1c04e914f00ca105c6b1812f1e66235c13281b0825f454c04e914f082e434c022853102da03bc09b9155071a0b4a04ec003013a53f4799409d807a3f1c86980450a6205b48a980ef034a1cbc98381850a1e000c715806d013a06c4097910b081e4204a11839f1ba905461f6840303b2113204ed0d3008a14c40b6915301de0694398839322b2455424882a902dd00f6022816d0a62054479990d3007a454c04e8393099a455204ec0df049500f604e90a50302434c0a88f33008a38a4715803d22aa12441d7854b080e0d942c59158807b037c0b68531000600f4114914f0722092e7fa86e50e620692114c39b25f500f601e80df1c5238ac1f684070136485c37891570e623bba04ed0d3008a14c47c5872f1cc602720a8d0d30496454c0228229000604dc8aa816d0a6205448a7838d082e0b4e833829d834a0054395415187420542125c003026e0ecc0a8422981c2434a0f5cff501be374a082c72b04c606aa022c045020a06a61dc9158802b4ae444e8375002a4c0a082c1050289059e1cf9158820b134402240f98ba64562022c105229e03e409b8f33008a434c83388cf08b2454a022c0f9020a453c0228f3302ce454c26990d308123f1c1fd915122b210741978d811e66037c01e83ed00b21e3c974809b02da05c47a090a482cf04140a9c5b1229d03e6082914f22aa03e4799815307da059c8a990d3082e0e444ed87a925b24c1c2a8837482cf10241fd8fc7001a45420a9c105229e0e44022800324ba0cdc8a8800d26de3f1c3c98e450e62434c0b68eef22ae365422d9152820b01640228e291c56314419a836707da059c8528153298a041483381a90ae240520d4c335245a0e24a228d3d22a2104c8ab823d09ce1c3c4c1860707ad054e0228059066a0d9c62885152652047c022805918a20cd41b38003007201f40d48787029e456c0d7857d22160fb479181eb1f8e10240a941a9855245620b7c6e502d70a748854167808a0164628833506ce17e40018e291c56022c08190d302ce455424d813722ae3ccc095816d0a2a05fc7e39115007a126424f838700ae08ac2308dff0a6e454a0b3c003096205466d68144808b131c0a2804501f3000c1f140f580060e4c1f18f32808b11bc45f8045098e) (q (ReplayFast.packedGroup 6 0x1c40dd89cf007a1c6c0fd409b80e2351499080cb0376165a038c01306a6003c5568071007a087ca42408f8eda403a038c353001e004c13e803d0c1600fe7b98215228500f6009803d06a6003c01f808900c6022405c88a4807f00f41a9800f00260e2c03883b307420d6c1ab8349076e376c7b685911b2e1a9435886b329623f2428b8f6d196619745c0808f04fa32dc01f870d016d023e3378f76807f3f244c781351966182c13e803f1f0a36bc16a877280e300f426885b3002600f41a9800f00e20a0c68780030742182c00c4071807a0d4c2fd807b09a2003c00983a10b0e01c4306808f0cf612b2038c03d07420ecc2fd8353131e1ac4352807b09a2003c00980710382026c75b81ff286e11441d2409b8bf6003c7c2808f864602ea038c5970411018e014857e808b04540fb91e4807b013401e909300524eaa01ec58f0b120d241ab8353007a01bc14180130cba22cc04d838b09a201ec1d983a1018201340318663011e01bc0e3804500e20af4781892312b1023e903808f0e1a157a031c1c711ca018c90c8475120e04ac0a082bd28260f2a060d33504fa01bc01f8135235d00fe5c0827d1a1e3f2401f860525be155468087fb196d02de27480b1888e4e3204dc06f0506182a047c0d1017501c690385b680c7481c6878b7f12ea397201ec65d002601bc141803d00c60edc1d0804d00a6182c161804480c701341d083b700a60344687403d8cba163c1ab835300de0a0c009803c80a700b401983ac807f146403191d5209a08b47f7403d876e0e841d9806f007a04d408f8df10052182c01f80458032000a01fcd0f100a182c4ba883e807b0e841db949f0c8218ec6ed847b28da01ec1d98035005a0134037806d021a0eac7258045007e00f2022ca2f11b6149c42184f2807f00d423d949f0c8204343b8860b0c0a021c0ca86610c7603ec01981c7007e39143aa81830a5e0c74209851900c601148ea91772122479c12a820c808b03bc02982f720de45ac2a99174807f182c30280450cf2146440c8747007e018e8b891e30b2a473a01fc605010e04b4077803f00a63f348ba821707de14e4540405384ae16549599084807f47548bb904d212200fc7f740458c1609f488391d522ee413484891e31fde107401fc32f018100f668788e511e225ca00cd49b235d004e267866b0026527c00986d30d4a19ac2679483003200fc037803c807f52bc2c8835b0385006600994830cd6133c40786d30d521a9435d8283007e04d425684ab00a6193423b83b306a6263c14b8019057e156c305924d061a011441a827113a90116186856f1f5207f45ec82ef0a72146201fc0130cd6133ca41803d895a0d4c1e1842d1162117a009c4cf0cd6004c0fa80130da61aa4352866b06ae1aec267803f007a0bb425494a3244e119423d859100a60d4c1d0835b240e011499382ba808b474432b8d99104a1edc24b8488807f004c36986a90d4a19aca4184cf0952528c23d8053249a02a48b2403d80260e0c36986a5099e00fc01e88e30742489c2c88d45285900fe01f8045038e19ac1ab837d0da6133ca2c86a500261aa435383530952119423d8053016223a408786d124b61ecc14c848916c9014e4cb8790808b004c36986a5099e014a01fc6d30d76133c352838324a2004ca418357008a00f401f81c700a7489c8ff403d8da61aec01e403f8cea238c1be94590c160e2c555803f226247048dc8d45010e107c8b085e500c60df40298b8901da14d412484bf0dd9014e4b48a2707e2298a022c37d28b2182c01e91c3155600fe2f285d915ae4874538403d91c60c32009c37f0702133c369869b0cd6520c32e84a1002600f429780c928de015c2c493ec807b0e8436986a7094251ec32e866b0d36133c00982370b121b049f6813e802712841c18381099e1b4c35486a70d361a941ab9483002647fc1a983a106b6192c01e9483101e19ac32e82bf293200fca558f41027d00fe925852f1b3217d472282d70482253c3148253104500f61bf83810eaa14bc064819509ea00e2009c57523fd000e8698003007a454c077803f22a2107c0438013203e01149aa9066808b419c009901f01fa000c01e91530a6e03bc13388b6807b004c80f803d20ce3524731923f0e5e1b9402280b7034649f4799826300e1011600190670026407c07e803f22a2107c0438d84807b004c029901e800700f48ab849b0136023c001804501ca235a001d1570136000c2168d6081cb3b547e3408f811e455a022c013203e05d4022408f8936453c01f91510026023c80f409b8936453c01f91510026407c1c5808fa6de419c9208d48807f00f4073803f1f8d01ce19e8431248601cc76f81f502c901ce19e84312486042ca7884a8808b004c80f804501fa419a022d1530026407c02180eb22aa03cc19b804500e63ccc0f58ff5103e0fb437082250e0a0474240809b011e016c0cc83670b1a0f0a04dc013203e010c8a980eb22aa03cc02280731e6607ac1f69168811f023c1154073800653f48a980eb22aa03cc0228013203e010c03983ed01360474381870b029a1f0407291570a6612ea072c3370026407c3b88297214a138c07f90d2813703cc19b807307da013c24081a906cd01ce8a980f301ca004c80f804301361bbc383811d090206a40394045871a01148a740f381d645548a98013203e) (ReplayFast.packedGroup 6 0x39144ca4045868e0d5c016865f08de2b843358661251a071c261803f286e0d649308351003e00a4112813507864dfc77684ad085a01c46d881af058608fc18b831f0bc601144a8814308be0b1406e8117025e24d208bc27d1ee645dc8c582130ba901166cc852f058224d4556403f86ae0d642618351003e45a47c1839f074200fc5128197027e3a1c6cc897f008900fe01f83a1073e0d5c1a883591f0645a41a39261005a130c00f80290cbe4dfc0388033037a08dc7c68e87249a06846cc9283297a39144ca897f008a42da085c1d7154d0116087804517a61fd45bb407189861e7409f403fa742007c1a89261070200fc03583831a9e0d64014807109b2041e358823a80e30e0c1a8835900520e7c1a386c724c20c141d09169005a197c019823b05b61a947c68fd129ca09f42ef8aac80d74a0c891403fa4c20d4418283810706353c1d0839f08de065c446866b04fa00fc556402d86a2007c014869d24c2045c11d401f803e030401689dd098e21b421b806b00ba0e14038869b0d26514c4cc92bb10be102441d40718ce611bc32f81bf270636e43c0406b90da277421b84c724c2007c060802d0ce611bc32f83510df60dfc570869b0c861a4c34f9453111e266456d92ba803f01ac9308259060a277419a846f023e1bec5c0801f0cbe19cc01680c1020e1ebc68783a107360e7c532802921da1d4c13d9273057a01c415c86a505da24840858ad1124a2e2208fc25913ba131c0608d6d296a118c19a879d0072013c09f4107811215ec9ba864e803f03040168673005211bc32f90b7068e1ac434f8359003e2a8c3a68070818300b406088df06ae131c17840c1898e1a7c1ab864306c61a84349869b0bf600b4014846f0ae64f5c05e805d013e51b4156838725aa26644cb92bb15b6048c0ee9404813f1c6c454807c80d713146ac802d0ce611bc32f806b127e06cc15f82b70d3649cc0cd407195c208ea035c6a7127d00b61438029005a4eac3ba402d80d60a1c144802d019245241fa406b898e00a471f86b100d500b648f8038803f134400f8673027e0e841db949e803f00d401680330f3a0304038925510a6007c08381350272027a083c47b051200cc706811e803f007c016803303fa1a84725407188f60a2400f802d006619cc44684d111aa527c1cd8071020e0ae46dc8e190b12094c46e92191331041e0168033003e094414481072896250a083c0710ce61344a4f83a1020e19742c4941d045a1c6a083c033003e079c038c67309a2527c1cf88e3005a00cc01a879d020e0af4038873f00e200cc0bc80ba818300cc01680350f3a19cc0e38273026a0af409c949f013e0e7c038873f018205e601485fd09dd027e339949f08f60a2401a801f10a60f9477a809f02f231ea139c1c704e6041a08fc11f2899041e1448795006a007c019802d0f3a19cca4f8107086e5254a268383013d09ce144802d006a11ec00f84d11c1e04dc32e871b023e0ad20fec65d0bba23ba01ec65d0706170c1a9805306920d6c0fe803d24721b0459680bf08bd07de6c88d930d6d05e60fb8d24815f11bc2558179095102b605680af04b300a437140d59f0a0352008c1f104f2199c2b08e070fc61da43e982a3054e16642cd82590c1209cc00840498e92012443e425584aa52d2169c6550ced0b2633d83268047008ca29429da69630620cfc19f14890a5e7748f4a84cf2b3460c42659a3229f2131c97f21da343c68593f70fce367c67742579b3225fc87683051a1e2b4441187d50f190956019802d06be214a129c65d283a19cc16e8038849f19a4342414386a2050a125d25b102a22841494231839a1d82116c693061e5222115c50f121508a60e38758833f28ec0cf8964843f1a941204053803e014a10bc2bf117106ce15f81b282b70b8c0ad41d58c7a07520ffc65f121d07f62bc885483f715c445741f7867a10c49df882683eb19bc25741ef8c1615020f5c5790389045e349891480a3014408b41d988f20cfa0eac63507b9070e1dc8afc836f17bc0db41c18bd20fca0d5c22f04624fa20d4c69300460fa20d1c6a70d361d420ccd1670d4e3f420c9c5ef119106162f488c883070f143fd41818532071c39441758cb23afc0e6902080cf159c0334171869a1b120b7c5ef0809004e2e3801282d7142c4f341678b8223820aec50d1d810076017801d275607820a9c303060e03420a8d0b908da43ba0a6d191231a0e447a241478bee1b42098cfe507223b4a097c5a1109d04b68b5908521f646d47a78f62823f19748a3411d86e6288c50881d5148d045613f8aa718462c4a086c62f046a067c0e7410b98d210fc6304103869621ea080cc6d1a02067c50640198006006468740ff8a56203207dc353001d03e632e88f881eb0b7c18082d881e717e4349865d102e02a44838b7501a103be15e82c881db143484040eb84263d4a073d4931ea503962f681d31a6e189c9e040bb81823af405d80df8bda0bf2060c27f1d7902e6286850f060902de2f285f11611026e77e8213213901fe04d828300e201fc2cb8673037a0ada03fc09b00060a6c01e808b00fe02240468fdd1ea245ec8d090b901be093c05b907d235e04042b640b7819a032c04d82830c21026e038838b0376026c2c98383139e0a6c05b808b011a46848cd90b929921e4c91f8acf20f902de32e809b0ae2))) (q (ReplayFast.packedGroup 6 0x1a4a4f80b9007208040f540b9817204941aa830481bf058405c83830d4a376ca35852703720372029c1c701be014c0a6878518c5014e1c18151005219f4258865d0bf603ec0298349132e22ca0b7cccf152607a45b241618cfa12c433c861b0cea506c01e8161096a333c5498d1916c9058667a8aa11a322dda0a8c105029b0af4077867d096219e433186610cea506c4ba83831f42376ca4f847708f251cc31f8999040248e403c8338828f092c0a3414383ae33d209cc05b0c2d04de0e3812f9192186c31392f0824f19743da4045808a3622091c0451b09047e0228fa2822f170c03f4105a71e34c456f40dd8ce22f0410185b881633f6c10340a38bde1964058409d9a8a08ea039c80b0b0a1252032c5030a46049a00ac6a10e9d0026004801519dd01865b8806519d2018467280e5153901860048cef00c21b2463f406580c231fc0048cef0b8a238a004cb7100c231fc0048ce506a60024672800f038e32846cc818519d9018600a8cef00c2075c6724061802a33bc030867d10261d7c0328073038e4a845b8407380ca2a7400a8cef00c219f4409875f001e2dc49fa809c80cb2f2454e801519de018433e88130ebe028c0398b71001e1d64660926d13ea205c583895f00c9028e62a8271153902763ac8b071982205c93689f480e7071c00a8cef00c219f4409875f16e22b344af8c1280cb50e46094015953a3b3c00a406180c233bc25b84b91982337c4618b71021e075c672835d02de3282030ca9d0962356400ac27118a900265b88a9d1a32188c313854c800b3b546d680c301ba03dc8d3801500ca04dc051804521de41f403091ab0a723f74002816d02a21d0403984e3234210541f780090e5a02749c3400993064ba41e9800910d500166ff81a5000a3592032d0ef1daa3f7481680a31c4a1bbc7318d4920f900568cd8dad01ee469c20b90ef01ba01948d58539071a29f483e820d002a0412032c0451b5a03dc8d3841700ca43bc06e8ed51fba04dc83e902d023e46b405181171c5a389418b831905361bac8c9878b1db209348d7411f8a6e108208bced5026e3f7497b83cf2059041e79e8f630b2a3dca04ac0950b9504064bd826b131902263368160810f143c35e85bb08ae1c4a042c0ab1c25020e5ae899d012e2aea040d38516ad01160448957008a020c0438081010a1fe43fe88150f461f2c33c867d129a187c33184b112a6040449391f512763a4c1378946820301141a9835d123612dc49840858d1a01143298087010a17942f0861d26c102260eb804480e3204c3299340808b0114489827111150116767895c805f0a745bb400d898200342aa821b001b142c0068029003e13041ae80111bf24f5c01f834f0bf61594461926108de197c29492170e8200bca2284a30ae21f6c9f68997007100be0688b81196600a4017810105b24f8464980450fc21e8465b8cef1a2201ae1e681b6808b39d4738838d1cd500be0688089107a068416c93e10bb6324a006c00d153617f42608011005e348c1fd83db24a212b2017c01f002249840068a9b1186011403585290e8213040148565069602240d0911b007e17f428580d127c207bc2bb866f1186197c9f6802e80d70034260834b1536230c008801f08de12a402b94a30cde2a2453c8a96808b007c01f800d0bfa00a4285865f0822485c10d403f8d2a227a006c01f058601149308011003e11bc0068491296a03349e1803f01a201c403587f680e337dc0148070820300a4544921f08ba0aba038c4ad0a52059488e924c80d70c349f0918d029a46441c68071231d00fe930801f01a20402006c045001a00449e1400d807e3ec4022801121ce003487483ef00d60334872838d098e43aa066c33527610036008800d21ca28fc22c400da1ce004422c803f1f62004426090eb00e20034789407181ee072c22e406b9912075c6394045898e4984008846f242601142568057066a0e1c1b4805b04ad015e25689cb0951011690988c30022492c430403f807e007c93084c70e7620f4008846f27620cd473f84ad008a148c0688262808b4984008801f01a2324c080874a807f498441e80890022007c23788c3098e278c43282551ada3c2c02a924b00720cd483887f70b9e0ca2017c01f0052225c14781bd047500b6014893300223ad44f3401180220d1c1ac80290eba130c2378fa124c2050c1a8802f06ae00b4014823b0d4a0c8412b402f80220d1c1ac80290eba00b41ab846f06b2197c6c7866b0cc20d4493084c3028651640e38357005e2994337866b1a1e0d5c2de8d0a805f516418a40198d8e0b6a008d26106a2007c00c806b098600fc00c804524c20d4418283570716007c0148057005e032c06692e500e2183c3258d5925a2221c8368d0f11ce252c00888c480af0484261834706b200b400f879d0d8e1d3402b4071a43e448a02bcf6d1f0a0712022c029020e42da00cc46f0df60d5c9308351008a006446190b713c601c200cc04500320ec4261803f286e0d5c1ac9261003e015c08b87e5061a52f4297411794fe079a02bc12100320d1c1ab802d08de197c8a482a500ad011600c803f06ae41942e5401989860114407803f24c20d4400f80290dba045c41e84ad1b6208fc19580d10031045e2618145008b00fc261846f022e4474022411786ae49841a888c3216e278c6ed8071a496) (q (ReplayFast.packedGroup 6 0x3a40108e371e524b0c36f80770716174c753402181d207b40e686ab0d5e19740f184ef035e008411f84c91b72164c03b86df25863ca409541ed8cba196c1c585d3148105fe35586af0cba061c0f184ef035e08fc32d802701c6164c03a805f1a8e34cc30a8f291aa235543a285d30b461e5c1c58228804f038c2c9807500be1974357865b0d56009c0f1823f03da35442e9838b1aa23c1c1da8f0d1a7e352c6a1832f02fe34820f6c6ab0d5e19740f184ef004208fc2648db90cb603a41098e371c82174c095c38b1c82164c32e865f05523c34a678e2f1c6602ac9d4812b0f2e362c374943a830f196c03a802701c6164c02f865d0d5e1aac0c382271a8e34cc30a8f2f1aa235543a285d303da168c3cb838b048608a669f94c929a9089e071865b00ea009c0c3859300be197435786ab01d2089c71b86151c82390c2e981ed0b460e2c1218e2f1bd61b7c95c93a91e1a38ca113c0e30cb601d401381870082164c32e8f2f0e7a4b0c97486df160a0e2c12985d3296e092a0c3c59300ea017c6978e051c2a061c30a8e111c3e168c7114027804e34bc1098e04804f085401341ed81c6164c32e865b0ba60e2c0f680750b2618541148d2f1c0a388c0c385a31c2107b603a805f1a8e38dc70a80e904260a8479740e380be196c32e85cb1d4e18543058eba80eb017c32e86af0cb61aac0f680e30b963544753822700ea387c11d8215036a286c50c86150b5d089e32e822503c6387c1138e5281c7017c118825104a608ac02f80e284a7017c32e865b0716174c7cd40e38cba078c2c980e30b4a3a9c7448e1f042a50fa071c65b0cba02ec18b81e30b26038c30a8e23042a01047188e8c81c73aac7418e15049a085402082530dbe1b9c95c875b2992038c7488f0d1af1094602f85a90b6a08de75386151d7508ae02f822b046335442d28d550c2a351a115c05f04563a0c74485a50c2a3a32115c59300be1abc35582310b4a3a9c7cd80750486387c786804104a608ac74c42318b26017c32e86350c62196c2dc85d307161abc355807504863c341188e151d2201044d08252846318547118e9d0082094c115c2f9275108a632e811480eb016ca69405f80be0ebc02f8231046e017c114822b04a20ec403a4253842a39ca03ac38b1c3e3a2410a80e9008201d436f92b9299252fc74c42518736017a115c05f073608aa125ce1f0cba1abc32d86ab0486360c05d81b507920fb4225422b846e017c1c582290d5a1abc35186ab0496387c744821501d201041d382c711f63a6402c822a8497164c4cd42378cb619746a885cb1de2017e114865d0cb608dc2e98e1f042a197432f836508120fb402f8d82846f197432d85d31aa108c61d88eb0845b0e9c47d41798d5e18e497293a10d5a18dca3d865d0cb6197c355817926a60c1447a417f8cba36e40f186af0cbe1aac1d383791a361e4c4c4923f047e08f40bf8d268457197432f833707f60db2114c05b0cba1abc32f86ab03c613241b68409047d086e32e865b04070f042e941f3840607ca106c1d717ae0454103c92316f9080e31b86fa83e7197432d85cb03e6196c305827d1d7507f63018d0883eb294c68141f38c163aec0f98d0d0cba075c52941f38c0619740eb8d088113136c04441cd839a3b3c61a827114f907be0af800883d71fa41b741e9969e2dda0e6cc93039a32420f3c2291245073632981f30bca21d449a88130cca014c5d540158d7a034c00a822a8397057c28480f514861d92071c0e3045e09d20e2c9f911822f3a0dfc4b524f221020dbc6530fba1a5c0d2c68d025e2e0a034c4b700d1066e0e387dd030b47cc566845482f3143429e84531145010e02183ce812b19d400780951b2d02de05b84b5128105be8f985e5039a0cea0b0d3eb105e25020a8c005103905368f9915d1429051e0298a4c8287099c5bb40df903615c414292990d2a197406f837a80e301c402940dd8be208c205cd2310c5a35aa00dc34f0f3a15d400d85908103143435080f880c3014c40986530fba1a3c030405380a60204461810f003e19e4310861d017203745898d2b0fda1d9c00f82951579037605c80530102230c08786790c42186c30e80dd16fa17c43ef40dd8be248c205cc053003e0d741ab8759038e037457580b916ad0376029801f01ba2af4140812e81bb014c33c861b0ca602e45af9261088a219c4cf40b98cf2186c329824b1d7d0206029801f0102050c58687590be2071c0978b7681030204029867d097202e4424880881730204029801f0cfa12c433c861b0ca60d743ac803d18ea071c575814716ad0206029867d0cf2198c67d81d7097234141ab8c8c80d312e466540538cf2198c30d861d0cfa014c6698f17096e323404080691a0902062f687de80d303ec33c86630c36071c46485e51a19014e0a88029029a19f425886790cc2058402984e501720e1c04085fb132e01a432e857101be1db423e94530d4250d422e921880d318dc322864908f6128406f806903e9020633e8053010219e430d80dd09d605ba06ec4b702f102e633c86610cfa12c402984e502c2054433a949f1d5a51b4a3585270172037c2e980dc82f3099464440df83be0d8400740b98c6e00a406e85d30bf6265c1d6806991660f42029c67d09620e0c029847928d9014e0b0815100a6037c0148aa3070619f425886790cc2) (ReplayFast.packedGroup 6 0xdb426490d121c6091c3ab41ab835627c49f441ab846640e4392925b03560a620f9c5e50d1a29b20f5c5fb05c2077411d402783d6009c68541eb8d1a335c32b8817141a17945c286990ece257c4608bdc804f2e142f3868d03d6483401341118bfa143408841ed92fa24b423383df001107a60e78a3b14d2289c4008a6a83b31ac457c41a3959a071c21c40778d1a01da00bc0170345023e00b808e8393005c42341bd802e1f1a0d7c0170bad067600b8268832b005c0ec4191802e169a0c3c017120d05fe00b8f7e82f3005c7604177802e20820b2c017114d058600b920882bb005ca4c4151802e507209dc0171bc504c600b93ec825b005c200411f802e39f208ec0170d85044600b88da81ef005c93940f1802e403a071c0170681021600b882880e7005c35b4057802e193a026c8450fea0472013d3fd1a2100966438060800b4da40044001804e00940058001009a0074068807303c201f417293ab018e492c23980050276015a002c58d000901ce013801d0a0a45242638072804f002c000806f009a49840e3801d0cea073401980370aea06f40ee887d00fa031406180c701ee009c23885051112490c263815d1d7204d40a840279b3205941ae8737240e04bc7908934804b002c000804d003a19d403e80f7297a16340714001803a0d74930800b003a0734088858f0b1a000422c80d1004a009c25884b9065245a4042812d07263d9c00b84151e7a1d4c078824902620c7414f811f1df504c6249813e825b16343a98f6b23ae45c42c6858f025a1414004821315020f3454f412d802e0c748de908d1e9e4402013c017004a498400e800b0b1a0004068875308b2163c08881cd0cfa20643cc8027072a477c1b8848f063a083c84685c9010a3dac7a79170810b10d410281e1018a0b9446340278016071c0f4867d10261d7c8ae808512b2062449a4025803a002c2c6800108b207347a891a70726131c8d5400181a2005c26b850b003a002c2c6834f0b12163c0889261039a0c5c01386bd20a252f441088c3256e07e4089802508ba1df494181bd037606a424682c12486256c09681310722000478e415d802e4e440f085d1037a1e0a088c3630039002e00e8759003a003c0888817039a002c054806928b6321c448415592821f72052c7b10ca605843ee400b802e0344173800f0a2a17e4410890715ba18ec3218009143e13b40a98155291a28bc05e80a50936097c537800b0b7d054e25b86d91e01048e0e684b712822c0a088c01d001e0d7400e81cd0222048c34684b7025719f4278881282472f0c0e6801d145a04465c18cd5215a19e4408876910321e6440987b10ebe034400784b724da26c44bc93f504f20cec04089f9090a122c224892308d611a408d83990392084402240fd977e2a3c6688a6f0f9103a62838008810b18843328293165d007600e80d080eb27f460f401d803a0832035cbd7022a248a00ec01d03ae07340358075010a0c140e380e90972248c5e540e9860a071c0eb915d17ad021603a81d700d60074042851102ee2f5a042c1d7219901d6035801d03ae07345eb8cf5097247bc409875f00ea02ac3e28ccf252a20cc975810f00124d2c0af8c1e80eb073467a91ef10261ec43af84b90cca011c0e383112106307c087926126d2333c780800880b3005c35e82e50bfa021490480ab106601649558fb280d7008435e801d03ae07345eb86650cf2204c3af806b195a01d445d808480d7075c5eb86650cf2204c3cf8d090a1e400435e82e5100e0bb424e8c1f00d600240af8a43033a054a010c6bd05ca00740eb8bd704f219944918547038e043c21780210609038e161800481b70d3c1b186f681730b8c83b407b888a073203bc5e5017101d600b815c80bf24043ee404f86ba0c12025c0110399009e0ef81dd0bf607fc74a877c804347e4442401d83ae2df200bc1f31ace38040108135002e1ab435786a30d5608b200bc01d1d62359c00b801d1d66008401383bf0c2a3a82013ceb1003b00740108027009e03dc2a48dde804f086c010401d804e005c010813b003a3acc6df8eaf1bfa03f412684270245009e7328021004e03dc1df87d100421ab432e86af0d563b5403e8243009601d409d801d1c3635fc02f8dfc80eb1aac35782430d5a19743518e0b03ee35bc6f7805f832227ea013c0210cba196c0138203009f005c11b401d804204ec0744017809e10ec3578017003a05e402f4017809e01dc087801701c601d415e802100f604ec21d865f0c6218e433d82bb04ba036c0ca8863068a0e9c73b83191bf9038e010807b00ea04ec35786a30cb624e485082c8802f01dc1d380750042197432d86510276345475885cf1daa427c2c985a51afe386c00b8e3a80ef01d401086ad0cba1abc351865b0d5601dc09a85d311f501de03b807501c6008435686310d5e1a8c35586371f3223ea03bc07700e903a609a8d9c809f013c31886371119038e09a8020809f197c03a80210cba18c431b8077009e314425240778276008203ac0751cca0ee4010407580ea008403b80210d5a197432f86ab009e0d941b583371daa104203bc0f7022101d6700807500421ab43518e650782157203ac0211c020efc732405f8d5a18cc045808d0192088a013c6310c6e12a2010c65b004e038c2c9807500be197435786ab030e078c27781af02fe)))) (q (q (ReplayFast.packedGroup 6 0x51c409945b0ca61d7c0304045805e504c00e8053008a205c00781c7008e062449191f2808b00840a388130ebe0114017865310ea2e0c9ee81c480a700bc0108007028e204c054865300a61f7405b816f0299014e3af8058809709ac5764047834a24d2022c653028e204c0228e9b02a90116010814710321b5c3f78ccb005e00740038a6f178600f440b8f79192a1b6c64b403d805e2f0c0a388190fde20443b488130ebe00bca09800714b203f45c189ed19a218ac2b4856b2542074485381f1008900be017895f008d00be035802100a6204c3af801d0096019402f84b100d212d40e68143183200bc01e82912902120c4fb906b13f1019600e804700a6204c035804b28b61d7c32981550fba17ec38e8875181224ac566934b038e043c15e80650ce24fbc2ee844104020ada032c04700ea007202fc007003a011c029881300d6012c936945b0ebe194c02f85f9119a1f744e08acd2872071c03282e506c22a8c0388075812a0af40ea40718d42014c40987b10ae219c40a885dd03ca047202fc65300bd01ae02382bd0042014c409801d00d612c40348977039a045c03880750a12391c23b807f102e003c459837f28d901fe32980b70fb901d600e802100d601a40e68117010e25dc02988130ebe194c03a8361001e071c0ef807e80eb0074010806b12ee01a40e68117010e02041a48074810301a40e6805310261d7c32980fb038e077403fc143096a055203ac06b003a008403481cd022e01c403f8047016248e4158852f0ce60ea415b40718066034a035c0531026007432980711b32020404380751b3201aa043c04705ce008400e80a9050a07ac41582b28103008400e81170102037c0544081839a002402988130f621d7c04081c71e02396a040cd9900a6204c00e800f102e0292038c047003a2a44a2d80531026194c0388075990e1f72038ca9128b601ae02988130ebe194c40b80618336003a025d1f31391011e33a802101a2007435f804b0bf601ac02380531026194c03087dd0a0e047ca2d406b8096008400e91f300e203442f2806b13a2316493c80c1189501c6138800680d717bc2f288171969019632988750675012e068805310261d7c0038653190e0192023c05300d6204a010c04b003a0d7400e8021190e012c0038653008e204c3af80658fba0166313868d16360fdc781404780a619e433e83530c36048a010c04b003a020406880d50096007404080d100a6204c01088170ca648848f9804710ea3352025c01d001e071c025806500a6204c3af807100b2037c137945b030a1c0202cc01d0096140c349807101f2019402988190dae003c0e3800700b21c9c0e68271088a31ac1108c6680e3481c032805310260074035c00f038e06da032c04b00ca0342025c01d001e071c6cc804b00d617bc0c993a3165d01ae5da877b1969016602988130ebe2d7c5668c0304e2257c620404b80a6204c329804b10ea32d2025c5ef00c1011e00e817d06a60732010c3510182000200ec1d700420074427811511922df2010cceb003b0074029881303ae2964684401d808e007401080d0803b075c67a80cf003a12e4025401d83ae033c427889106120d4400f801c808f024c0eb8d0900b2005467a8047012e075c038405983ae021a023c1d71a1217945be8093008e014c54880751025011e298850903ae2df40498bd700d63eec409875f008e02ac0d18c1f02be02e4079930e808f075c0498047038e0162079c0ff0395025e0eb81f28127024c0034071801234242f280708127075c1388c62800f001c32988eb155628842f587eb126a204c3328053149d001e00380110125001e0038a9311d62aac25a812a8127007c00040078216001c1ae8096800f024c4be80f3000e014c409865310ea2a3a079c0f3000e014c45a881281e723ac0038053102647cc37e409383ae2a9c550800700a620543298093002a23ac41640938126205c04bc00700a62054329809700122164543409795421e2400340939542024c474800f0a1e001c02988150ca603cc04b815f0c2503ce00781c7000e014c409875f035a4fe204bc2e3031e355a049c353039a024c1ae80f30012054c54940939326194c0038053102a20b2003c0d1000e2a8435e8629146e024c2278137008d024e0d8800a800f001c0688aa10216264c0408047038e28dc329809305261d9c5428698800f001c0688aa10d2a044402381b1146d001e06881b9154207dc16f8695109a011c51b8a87256e2884527897d012e079c6f88007152506e60688aa1146e06e40fbc01d137e0f220dcc6bd191e011c0d8c1c71246293a0d6c26d1441053605b814c834f09c45494177a7064e82099c4f90011041e66981f1152503563c4806081a70a24a2640cf83ae033a043cb1304d62a9a02cc20717ad00ee605906316c5005600a803b0e2201641b2401580761af428785fb01f2205c0698177010e005405080a701aa1f9422e84cd2431035615e809e80771af44df88570a1e0e2c388853105ce05b418b81f7034e1cbc98380d5026606b40d880f9007606e41b680370992234c69440d582da14c418b81f7034e1cbc96c88570a1e13741c586bd0a1e49f4a5f81b907363d8c7b394c90b260354305810683ef143c26e86bd03ee49f40dc8f1c83ef1af44df87110a1e0b9c18b813301f2089428781250372) (q (ReplayFast.packedGroup 6 0xcb403980b305a20baa035c01703c613146ac806b0b5a1b3c29c8a1680d71c64237866b098a003c0ae80f101ee032c07e879c80d311bc02980170cd613147958213095644ec88885a90b99019e763814b0635015e50c8a11141e2bc450e40538cd61314237805300363f42029c011002e19ac0f184c51ab211bc1a886cb021e003c34d80530cfe04d47d0815d129e23ac0f4804d1231014e34d8011002e19ac0f184c508de0d44365800f09c2203c0ae83b91e4623ac2ac8aa680370e7c25540178cd6131400b81670b8215c4352869b0d52066400d8591132e4e4200bc3570cd61314057400f802e003c02985c11129014e044800f801e131c00b80ef10da277421b926112be044c15e835d06ae0d8c1a7814116de124c029801f819202ca007c01706c6003c0908056801f19cc23784c700ce005c178800f24c2007c2b980db010203047d740578ce611bc2638067002e0bc400789dd10da10dc00f926106ba02d402b80ff027202f437f94351b59015e2638067002e0bc4237867300ae09dc04a810f06ba007c0ac889b2462021a033c357002f017407d847f13ba02241cf801680bb00f421f80d480a7277419a8779013e0172027c06b00e90116027811900a5010634a8045030e0102022c06900cd009e00480a9004e011400485fe804f1a540c38026808b1a94004804480cf00240124041801202a2013c009017500360a39342801300f44258027002a003400480d5008207bc0a4806680830b8c16c8833004e010428782e30d9901060138009002a0284049819703b6025c6e682e300324a2c92683130c82192c12d802113b2010401e40a19066009c00a850f05c60634050928b1512029c22e8cc6814f009c28782e30d9a029c00a8dcd249a06843208a66814f11e401380151b9a0b8c9a880a70031025e004819b0162035401e80952451009e013806500be002406a8655012e03d408580950202060c09140f5804e017c01e8065079a002406a868f00ca19543fd409783de0524013800901aa00f4930806780ca05a402c402782fe1afc930802700790106068809700ca1a3470480668013029400a804103de042c00480f51486045c08e8764824b377472c81c08083498400a88170082049409d885d007a0674068413b83d606ba092c66f01a2025c30581b08083205c0d9941512be205c00a81b3017211640d180d102fa0c5c01e85fb05c605b434a815b024a1c5409d906100fa01941e6913521fa3d9402082150df104ee09d8d710b1a055a0d9c1a301a217ec59b81dd10ba06be17182ff261209120d1c95f034505f600a881702fa164c04b860b035e06c622c80b90b2617448f141af82fa0b8c0d182ff261207ac12241a3807a205c0cec06500e2191c017417d8d2a03440be81a303390696223805e834721740ef81dd102e15c42c681c91b7506762fd82e3047505f63538324825705f48ce4009821607bc171812b001202341a186cd003104ae0f7810b0255066e0f7883283270f3401e406984da01a20c7c89900e106260108119009504e62198138830b3f5c117912882fb469427390b282df03540e9802080d7219c0354133820204ca0b4c4670ac5057e1cb81cc82ab0e340e64153871e07320a8c3910399053622481cc82970e4c0e64147896607320a1c4e30a5d04e627183e6826f138c68b412f89c605a2004c4fb001104ae27e8008824713fc004411f8a02002208ec52b0011045e29680088223148c004410b8a120022081c5050011040623b800881ff1a4c00440e381c606f201bc58d110500c6018803681fb19bc27240fb9d9e06ca059d35b0a5d023e047819c80a3014405940f98a22040a02ec1af00b9020e32c80831aed03ce5498a4f03da28da06fc235039e4874317403b8886073201bc03712390006000803a81ab000468540278002009a041c0010105034e000810081a3000468740cf800206d2060c001043102e60008944816f00049f240b180022992055c00107f9029600088ca812f000413e409580022e02049c00111f9021e00088c481030004434407f800212f203ac001194901c60008aac80d700045854069800231b2032c001196d01860008c2680bf000468040598002335a029c0011815013e00089c2809700045064047800232ca022c00120be323c685403d80023442017c00117b900960008b1c804300045c2401d83fa07d2007c695050a015a005c271173d001e1388abe8003001c9308001000e0074060800700160074027800722921a4c000801d1c9649fc09c400b80160094000400b8002001c060801c8003001c00080110016504c00e800700020d4400781c7240e011a005c01d000e00041a88045001d001e00e8021005e001c01e804b0d1a002c8f98b7726da2242005c01d005e001c01e804b0bf6002c0e385e5025d012e2fd800b038e42b45c1867910261d7c097892305322efc0c48119102e26c2005cb37001500f600e802f000e008401e804b00162e0c0e3814d025d00f6346801d000e00bc01085e5007a012e07d8045939e06ec141403d8cea506c4484007805e0084022945b000e00f44798972807b001c0298021003a194c40b803d028e204c43a8a05037e33da003c053008a516c0178021003a001c0258817007a051c4098a8b135a2e0a025c05900962c6a02cd45b2826052a029c045003a) (ReplayFast.packedGroup 6 0x137c8d18235030a051c0038162803f3ef40f1401b800e0004004890d23463d2c0a891950b52000c0a791a911a2164c1548c5122520a5c02a90af1fae4b0c36f83d880130004730801b000e48b400f91a71a760aa406b84370cd624f435381330256009c23d81090011009e000893d0d52024413081372892087c054401f803636b40638d3a803746548d181511e96003c8d385cd0b1a070c0824017803628dc00f8017154e17b43ec4017800228dc00f8119002e2a84009814700ee2aaa00fc00f14e2007c01481ac803f00045558a3711d6179400f8013154e196446c401f8002003c53880171542007c4be88eb146e196455585e50d321ddc0a38077021e062c10b8149149e2144530800d03dd00960078104803f007c012897c803f003c00080210d4e009c1278aa9146e046435a86b1002e2a84538865924922a9c6f085ed003e09fc0e38a870e5244640744027801e28dc08c86b50d62005c5508a71028e009c54380e90d1e4e640d587b914421d9c0c04027828e00ec74b92670a85009600b8aa10a2a042c54380250bde0032012c00102160084353824f24922aa41558aa68043134c0004017804e2a9c0128a87146e008400b92611525005e0008027154e00945438a3700422aac58c9287087a145c00b8110804f0004009801b00021ae401381671552009454385ef005623ac91e402b80f61b5c1108aaa804f132c00040258002003ca4586b9000e03cc58c83fb007e0584082402192fa006c00fc5f30fb1006e0038a928033003c62e82711541005600781a7189500460488000801f3b3c0004009832a0644a3c4001800e0084007801100120114000401180360042007c2c50012003c0004009804a00240308071005a043c01280090156029400a865900321d840e3816f102e17ec83080590056017c032802f034a028c300803d003e1fcc013402d804a0024000c0190a7e0002012c011004a01c406e80608057029415e8f611b5a04f2013c69110464be436887b30fc21e8400681471ba20b3c8b98e970ff60fe497080e10a2e046c1e283c70a4211943e7811f25d205241668098804713bc0dd89cc803f00f443a87f1031e034200dc021000e002402580590fb200662f2803c802f0f340924011804200440548659007a009c02085f90d621a943468007099a016403285570056145c08887c3130d00460128021000e02540388175001f062402c4007800e017400880190036131c19986b1003e008c00c84c724c2006c003801111860d7405c8459001e005c112814105862ba418b8fe90086440200bc02300320d8c19981030d6a498400d80070022230c1ae80b908b220dc7f48e4b03c2005c09780d302e6431a011c019000e006c00888c306ba02e422c9044803f0bc42c8401b80320ccc2c6801b06ba001c032401b8046007c00380110032040c34788c306ba02e400d8b770cb20764027401b800e004400c81030a26230c1ae80b908b2076434780830035008e00385130095007e35a85130d620d7411d88368037064c3fd401986ba001c007810f008e025401087f5005d005e019828b24a62b1c1304011898611bc7d0800700220d4405b80d106ae03542e58561000e035432a80cf03c616047109232800f11bc262866b000e066400d80070332005c2e6846f098a39fc00384c527e2005c0cc91670d3e00dc08186b50d4e1ac42378d59066a149402a82fb10ee1a3c08a92351d79001e0298017098a3564007800700321ae4285816b1cf205e40168527061a008a00cc46f098a007c73f84c5002e001c00f8177024204a42378cb10cd60e142548019025a044a00cc46f0cd613142548d59002e001c00f8177070a0e1c09480291962014c0078019061a514c0b2804d006245a42fe8d230481013606180ad047100c60a181030165007e23780530cd6131400f803128f1007e02980170cd613142e686830d4e357a003c017000e0b4c0f18121025211bc65880530cd613146ac800f00a2007c34186a50d4e280425484ab1abe10dc19a93671a7604b41868993284a037c897401f80a2001c00b81e3024204a42378cb100a619ac2628d59001e013400f85cd10fa4cac03e8da70b3e03f425580bf018a487c384808f025a509452a8a21033e04344569108809b001c262810f002e003c08185110d1e0b2c6ac804d0519007e2628145002e014c2378cb10b9a014409081290cd613146af84a9095603f421b801f00ae04b42019289297202ca02bc4c5002e014c2378cb10b9a03f4028866b095212ac21b801f0cfe001c50082d303c604a46ac800f0dfe021403986c71326509406f805700ce448200fc08b011a007a028c007024204a42378cb100a6043c00b866b098a356435c84d50a1605ac02894b11cf200c4293883b0b9a1bfc20380ed05d604b443988811ed221c2003c01703c604842378cb10cd6131424080070a621ae426a850b12520144a588e790a4e04442558261292a16b4367807f0f761ef444e872f022a026c11e8f8b1f29001e00b811504d6005c0f1812900a619ac2628d59001e11bc034813500fa12ac407921f043a245c0034069802e078c09080530cd61314007846f0e3201ac034807501e203dc06580f90fad01d6029866b098a11bc4a78f230cfe12a4255843701c601ce21b846f1962014c00b84c51ab2033424983fb080e))) (q (ReplayFast.packedGroup 5 0x3e00280e5002d00060008005802e09c401d40018022001c00086250d221a5c347800b007e0114496853f0086043c0024001802e346400b800104e2009a000c01b002600949b18009000208240058021001e1a84025802500160084000936300120824007881705e20052007c0070032003c22c91df22e2051c0834015800e00946cb81c70bf6002c01080530d4e000432c812725421d9c34c8015000e17ec02986a9132e00640b8800f08b2477c0a3871c802b04fc0039255006a3b544dc9115116100062fd800b004200240238571000201ac02e869b0d52071c1b88335132e22cc09892a10ec61e640098019027e01b40af81470029002e004800b002d00560038014805b053403d803c80070164001402b80a2000a011c02f0005002602a80038042005c001804700ce015c019802b009e00640038271029a00fc004814724fa01f200ec2710039000e001801d002309c400b400380d200440188025002e008c00181f1005a016c005804d005601e44e68017000607c400580cb099223b202dc05b002e008c305808080b70e7c008c023005a03640628017002201dc039800900e21182011c02d0046351401289cd00b5008e06c80c5009a019401586a50d52008c2308009004a01d4037823a80471aa4352803100460092016c02d00fe0092016c017000607c4031802d009a002a031c083077200462e68ed50022018c01240118fa20024008800e8107182c00b800301d6020430a920f00110206001821301cd01fe1059321009a2734015407da8a205ec30c4077a8a226e44f7407580e63d340a98d3b232d01ce0a581551a763d1a038c04f00b5003e0a680188017003c005400182ce0002035c1fb000101a6407800080cf2344000406590620002030c00f0689017e2a2800080bb277c000405ba68e000202cd3250001015e486800080ab0afc00040538d060002028c67f0001013e35c8000809b19b4000404b8cd60002023c669000101160078bf08087003c4ea4041801e2e5a01fc00f189500f60078c388077003c5a64039801e316201bc5c1000100ce2e280008063171c000402f8d020002016c689000100ae34380008053003c5cd4027801e318a00fc00f18d500760078c668027004c000401ba9060002004c0010012007c2e385c5003644a400b8027235200a40e9801c8053000401391a90012007c2e28b7f0c062e0a013c0010012007c2e2860a803f00046bd80088037000400491a70b8e4e0c2648db900b600e40dd801b2792005a00dc3b9001300042698001001219a446886870d4a1aa400d8ed5003e0904000800911a2006c33486870d4a1aa400f91291daa) (q (ReplayFast.packedGroup 2 0x9c0048015004a002c40b8013000e242c00181a8800f001c00b80130022009400588170032010401f85ef0a1e042c00680288033005400380010046205c2fd801305d200fc2c9829b03e20274024805f121600b422c810b22de051c01e86470071002e00380170016004400280611126007a00ac02b0001) (ReplayFast.packedGroup 0 0x28001006e005c001801c800b004401380050b06005a001c011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38988 : (runProg 6 (evenMask 217) (s38988,get4 s38988 0) p38988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h117 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R Z7056 u85 85),(R u1 Z3 1)⟩,⟨Z958,Z5045,Z958,Z958⟩,⟨(R u98 Z1956 98),Z5540,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2825,(R (R Z6342 u52 52) u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4168 u84 84),(R Z7272 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5141 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,(R Z5689 u117 117),Z2136,Z2136⟩,⟨Z3117,Z6632,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u63 63) u127 127),(R (R Z7481 u52 52) u80 80),(R u1 Z398 1)⟩,⟨Z1581,Z5285,Z1581,Z1581⟩,⟨Z2347,(R (R Z5852 u63 63) u127 127),Z2347,Z2347⟩,⟨Z3390,(R Z6767 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z684,Z4922,(R Z7668 u85 85),Z684⟩,⟨(R u107 Z1796 107),(R (R Z5413 u90 90) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2582 u52 52),Z6092,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3614,(R Z6891 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3868,Z7100,(R u65 Z22 65)⟩,⟨Z1047,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5577 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6395 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,Z4228,Z7313,Z287⟩,⟨Z1360,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R (R Z5731 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3199 126),Z6674,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4528,(R Z7508 u85 85),(R u76 Z470 76)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5316 u90 90),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2427 u15 15) u43 43) u63 63),(R Z5962 u75 75),(R (R (R Z2427 u15 15) u43 43) u63 63),(R (R (R Z2427 u15 15) u43 43) u63 63)⟩,⟨Z3447,(R Z6794 u85 85),Z3447,Z3447⟩⟩,⟨⟨Z778,Z4953,(R (R Z7757 u28 28) u52 52),Z778⟩,⟨(R u98 Z1848 98),Z5443,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2644,Z6160,Z2644,Z2644⟩,⟨Z3675,Z6918,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3971 u63 63) u127 127),Z7159,(R u1 Z38 1)⟩,⟨(R Z1127 u85 85),(R Z5092 u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u56 Z2036 56),(R (R Z5607 u63 63) u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2957 121),(R Z6442 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4294 u90 90),Z7378,(R u71 Z319 71)⟩,⟨(R u76 Z1439 76),Z5210,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2269 107),(R (R Z5767 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3318,(R Z6716 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),Z4666,Z7563,(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5344 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2479 u64 64),Z6004,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3503,(R Z6822 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4975 u117 117),Z7793,(R u65 Z851 65)⟩,⟨Z1864,Z5471,Z1864,Z1864⟩,⟨Z2694,(R Z6220 u75 75),Z2694,Z2694⟩,⟨Z3732,Z6955,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,(R (R Z7205 u28 28) u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R Z2081 u120 120),Z5641,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4346,(R (R Z7430 u80 80) u85 85),(R u7 Z336 7)⟩,⟨(R u126 Z1535 126),Z5247,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2288 76),(R Z5824 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3352,Z6741,Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z4904 u84 84),Z7604,Z644⟩,⟨(R u98 Z1757 98),(R Z5375 u90 90),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2509 57),(R Z6036 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z6866,Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5008 u117 117),(R Z7846 u52 52),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1918 u117 117),Z5510,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2744,Z6284,Z2744,Z2744⟩,⟨Z3765,Z7005,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7063,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z5052 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z1963 98),(R Z5547 u117 117),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2831 56),(R Z6356 u85 85),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7281 u52 52) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5149 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z5697 u63 63) u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3121,(R Z6646 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z430 65),Z4441,(R Z7489 u85 85),(R u65 Z430 65)⟩,⟨Z1591,(R Z5294 u117 117),Z1591,Z1591⟩,⟨(R u126 Z2384 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3418,Z6775,Z3418,Z3418⟩⟩,⟨⟨(R Z700 u80 80),Z4931,(R (R Z7683 u52 52) u85 85),(R Z700 u80 80)⟩,⟨Z1814,Z5420,Z1814,Z1814⟩,⟨(R u98 Z2596 98),(R Z6112 u80 80),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3619,Z6896,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7130 u28 28),(R u65 Z26 65)⟩,⟨(R u24 Z1079 24),(R (R Z5076 u84 84) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u71 Z2007 71),Z5587,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6410 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R Z4252 u63 63) u127 127),Z7328,Z291⟩,⟨Z1368,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1368,Z1368⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5739 u117 117),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3203 126),(R Z6684 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4564,(R Z7526 u28 28),(R u76 Z481 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5321 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u107 Z2434 107),Z5967,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,Z6800,Z3458,Z3458⟩⟩,⟨⟨(R Z782 u15 15),Z4958,(R Z7762 u28 28),(R Z782 u15 15)⟩,⟨Z1852,Z5452,Z1852,Z1852⟩,⟨Z2649,(R Z6172 u75 75),Z2649,Z2649⟩,⟨Z3691,Z6923,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u84 84),(R Z7168 u52 52),(R u65 Z62 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5097 u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u56 Z2047 56),Z5615,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2961 121),(R Z6460 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7393 u52 52),(R u71 Z324 71)⟩,⟨(R Z1469 u30 30),(R Z5218 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2273 107),Z5772,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z6721 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4672 u63 63) u127 127),(R Z7572 u85 85),Z599⟩,⟨(R u98 Z1741 98),(R (R Z5348 u90 90) u117 117),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2485,Z6012,Z2485,Z2485⟩,⟨Z3517,(R Z6842 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z866,Z4980,Z7822,Z866⟩,⟨Z1876,(R (R Z5487 u63 63) u127 127),Z1876,Z1876⟩,⟨(R Z2713 u120 120),(R Z6232 u75 75),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3738,Z6964,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R Z7220 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u24 Z1193 24),(R Z5121 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u57 Z2091 57),(R Z5648 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z6568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4369,(R (R Z7448 u28 28) u80 80),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u126 Z1546 126),Z5256,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),(R (R Z5831 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,Z6745,Z3359,Z3359⟩⟩,⟨⟨Z650,(R Z4908 u84 84),Z7615,Z650⟩,⟨(R u98 Z1761 98),(R Z5391 u90 90),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u57 Z2521 57),Z6048,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z6874,Z3572,Z3572⟩⟩,⟨⟨(R Z915 u90 90),Z5015,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u117 117),Z5515,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6296 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,(R Z7029 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R (R Z7072 u28 28) u80 80),(R u1 Z14 1)⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨Z1974,Z5564,Z1974,Z1974⟩,⟨(R (R Z2876 u120 120) u127 127),Z6374,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z261,Z4196,(R (R Z7292 u52 52) u75 75),Z261⟩,⟨Z1296,(R Z5155 u84 84),Z1296,Z1296⟩,⟨(R u98 Z2177 98),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6654,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4466 u63 63) u127 127),Z7496,Z446⟩,⟨(R Z1603 u127 127),Z5301,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2391 126),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z6780 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z704 u80 80),(R Z4937 u90 90),(R Z7737 u28 28),(R Z704 u80 80)⟩,⟨Z1827,(R Z5427 u117 117),Z1827,Z1827⟩,⟨Z2608,(R Z6130 u28 28),Z2608,Z2608⟩,⟨Z3645,Z6900,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7140,(R u65 Z30 65)⟩,⟨(R u24 Z1089 24),(R (R Z5081 u84 84) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u71 Z2016 71),(R Z5594 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6424,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R Z4266 u90 90),(R (R Z7341 u52 52) u85 85),Z296⟩,⟨(R Z1388 u75 75),(R Z5195 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2242,(R (R Z5746 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R Z6694 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4587 u63 63) u127 127),Z7538,(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1674 1),(R Z5327 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3472,(R Z6806 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R Z4962 u117 117),Z7777,(R u1 Z814 1)⟩,⟨(R u98 Z1856 98),Z5457,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2656,(R Z6184 u75 75),Z2656,Z2656⟩,⟨Z3708,(R (R Z6936 u28 28) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R Z7174 u75 75),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5102 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R Z5628 u117 117),Z2061,Z2061⟩,⟨Z2965,(R Z6484 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z328 71),Z4324,(R (R Z7409 u52 52) u80 80),(R u71 Z328 71)⟩,⟨Z1479,(R Z5231 u117 117),Z1479,Z1479⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5779 u117 117),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3327,Z6727,Z3327,Z3327⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4706 u63 63) u127 127),(R Z7591 u28 28),(R Z621 u15 15)⟩,⟨(R u98 Z1749 98),(R Z5353 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2497,(R Z6022 u52 52),Z2497,Z2497⟩,⟨Z3524,(R (R Z6846 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨Z878,(R Z4987 u117 117),Z7827,Z878⟩,⟨Z1888,Z5492,Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6245 u85 85),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3754,(R Z6976 u85 85),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4124 u84 84),(R (R (R Z7228 u28 28) u75 75) u85 85),(R Z162 u12 12)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u121 Z2115 121),(R Z5659 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6581,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4376,(R Z7456 u80 80),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1555,Z5262,Z1555,Z1555⟩,⟨Z2323,(R Z5839 u117 117),Z2323,Z2323⟩,⟨Z3376,(R Z6750 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4913 u84 84),(R Z7625 u52 52),Z654⟩,⟨Z1765,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6880,Z3589,Z3589⟩⟩,⟨⟨Z926,Z5029,Z926,Z926⟩,⟨Z1934,(R (R Z5520 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3786,(R Z7037 u75 75),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7078 u80 80),(R u1 Z18 1)⟩,⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6384,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z268,Z4212,(R Z7302 u80 80),Z268⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5168 u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2217 107),Z5715,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6666 u52 52),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4510 u63 63) u127 127),(R Z7503 u85 85),Z459⟩,⟨(R u24 Z1614 24),(R Z5308 u117 117),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2403,Z5956,Z2403,Z2403⟩,⟨Z3441,(R Z6788 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4946 u90 90),(R Z7751 u28 28),(R (R Z754 u75 75) u80 80)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5433,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R Z2635 u52 52),Z6151,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,(R Z6910 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3923,Z7154,(R u65 Z34 65)⟩,⟨(R (R Z1123 u85 85) u88 88),(R Z5088 u84 84),(R (R Z1123 u85 85) u88 88),(R (R Z1123 u85 85) u88 88)⟩,⟨(R u71 Z2022 71),Z5601,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6432,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4284 u90 90),(R (R Z7360 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R Z1392 u75 75),(R (R Z5204 u90 90) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2259,Z5761,Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z6708,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4646 u63 63) u127 127),Z7557,(R u76 Z588 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2472,(R Z5990 u28 28),Z2472,Z2472⟩,⟨Z3495,Z6813,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z827 1),Z4968,Z7786,(R u1 Z827 1)⟩,⟨(R u98 Z1860 98),Z5466,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2660,(R Z6208 u75 75),Z2660,Z2660⟩,⟨Z3715,(R Z6949 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4082,(R (R Z7186 u52 52) u75 75),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1149 7),(R Z5108 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R Z5634 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4328,(R Z7419 u80 80),(R u71 Z332 71)⟩,⟨(R Z1497 u85 85),Z5241,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u76 Z2283 76),Z5818,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3337,(R Z6733 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z629,(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7595 u28 28) u52 52),Z629⟩,⟨(R u98 Z1753 98),(R Z5366 u90 90),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2504 u80 80),Z6029,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3548,Z6852,Z3548,Z3548⟩⟩,⟨⟨Z885,Z4995,(R Z7838 u52 52),Z885⟩,⟨Z1897,(R (R Z5502 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2732,Z6268,Z2732,Z2732⟩,⟨Z3760,(R Z6997 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4142 u84 84),(R (R Z7253 u28 28) u75 75),(R u76 Z182 76)⟩,⟨(R u57 Z1239 57),(R (R Z5134 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5668 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6588,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4400,(R Z7470 u80 80),(R (R Z386 u80 80) u88 88)⟩,⟨(R (R Z1577 u15 15) u63 63),Z5270,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2342,Z5845,Z2342,Z2342⟩,⟨Z3384,(R Z6760 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4917 u84 84) u117 117),(R (R Z7646 u28 28) u85 85),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1789 u43 43),(R (R Z5404 u90 90) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2548 121),Z6082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z6886 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z940,(R Z5038 u117 117),Z940,Z940⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5531 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u126 Z2815 126),(R Z6328 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R Z7049 u75 75),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R Z7058 u28 28),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5046 u63 63) u127 127),Z961,Z961⟩,⟨(R u98 Z1957 98),(R (R Z5541 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 Z2826 56),(R Z6348 u80 80),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4176 u84 84) u117 117),(R Z7273 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5142 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2140,Z5691,Z2140,Z2140⟩,⟨Z3118,Z6634,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z418 65),Z4421,(R (R Z7484 u52 52) u80 80),(R u65 Z418 65)⟩,⟨Z1582,(R Z5288 u117 117),Z1582,Z1582⟩,⟨(R u126 Z2377 126),(R Z5853 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z6769 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z687,Z4925,(R (R Z7671 u52 52) u85 85),Z687⟩,⟨(R u107 Z1799 107),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z6094 u52 52),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3615,Z6892,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3873,Z7102,(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5073 u84 84) u90 90),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z6398,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z288,(R Z4240 u117 117),Z7316,Z288⟩,⟨(R Z1363 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5734 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3200 126),Z6675,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,(R Z4540 u117 117),(R (R Z7510 u52 52) u85 85),Z473⟩,⟨(R Z1654 u88 88),(R Z5317 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u107 Z2428 107),(R Z5963 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R Z6796 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z4954,(R Z7759 u28 28),(R (R Z779 u12 12) u15 15)⟩,⟨Z1849,Z5444,Z1849,Z1849⟩,⟨Z2645,(R Z6162 u52 52),Z2645,Z2645⟩,⟨Z3677,Z6919,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4049 u84 84),Z7163,(R u1 Z40 1)⟩,⟨(R Z1128 u88 88),(R Z5094 u84 84),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2041,Z5610,Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6446,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4300 u90 90) u117 117),(R Z7381 u52 52),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5211,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z5768,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3319,Z6717,Z3319,Z3319⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z4669 u63 63) u127 127),(R Z7566 u52 52),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u65 Z1703 65),(R Z5345 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6006,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,(R (R Z6827 u52 52) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),Z4977,Z7795,(R u65 Z853 65)⟩,⟨Z1869,(R (R Z5472 u63 63) u127 127),Z1869,Z1869⟩,⟨Z2695,(R Z6224 u75 75),Z2695,Z2695⟩,⟨Z3733,(R Z6957 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4105 u117 117),(R Z7210 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1187 24),(R Z5117 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2082 u120 120),(R (R Z5642 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4356 u117 117),(R (R (R Z7432 u52 52) u80 80) u85 85),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u126 Z1536 126),Z5248,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3353,Z6742,Z3353,Z3353⟩⟩,⟨⟨Z646,(R (R Z4905 u84 84) u90 90),Z7612,Z646⟩,⟨(R u98 Z1758 98),(R Z5380 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6867 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5010,(R Z7848 u52 52),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5511,Z1919,Z1919⟩,⟨Z2772,(R Z6288 u52 52),Z2772,Z2772⟩,⟨Z3775,Z7017,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,Z7064,(R u1 Z11 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,Z5549,Z1966,Z1966⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6362 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7283 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5150 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z5698 u117 117),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3124,(R Z6648 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z431 65),Z4448,(R Z7491 u28 28),(R u65 Z431 65)⟩,⟨Z1600,Z5296,Z1600,Z1600⟩,⟨(R u126 Z2386 126),(R (R Z5862 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z6777 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R Z701 u80 80),(R Z4933 u117 117),(R (R Z7687 u52 52) u85 85),(R Z701 u80 80)⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨(R u98 Z2598 98),Z6118,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3620,Z6897,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7132 u28 28),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5077 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z5588,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z6412 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,(R Z4254 u90 90),(R Z7330 u52 52),Z293⟩,⟨Z1369,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1369,Z1369⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5741,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3204 126),Z6686,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4576 u117 117),(R Z7527 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5322 u90 90),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u107 Z2438 107),Z5968,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,Z6801,Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z4959,(R (R Z7764 u28 28) u52 52),(R (R Z783 u12 12) u15 15)⟩,⟨Z1853,(R (R Z5453 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2651,(R (R Z6176 u75 75) u80 80),Z2651,Z2651⟩,⟨Z3692,Z6927,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R Z7170 u52 52),(R u65 Z63 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5098 u84 84) u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u56 Z2049 56),(R (R Z5616 u63 63) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2962 121),(R Z6468 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7394,(R u71 Z325 71)⟩,⟨(R Z1470 u30 30),(R (R Z5221 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2274 107),(R (R Z5773 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3323,Z6724,Z3323,Z3323⟩⟩,⟨⟨Z609,Z4688,(R (R Z7576 u52 52) u85 85),Z609⟩,⟨(R u98 Z1743 98),(R Z5350 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2486,Z6014,Z2486,Z2486⟩,⟨Z3519,(R Z6843 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z873,Z4983,Z7823,Z873⟩,⟨Z1877,Z5488,Z1877,Z1877⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6236 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3739,Z6967,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4119 u63 63) u127 127),(R Z7222 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5122 u84 84),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u57 Z2093 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6573,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4370,(R (R Z7449 u28 28) u80 80),(R u7 Z341 7)⟩,⟨(R Z1547 u90 90),(R (R Z5257 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2318 u46 46),(R Z5833 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,(R Z6746 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z651,(R Z4909 u84 84),(R Z7616 u52 52),Z651⟩,⟨(R u98 Z1762 98),(R Z5392 u90 90),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z6876 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5016,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5516,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6300 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,Z7031,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7073 u80 80),(R u1 Z15 1)⟩,⟨(R u24 Z976 24),(R Z5060 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,(R (R Z5565 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6380,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z264,Z4200,(R Z7294 u80 80),Z264⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u98 Z2180 98),(R (R Z5707 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6656,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4467 u63 63) u127 127),Z7497,Z450⟩,⟨(R Z1604 u127 127),(R (R Z5302 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z5930,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R (R Z6783 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4939 u90 90),(R (R Z7739 u28 28) u52 52),(R u71 Z745 71)⟩,⟨Z1836,(R (R Z5430 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2613,(R Z6132 u28 28),Z2613,Z2613⟩,⟨Z3647,(R Z6901 u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3903 u84 84),(R Z7143 u52 52),(R u65 Z31 65)⟩,⟨(R u24 Z1092 24),(R (R Z5082 u84 84) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u71 Z2018 71),Z5596,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6426,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z297,(R Z4270 u90 90),(R Z7357 u28 28),Z297⟩,⟨Z1389,(R Z5196 u90 90),Z1389,Z1389⟩,⟨Z2253,(R Z5748 u117 117),Z2253,Z2253⟩,⟨(R u126 Z3208 126),Z6698,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z4624,(R Z7550 u52 52),(R (R Z519 u15 15) u43 43)⟩,⟨(R u1 Z1675 1),(R Z5332 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z5978,Z2459,Z2459⟩,⟨Z3475,(R Z6808 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4965 u63 63) u127 127),Z7778,(R u1 Z817 1)⟩,⟨(R u98 Z1857 98),(R Z5460 u117 117),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2657,(R (R Z6188 u75 75) u85 85),Z2657,Z2657⟩,⟨Z3710,(R Z6937 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R (R Z7178 u28 28) u75 75),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5103 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,Z5630,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6486 u52 52) u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4325,(R (R Z7413 u28 28) u80 80),(R u71 Z329 71)⟩,⟨Z1485,(R (R Z5234 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z5782 u63 63) u127 127),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3328,(R Z6729 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4707 u63 63) u127 127),(R Z7592 u28 28),(R Z623 u15 15)⟩,⟨(R u98 Z1750 98),(R Z5356 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2501,(R Z6024 u52 52),Z2501,Z2501⟩,⟨Z3545,(R Z6847 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z879,Z4989,(R Z7828 u52 52),Z879⟩,⟨Z1893,(R (R Z5493 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6248 u85 85),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,(R Z6978 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4128 u84 84) u90 90),(R (R Z7232 u75 75) u85 85),(R Z163 u12 12)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5128 u84 84),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u121 Z2117 121),Z5661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6584,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4380,(R Z7457 u80 80),(R u71 Z361 71)⟩,⟨Z1558,(R Z5264 u117 117),Z1558,Z1558⟩,⟨Z2325,Z5841,Z2325,Z2325⟩,⟨Z3378,(R (R Z6754 u28 28) u75 75),Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z7627,Z657⟩,⟨Z1771,(R Z5398 u90 90),Z1771,Z1771⟩,⟨(R u121 Z2541 121),Z6076,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z6883 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z928,(R Z5032 u117 117),Z928,Z928⟩,⟨(R (R Z1945 u34 34) u46 46),Z5522,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 Z2789 62),(R Z6315 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3789,(R (R Z7038 u75 75) u80 80),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7088,(R u65 Z19 65)⟩,⟨Z1038,(R Z5068 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z5573 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z6386,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z269,Z4216,(R Z7303 u80 80),Z269⟩,⟨Z1341,(R Z5170 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2220 107),(R (R Z5716 u63 63) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3195 126),(R Z6668 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z460,(R (R Z4511 u63 63) u127 127),(R Z7505 u85 85),Z460⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2423 u15 15) u43 43),Z5958,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3443,(R Z6789 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z772,(R (R Z4948 u90 90) u117 117),(R (R Z7752 u28 28) u52 52),Z772⟩,⟨(R u98 Z1845 98),Z5436,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2637 u52 52),Z6152,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z6912 u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3931,Z7155,Z35⟩,⟨(R (R Z1124 u85 85) u88 88),(R Z5089 u84 84),(R (R Z1124 u85 85) u88 88),(R (R Z1124 u85 85) u88 88)⟩,⟨(R u71 Z2023 71),Z5602,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6434,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4287 u90 90),Z7363,(R u7 Z316 7)⟩,⟨(R Z1393 u75 75),(R Z5206 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5762,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3303 126),(R Z6710 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4647 u63 63) u127 127),(R Z7559 u52 52),(R u76 Z592 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5340 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5992 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,Z6814,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),Z4969,Z7787,(R u65 Z840 65)⟩,⟨Z1861,Z5467,Z1861,Z1861⟩,⟨Z2661,(R Z6212 u75 75),Z2661,Z2661⟩,⟨Z3725,Z6950,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4084,(R (R Z7197 u75 75) u80 80),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u71 Z1172 71),(R Z5109 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z5636,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6544 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4332,(R (R Z7421 u52 52) u80 80),(R u71 Z333 71)⟩,⟨(R Z1498 u85 85),(R Z5243 u117 117),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u76 Z2284 76),(R Z5819 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩,⟨⟨Z631,(R (R Z4730 u63 63) u127 127),(R Z7596 u28 28),Z631⟩,⟨(R u98 Z1754 98),(R (R Z5369 u90 90) u117 117),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2505 u80 80),Z6030,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3550,(R Z6854 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z887,Z4996,(R Z7842 u52 52),Z887⟩,⟨Z1898,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1898,Z1898⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3762,(R Z6998 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4144 u84 84),(R (R Z7254 u28 28) u75 75),(R u76 Z185 76)⟩,⟨(R u57 Z1242 57),(R Z5136 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5671 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6592,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),(R (R Z7472 u52 52) u80 80),Z387⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z5273 u117 117),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2344,(R (R Z5846 u63 63) u127 127),Z2344,Z2344⟩,⟨Z3385,(R (R Z6762 u52 52) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4919 u84 84),(R (R (R Z7650 u28 28) u52 52) u85 85),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1790 u43 43),(R Z5406 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2556 u117 117),Z6083,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z6887,Z3610,Z3610⟩⟩,⟨⟨Z942,Z5040,Z942,Z942⟩,⟨(R u98 Z1951 98),Z5535,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 Z2816 126),(R Z6332 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R (R Z7051 u52 52) u75 75),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7059,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5047 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1961 98),Z5543,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u56 Z2828 56),Z6350,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R (R Z7276 u52 52) u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5144 u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z5692 u63 63) u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3119,Z6636,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z421 65),Z4428,(R (R Z7486 u52 52) u80 80),(R u65 Z421 65)⟩,⟨Z1585,Z5290,Z1585,Z1585⟩,⟨(R u126 Z2380 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z6770,Z3413,Z3413⟩⟩,⟨⟨Z695,Z4929,(R (R Z7676 u52 52) u85 85),Z695⟩,⟨(R u107 Z1805 107),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u98 Z2589 98),Z6100,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3616,Z6894,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7111 u85 85),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5074 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z6400,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z289,Z4248,(R Z7322 u28 28),Z289⟩,⟨(R Z1364 u28 28),(R Z5181 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2236 107),Z5736,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3201 126),Z6680,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4548,(R Z7522 u28 28),(R u76 Z477 76)⟩,⟨(R Z1655 u80 80),(R Z5319 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2429,(R Z5964 u75 75),Z2429,Z2429⟩,⟨Z3454,Z6797,Z3454,Z3454⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4955,(R Z7760 u28 28),(R (R Z780 u12 12) u15 15)⟩,⟨Z1850,Z5446,Z1850,Z1850⟩,⟨Z2646,(R Z6164 u52 52),Z2646,Z2646⟩,⟨Z3689,(R Z6920 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4050 u84 84),(R Z7165 u52 52),(R u1 Z41 1)⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨(R u56 Z2042 56),Z5611,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4308 u90 90),Z7384,(R u71 Z321 71)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u107 Z2271 107),Z5769,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3320,Z6718,Z3320,Z3320⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R Z4670 u63 63) u127 127),(R (R Z7568 u28 28) u85 85),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R u65 Z1704 65),(R Z5346 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z6008,Z2481,Z2481⟩,⟨Z3506,(R Z6839 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4978 u63 63) u127 127),(R Z7796 u52 52),(R Z859 u85 85)⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨Z2700,(R (R Z6226 u52 52) u75 75),Z2700,Z2700⟩,⟨Z3735,(R Z6959 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4107 u117 117),(R Z7211 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5119 u84 84),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R (R Z6562 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4362,(R (R Z7446 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R u126 Z1541 126),Z5251,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,(R (R Z5827 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3355,Z6743,Z3355,Z3355⟩⟩,⟨⟨Z647,(R Z4906 u84 84),Z7613,Z647⟩,⟨(R u98 Z1759 98),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u57 Z2515 57),(R Z6044 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,Z6869,Z3569,Z3569⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5011 u63 63) u127 127),(R Z7849 u52 52),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),Z5513,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6292,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3776,(R Z7020 u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7066 u52 52),(R u1 Z12 1)⟩,⟨Z969,(R (R Z5056 u63 63) u127 127),Z969,Z969⟩,⟨(R u98 Z1968 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6364 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),(R (R Z7285 u52 52) u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5151 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2171 98),(R (R Z5701 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6650,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4453 u117 117),Z7492,(R Z436 u75 75)⟩,⟨(R Z1601 u127 127),(R (R Z5297 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2388 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z6778,Z3422,Z3422⟩⟩,⟨⟨(R Z702 u80 80),Z4935,(R Z7734 u28 28),(R Z702 u80 80)⟩,⟨Z1823,Z5424,Z1823,Z1823⟩,⟨(R u98 Z2602 98),Z6120,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3642,Z6898,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7135 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z1083,(R (R Z5078 u84 84) u90 90),Z1083,Z1083⟩,⟨(R u71 Z2012 71),Z5591,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4256 u90 90),(R (R Z7333 u28 28) u85 85),Z294⟩,⟨Z1372,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨(R u107 (R Z2240 u75 75) 107),(R (R Z5742 u63 63) u127 127),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3205 126),Z6688,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4582,(R (R Z7529 u28 28) u52 52),(R (R Z514 u12 12) u15 15)⟩,⟨Z1659,(R (R Z5323 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u107 Z2440 107),(R Z5972 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3470,Z6802,Z3470,Z3470⟩⟩,⟨⟨(R Z784 u12 12),Z4960,(R (R Z7766 u28 28) u52 52),(R Z784 u12 12)⟩,⟨Z1854,Z5454,Z1854,Z1854⟩,⟨Z2652,(R Z6178 u75 75),Z2652,Z2652⟩,⟨Z3696,Z6928,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4060 u90 90),(R Z7172 u52 52),(R u65 Z64 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5100 u84 84),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2052,Z5625,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z6472 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4316,(R Z7398 u80 80),(R u71 Z326 71)⟩,⟨(R Z1472 u30 30),Z5222,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5775 u117 117),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3324,Z6725,Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R Z4691 u63 63) u127 127),(R Z7588 u28 28),Z618⟩,⟨(R u98 Z1744 98),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2488,Z6016,Z2488,Z2488⟩,⟨Z3521,(R Z6844 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z875,Z4984,Z7824,Z875⟩,⟨Z1879,Z5489,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),Z6240,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3750,(R Z6969 u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4120 u63 63) u127 127),(R Z7223 u75 75),Z141⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5123 u84 84) u117 117),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u57 Z2102 57),(R (R Z5652 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3048 121),Z6576,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4371,(R (R Z7450 u28 28) u80 80),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R Z2319 u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,(R Z6748 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4910 u84 84),(R Z7621 u52 52),Z652⟩,⟨(R u98 Z1763 98),(R (R Z5393 u90 90) u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u57 Z2524 57),(R Z6056 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,Z6877,Z3575,Z3575⟩⟩,⟨⟨Z917,(R Z5017 u117 117),Z917,Z917⟩,⟨Z1924,(R Z5517 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6304 u80 80) u85 85),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3783,(R Z7032 u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R Z7075 u80 80),(R u1 Z16 1)⟩,⟨(R u24 Z982 24),(R Z5062 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u7 Z1981 7),Z5566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6382,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨Z266,Z4202,(R (R Z7295 u80 80) u85 85),Z266⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5165 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2185,Z5712,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6660,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z457,Z4474,(R Z7499 u52 52),Z457⟩,⟨(R Z1605 u127 127),(R Z5303 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z5939,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z6786 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4940 u90 90),(R Z7749 u28 28),(R u71 Z746 71)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5431,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2632,Z6136,Z2632,Z2632⟩,⟨Z3649,(R Z6903 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3907,Z7152,(R u65 Z32 65)⟩,⟨Z1095,(R (R Z5086 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u71 Z2019 71),(R (R Z5597 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R Z4272 u90 90),(R Z7358 u28 28),Z298⟩,⟨(R Z1390 u75 75),(R Z5197 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2254,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3209 126),Z6700,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4636 u117 117),Z7552,(R u76 Z586 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5333 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2461,Z5980,Z2461,Z2461⟩,⟨Z3489,Z6811,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4966,(R Z7780 u52 52),(R u1 Z823 1)⟩,⟨(R u98 Z1858 98),(R (R Z5463 u63 63) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2658,(R (R Z6196 u28 28) u75 75),Z2658,Z2658⟩,⟨Z3712,(R Z6941 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4074,(R Z7181 u75 75),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1146 7),(R Z5105 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R (R Z5631 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6488 u52 52) u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4326,(R Z7416 u80 80),(R u71 Z330 71)⟩,⟨(R Z1495 u85 85),Z5239,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2280,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3333,(R Z6731 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R Z625 u15 15),(R Z4716 u117 117),(R Z7593 u28 28),(R Z625 u15 15)⟩,⟨(R u98 Z1751 98),(R Z5361 u90 90),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2502 u80 80),Z6026,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3546,Z6849,Z3546,Z3546⟩⟩,⟨⟨Z882,(R (R Z4990 u63 63) u127 127),(R Z7832 u52 52),Z882⟩,⟨Z1894,(R Z5495 u117 117),Z1894,Z1894⟩,⟨Z2723,(R Z6256 u28 28),Z2723,Z2723⟩,⟨Z3757,(R (R Z6980 u52 52) u85 85),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z164,(R Z4136 u84 84),(R (R (R Z7236 u52 52) u75 75) u85 85),Z164⟩,⟨(R u24 Z1203 24),(R Z5131 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 Z2119 121),(R (R Z5662 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z6585,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4392,(R Z7460 u80 80),(R u71 Z364 71)⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨Z2334,(R (R Z5842 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3380,(R Z6757 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z663,(R Z4915 u84 84),(R Z7628 u52 52),Z663⟩,⟨(R Z1787 u43 43),(R Z5401 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z6080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z6884 u75 75),Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z5035 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1948 u46 46),Z5525,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2790 62),(R Z6316 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,(R Z7046 u75 75),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,Z7090,(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5069 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5575,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6392,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,Z4221,Z7307,Z270⟩,⟨Z1353,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2221 107),Z5727,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3197 126),Z6670,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4516,(R Z7506 u85 85),(R Z462 u12 12)⟩,⟨Z1633,(R (R Z5312 u63 63) u127 127),Z1633,Z1633⟩,⟨(R (R Z2425 u15 15) u63 63),Z5960,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3445,(R (R Z6791 u52 52) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z773,(R Z4950 u90 90),(R Z7754 u28 28),Z773⟩,⟨(R u98 Z1846 98),Z5437,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2640,Z6154,Z2640,Z2640⟩,⟨Z3666,(R Z6913 u75 75),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R Z7156 u52 52),(R u1 Z36 1)⟩,⟨(R (R Z1125 u85 85) u88 88),(R Z5090 u84 84),(R (R Z1125 u85 85) u88 88),(R (R Z1125 u85 85) u88 88)⟩,⟨Z2030,(R Z5604 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6436,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4288 u90 90),Z7366,(R (R u7 Z317 7) u15 15)⟩,⟨(R u76 Z1426 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2265 u12 12) u43 43),Z5763,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R u126 Z3306 126),(R Z6712 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R Z4648 u63 63) u127 127),Z7561,(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R u65 Z1698 65),(R Z5341 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5996,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,(R Z6816 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),Z4971,(R Z7789 u52 52),(R u65 Z845 65)⟩,⟨Z1862,Z5468,Z1862,Z1862⟩,⟨Z2663,(R Z6216 u75 75),Z2663,Z2663⟩,⟨Z3727,Z6953,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z88,Z4093,(R (R Z7198 u75 75) u80 80),Z88⟩,⟨(R u71 Z1174 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R (R Z5637 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4340,(R (R (R Z7424 u28 28) u80 80) u85 85),Z334⟩,⟨(R Z1499 u85 85),Z5245,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u76 Z2286 76),Z5821,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3341,(R Z6738 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z632,(R (R Z4731 u63 63) u127 127),Z7601,Z632⟩,⟨(R u98 Z1755 98),(R Z5371 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2506 u80 80),Z6031,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3563,Z6864,Z3563,Z3563⟩⟩,⟨⟨Z897,Z5000,Z7843,Z897⟩,⟨Z1899,(R (R Z5508 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2740,Z6276,Z2740,Z2740⟩,⟨Z3763,(R (R Z6999 u28 28) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4160 u84 84),(R (R (R Z7255 u28 28) u52 52) u75 75),(R Z190 u84 84)⟩,⟨(R u57 Z1245 57),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6596 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R Z7474 u80 80),(R u1 Z389 1)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5275,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2345,(R Z5848 u117 117),Z2345,Z2345⟩,⟨Z3386,Z6765,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7654 u85 85),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1791 u43 43),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z6084,Z2560,Z2560⟩,⟨Z3611,Z6888,Z3611,Z3611⟩⟩,⟨⟨Z943,(R (R Z5041 u63 63) u127 127),Z943,Z943⟩,⟨Z1954,Z5536,Z1954,Z1954⟩,⟨(R u126 Z2818 126),(R Z6334 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3808,Z7054,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7061,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z5050 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1962 98),Z5544,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 Z2829 56),Z6352,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4184 u84 84),(R Z7278 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R Z5694 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3120,Z6644,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z422 65),Z4440,(R (R Z7488 u52 52) u80 80),(R u65 Z422 65)⟩,⟨Z1590,(R (R Z5291 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u126 Z2382 126),(R Z5858 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,Z6772,Z3415,Z3415⟩⟩,⟨⟨(R Z699 u80 80),Z4930,(R (R Z7680 u52 52) u85 85),(R Z699 u80 80)⟩,⟨(R u107 Z1808 107),Z5418,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2592 98),Z6108,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3618,Z6895,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R (R Z7116 u52 52) u85 85),(R u65 Z25 65)⟩,⟨(R u24 Z1077 24),(R (R Z5075 u84 84) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u7 Z1997 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),(R Z6404 u85 85),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z290,(R (R Z4250 u63 63) u127 127),Z7325,Z290⟩,⟨(R Z1365 u28 28),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R (R Z5737 u63 63) u127 127),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3202 126),(R Z6682 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4551 u63 63) u127 127),(R Z7524 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5320 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u107 Z2432 107),Z5966,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,Z6799,Z3456,Z3456⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z4956,(R (R Z7761 u28 28) u52 52),(R (R Z781 u12 12) u15 15)⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨Z2647,Z6168,Z2647,Z2647⟩,⟨Z3690,(R Z6922 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4051 u84 84),Z7167,(R u1 Z43 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5096 u84 84),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u56 Z2044 56),(R Z5613 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2960 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7390 u52 52),(R u71 Z322 71)⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5770 u117 117),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3321,(R Z6719 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4671 u63 63) u127 127),(R Z7571 u85 85),(R (R u76 Z598 76) u80 80)⟩,⟨(R u98 Z1740 98),(R Z5347 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2482,Z6010,Z2482,Z2482⟩,⟨Z3512,(R Z6841 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z864,Z4979,(R Z7821 u52 52),Z864⟩,⟨Z1874,Z5486,Z1874,Z1874⟩,⟨Z2706,(R (R Z6228 u52 52) u75 75),Z2706,Z2706⟩,⟨Z3737,(R Z6961 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u117 117),(R (R Z7217 u28 28) u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5120 u84 84),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u57 Z2089 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R (R Z6564 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R (R Z7447 u28 28) u80 80),(R u7 Z339 7)⟩,⟨(R u126 Z1542 126),(R Z5254 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨Z3357,Z6744,Z3357,Z3357⟩⟩,⟨⟨Z649,(R Z4907 u84 84),Z7614,Z649⟩,⟨(R u98 Z1760 98),(R Z5390 u90 90),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z6872 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5014,(R Z7851 u52 52),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5514,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6294 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7023,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7070 u80 80) u85 85),(R u1 Z13 1)⟩,⟨(R u24 Z971 24),(R (R Z5057 u84 84) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u98 Z1969 98),Z5559,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6368,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4194,(R (R Z7288 u52 52) u75 75),Z247⟩,⟨(R Z1282 u90 90),(R (R Z5153 u84 84) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u98 Z2173 98),(R Z5703 u117 117),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6652,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R Z4456 u117 117),Z7494,Z440⟩,⟨(R Z1602 u127 127),(R Z5299 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2390 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z6779 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z703,(R (R Z4936 u63 63) u127 127),(R Z7736 u28 28),Z703⟩,⟨Z1825,Z5426,Z1825,Z1825⟩,⟨(R u98 Z2605 98),(R Z6124 u85 85),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3644,(R Z6899 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7138,(R u65 Z29 65)⟩,⟨(R u24 Z1088 24),(R (R Z5080 u84 84) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u71 Z2013 71),Z5592,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z6422,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z295,(R Z4260 u90 90),(R Z7339 u85 85),Z295⟩,⟨Z1376,(R Z5193 u90 90),Z1376,Z1376⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5743 u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3206 126),Z6690,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R (R Z4586 u63 63) u127 127),(R Z7537 u52 52),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R u1 Z1672 1),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u127 127),Z5974,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,(R Z6804 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z811,Z4961,(R (R Z7768 u28 28) u52 52),Z811⟩,⟨(R u98 Z1855 98),Z5456,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2655,(R Z6180 u75 75),Z2655,Z2655⟩,⟨Z3707,(R (R Z6934 u80 80) u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4062,(R (R Z7173 u75 75) u80 80),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1141 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5626,Z2058,Z2058⟩,⟨(R u121 Z2964 121),(R Z6476 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4319,(R Z7406 u80 80),(R u71 Z327 71)⟩,⟨Z1476,Z5227,Z1476,Z1476⟩,⟨(R u107 Z2276 107),(R (R Z5778 u63 63) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,Z6726,Z3326,Z3326⟩⟩,⟨⟨(R Z620 u15 15),Z4702,(R Z7590 u28 28),(R Z620 u15 15)⟩,⟨(R u98 Z1746 98),(R Z5352 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2491,Z6020,Z2491,Z2491⟩,⟨Z3522,(R Z6845 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z877,Z4985,(R Z7825 u52 52),Z877⟩,⟨Z1885,(R Z5490 u117 117),Z1885,Z1885⟩,⟨(R Z2716 u84 84),Z6244,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3752,(R (R Z6972 u28 28) u85 85),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z160,(R Z4122 u84 84),(R (R Z7225 u52 52) u75 75),Z160⟩,⟨(R u24 Z1199 24),(R Z5125 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5653,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6580,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4372,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 Z343 7)⟩,⟨Z1554,Z5261,Z1554,Z1554⟩,⟨(R Z2320 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,(R (R Z6749 u75 75) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4911 u84 84),Z7623,Z653⟩,⟨(R u98 Z1764 98),(R Z5395 u90 90),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2530,(R Z6062 u28 28),Z2530,Z2530⟩,⟨Z3579,(R Z6879 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z922,(R (R Z5020 u63 63) u127 127),Z922,Z922⟩,⟨Z1928,Z5519,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3784,(R Z7036 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7077 u80 80),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5066 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5570,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6383,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨Z267,Z4204,(R Z7298 u80 80),Z267⟩,⟨(R Z1312 u28 28),(R Z5166 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2216 107),(R Z5713 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3181 62),Z6664,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z458,(R Z4500 u117 117),(R (R Z7502 u28 28) u85 85),Z458⟩,⟨Z1606,(R (R Z5306 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2401,Z5950,Z2401,Z2401⟩,⟨Z3430,(R Z6787 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4945 u90 90),(R Z7750 u28 28),(R u71 Z751 71)⟩,⟨(R (R Z1842 u34 34) u52 52),Z5432,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R Z2634 u52 52),Z6148,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R (R Z6905 u75 75) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3914,Z7153,(R u65 Z33 65)⟩,⟨Z1121,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6430,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4276 u90 90),(R Z7359 u28 28),(R u7 Z305 7)⟩,⟨(R Z1391 u75 75),(R Z5201 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2256,(R (R Z5752 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3210 126),(R Z6704 u52 52),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4644,(R Z7555 u52 52),(R u76 Z587 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5338 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2463,(R Z5984 u85 85),Z2463,Z2463⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z4967,(R Z7785 u52 52),(R u1 Z825 1)⟩,⟨(R u98 Z1859 98),Z5465,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2659,(R Z6200 u75 75),Z2659,Z2659⟩,⟨Z3713,(R Z6942 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4076,(R Z7184 u75 75),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5107 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6492 u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4327,(R Z7418 u80 80),(R u71 Z331 71)⟩,⟨Z1496,Z5240,Z1496,Z1496⟩,⟨(R u76 Z2281 76),(R (R Z5788 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3335,Z6732,Z3335,Z3335⟩⟩,⟨⟨Z628,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7594 u28 28),Z628⟩,⟨(R u98 Z1752 98),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2503 u80 80),Z6028,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3547,Z6851,Z3547,Z3547⟩⟩,⟨⟨Z884,Z4992,(R Z7835 u52 52),Z884⟩,⟨Z1895,(R (R Z5498 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2729,Z6260,Z2729,Z2729⟩,⟨Z3759,(R Z6996 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4138 u84 84),(R (R Z7252 u28 28) u75 75),(R Z166 u12 12)⟩,⟨Z1235,(R Z5133 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5665,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6586,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4393,(R Z7469 u80 80),(R u71 Z367 71)⟩,⟨(R Z1574 u15 15),(R (R Z5267 u63 63) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2336,(R Z5843 u117 117),Z2336,Z2336⟩,⟨Z3382,(R Z6759 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4916 u84 84),(R Z7632 u52 52),(R (R Z675 u30 30) u46 46)⟩,⟨Z1788,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z6081,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6885,Z3596,Z3596⟩⟩,⟨⟨Z938,Z5037,Z938,Z938⟩,⟨(R (R Z1949 u34 34) u46 46),Z5526,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u62 Z2792 62),(R Z6324 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,(R Z7048 u75 75),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7097 u28 28),(R u65 Z21 65)⟩,⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6394 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,Z4224,(R Z7308 u85 85),Z271⟩,⟨Z1358,(R (R Z5174 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2223 107),(R Z5728 u117 117),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3198 126),Z6672,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4524,(R Z7507 u85 85),(R u76 Z467 76)⟩,⟨Z1639,(R Z5315 u90 90),Z1639,Z1639⟩,⟨(R (R (R Z2426 u15 15) u43 43) u63 63),(R Z5961 u75 75),(R (R (R Z2426 u15 15) u43 43) u63 63),(R (R (R Z2426 u15 15) u43 43) u63 63)⟩,⟨Z3446,(R Z6792 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z774,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7756 u28 28),Z774⟩,⟨(R u98 Z1847 98),(R (R Z5442 u63 63) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2642,Z6156,Z2642,Z2642⟩,⟨Z3672,(R (R Z6915 u52 52) u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3958 u117 117),Z7158,(R u1 Z37 1)⟩,⟨(R (R Z1126 u85 85) u88 88),(R Z5091 u84 84),(R (R Z1126 u85 85) u88 88),(R (R Z1126 u85 85) u88 88)⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4290 u90 90),(R Z7368 u52 52),(R u71 Z318 71)⟩,⟨(R u76 Z1430 76),Z5209,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5764 u117 117),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6713,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z4660 u117 117),(R Z7562 u52 52),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5342 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6002,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,(R (R Z6819 u28 28) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),Z4972,(R Z7792 u52 52),(R u65 Z847 65)⟩,⟨Z1863,(R Z5469 u117 117),Z1863,Z1863⟩,⟨Z2665,(R Z6218 u75 75),Z2665,Z2665⟩,⟨Z3729,Z6954,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4095,(R (R Z7203 u75 75) u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5113 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z5639 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4344,(R (R Z7427 u80 80) u85 85),(R u7 Z335 7)⟩,⟨(R u126 Z1530 126),(R (R Z5246 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2287 76),(R (R Z5822 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,Z6739,Z3351,Z3351⟩⟩,⟨⟨Z635,(R (R Z4732 u63 63) u127 127),(R Z7603 u52 52),Z635⟩,⟨(R u98 Z1756 98),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3564,Z6865,Z3564,Z3564⟩⟩,⟨⟨Z909,(R (R Z5001 u63 63) u127 127),(R Z7844 u52 52),Z909⟩,⟨Z1902,Z5509,Z1902,Z1902⟩,⟨Z2741,Z6280,Z2741,Z2741⟩,⟨Z3764,Z7004,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4162 u84 84),(R Z7260 u75 75),Z194⟩,⟨(R u57 Z1248 57),(R Z5138 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z5686 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3115,Z6600,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u63 63) u127 127),(R Z7479 u80 80),(R u1 Z392 1)⟩,⟨Z1580,(R (R Z5276 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2346,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2346,Z2346⟩,⟨Z3388,Z6766,Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4921 u90 90),(R Z7659 u85 85),Z683⟩,⟨(R u107 Z1793 107),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2581 u34 34) u52 52),Z6086,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3613,(R Z6889 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z954,(R Z5043 u117 117),Z954,Z954⟩,⟨(R u98 Z1955 98),(R Z5538 u117 117),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6340 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3823,Z7055,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38988 ok38988)
