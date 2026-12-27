import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85767678558219) (lf 90117) (lf 90117)) (node (lf 7046750245) (lf 17046683732) (lf 7046750245) (lf 7046750245)) (node (lf 121509793849541) (lf 14496858148) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657384043480219696) (lf 1071975472529522768) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6346382602072256233604) (lf 112159514984524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 981894675970048072) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930377) (lf 7453160222693544607756) (lf 136904298930377) (lf 136904298930377)) (lf 1941725)) (node (node (lf 1237015) (lf 109956934729752) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 14899126366) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709890961617) (lf 6272613642368306118676) (lf 123709890961617) (lf 123709890961617)) (lf 3522857)) (node (node (lf 6375596055) (lf 8043645201829859950636) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 93467883945996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032805) (lf 972870988738150432) (lf 8121032805) (lf 8121032805)) (lf 3375461))) (node (node (node (lf 1597587) (lf 12483387450) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 15435874404) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 96768432144426) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 1433739) (lf 119853479051275) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 1117004865827668044) (lf 1466515) (lf 1466515)) (node (lf 121510733373595) (lf 828752500785184780) (lf 121510733373595) (lf 121510733373595)) (lf 1153061708850118846)) (node (node (lf 102814874558611) (lf 1144037459110920216) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 1103496267847827476) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 1044936278552674324) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 53328528777233) (lf 9150566939844758159404) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035937878814244998) (lf 107762072190996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960203) (lf 8560054952304818077732) (lf 16040960203) (lf 16040960203)) (lf 3482023))) (node (node (node (lf 882795696851353733) (lf 1106020) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103915728511141) (lf 1008908577824047162) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223437) (lf 1769656) (lf 6510223437) (lf 6510223437)) (lf 8523800663)) (node (node (lf 10805715085) (lf 85767544340504) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974287270054) (lf 139646433263702) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826911) (lf 8560054939110678544396) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 1279039888305635348) (lf 10469802012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557171361) (lf 936836691275677728) (lf 106115557171361) (lf 106115557171361)) (node (lf 65427854647335) (lf 1044936278686892054) (lf 65427854647335) (lf 65427854647335)) (lf 3342667)) (node (node (lf 1008911880453062800) (lf 112163071557696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107132035269) (lf 111060741341206) (lf 128107132035269) (lf 128107132035269)) (node (lf 892973) (lf 909828291207708714) (lf 892973) (lf 892973)) (lf 3416479))) (node (node (node (lf 1663115) (lf 102263910334522) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150566950839874437184) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 122059079008326) (lf 5839167571) (lf 5839167571)) (lf 136904835801273)) (node (node (lf 10403111059) (lf 688152) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 16442900502) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 8191246158425383026700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277079)) (node (node (lf 103914386137229) (lf 8486511165991677591580) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 1103509465208782916) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7453277323980437848090) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)) (node (node (lf 15235113123) (lf 136352864600136) (lf 15235113123) (lf 15235113123)) (node (lf 14698520779) (lf 96767761055776) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 999913478834339920) (lf 17114718383) (lf 17114718383)) (lf 1138712)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 162734700625958) (lf 15435874390) (lf 162734700625958) (lf 162734700625958)) (node (lf 114912724033677) (lf 93469628776486) (lf 114912724033677) (lf 114912724033677)) (lf 974947)) (node (node (lf 7527046286980775231620) (lf 9060401236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401425) (lf 1117002666804428872) (lf 401425) (lf 401425)) (node (lf 16644776136) (lf 828747003226963980) (lf 16644776136) (lf 16644776136)) (lf 2089087)) (node (node (lf 86871553228934) (lf 112155823800344) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117051) (lf 1103472078054785036) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709622460577) (lf 7674566191972782178324) (lf 123709622460577) (lf 123709622460577)) (lf 3309867)) (node (node (lf 14966595743) (lf 9150449846254446313516) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 111060070252556) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 891813892027105312) (lf 7047258185) (lf 7047258185)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 13422362631) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 139653412798566) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 12349472816) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 1695879) (lf 1117015862219309152) (lf 1695879) (lf 1695879)) (node (lf 12416606375) (lf 1035940071327170636) (lf 12416606375) (lf 12416606375)) (node (lf 120410684874907) (lf 6272640659568023879692) (lf 120410684874907) (lf 120410684874907)) (lf 17249067257)) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 1103509461987557396) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 972886381095862292) (lf 59930162274341) (lf 59930162274341)) (lf 3473729)) (node (node (lf 87046200935750735069642768) (lf 105565599039546) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453701) (lf 14496727060) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 8560081973902582349860) (lf 16040878283) (lf 16040878283)) (lf 3252619))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 8265042170506912530496) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 108864402407486) (lf 123709085573325) (lf 123709085573325)) (lf 2040055)) (node (node (lf 14027071633) (lf 864785690750451736) (lf 14027071633) (lf 14027071633)) (node (lf 1107989973884518550) (lf 1035947767908565082) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451415) (lf 972874285930905612) (lf 69825364451415) (lf 69825364451415)) (lf 3326221)) (node (node (lf 88521223397517) (lf 7379562406379015110684) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695649) (lf 1103478676735262756) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643271) (lf 7010483408616565243930) (lf 128108608643271) (lf 128108608643271)) (lf 3490125)) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819716) (lf 127553416003606) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941709) (lf 909828291610361904) (lf 1941709) (lf 1941709)) (lf 3539325))) (node (node (node (lf 81000833945388945089052676) (lf 918839882200645643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 9372062987713613070400) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 127556905664586) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 14161240211) (lf 819224) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 16443031590) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144036915530023070) (lf 8191264172823892541452) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1103509465611436106) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 1044936278955327514) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473755)) (node (node (lf 11544076450) (lf 119860458373196) (lf 11544076450) (lf 11544076450)) (node (lf 1679437) (lf 114359947362336) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 1071978769453793374) (lf 7449976937) (lf 7449976937)) (lf 5637341195)))) (node (node (node (node (lf 1138823) (lf 918828891312324652) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 14630551642) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8117504253868195217548) (lf 107763280150566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007699)) (node (node (lf 385035) (lf 119852807929867) (lf 385035) (lf 385035)) (node (lf 105564995961004) (lf 9150566955237920948296) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 972862191302819852) (lf 52232909840411) (lf 52232909840411)) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 123151745450008) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 999876090942701580) (lf 140200686117039) (lf 140200686117039)) (node (lf 9445746397716005191840) (lf 8560027921910960783380) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522861)) (node (node (lf 12819095703) (lf 8265042159511796252716) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 82473304375316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1071957877122252832) (lf 136904835915977) (lf 136904835915977)) (lf 3424615))) (node (node (node (lf 4630683653) (lf 688139) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 8486403096093294919738) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 114361021104176) (lf 13893198023) (lf 13893198023)) (lf 958565)) (node (node (lf 7600842271574581133446) (lf 139646433263627) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577454265) (lf 1035947767908483156) (lf 16577454265) (lf 16577454265)) (node (lf 990912328639266970) (lf 8781397853597086302220) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249018049)) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 936831193717538838) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076771388835266596) (lf 8560226080294565445652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 123705863938193) (lf 12482953274) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477237857751474246) (lf 84672461881366) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 130857723248842) (lf 1071957877390688292) (lf 130857723248842) (lf 130857723248842)) (lf 3449251))) (node (node (node (lf 1138699) (lf 16644137080) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 105558888316992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 111063828348996) (lf 123709085556881) (lf 123709085556881)) (lf 2039929)) (node (node (lf 1812111379) (lf 94563771711512) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 1144037459110953056) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 936849886958714892) (lf 123710025195727) (lf 123710025195727)) (lf 3260687)) (node (node (lf 103914386186389) (lf 900805693153017884) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 1103512761596231716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777063) (lf 6272640667264605274138) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 11208532131) (lf 139650862661696) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766045380) (lf 12349292570) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 8523735143) (lf 972891880533131312) (lf 8523735143) (lf 8523735143)) (lf 3441023))) (node (node (node (lf 112709673787525) (lf 105559827677195) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 918844281857867848) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304852) (lf 130855843250256) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 208915397509228)) (node (node (lf 10182728842672787832836) (lf 900825483422728216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107357) (lf 1507451) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818464) (lf 8781695091172493295628) (lf 193520556818464) (lf 193520556818464)) (lf 3473693)) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 130856380227694) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 7674755346455666966554) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 11544076420) (lf 136353133035596) (lf 11544076420) (lf 11544076420)) (node (lf 59928820162629) (lf 91270471270436) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 8191291225207982391364) (lf 7449747505) (lf 7449747505)) (lf 136348502523928)))) (node (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 15033204832) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 14496874534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023669)) (node (node (lf 1302673) (lf 136348502523990) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 1035937872303915080) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696388194831515674) (lf 828750301761896460) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140204310388959)) (node (node (lf 85232590957989897410068490) (lf 139646433148952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325179) (lf 101165002874900) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 8560081965106489327636) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 1318945) (lf 981879282807242796) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 91269397528596) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093896) (lf 1044953871544025120) (lf 136355080093896) (lf 136355080093896)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 14630469643) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 102261292957754) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 13154844740) (lf 16040714439) (lf 16040714439)) (lf 8523817079)) (node (node (lf 5435957261) (lf 1144050654123114616) (lf 5435957261) (lf 5435957261)) (node (lf 12819259559) (lf 119853479051350) (lf 12819259559) (lf 12819259559)) (node (lf 14832853149) (lf 7453250294686092181516) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 18143888236565) (lf 10469670940) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 1103509462390210586) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 5903651740395191353366) (lf 61029942616103) (lf 61029942616103)) (lf 3408201)) (node (node (lf 1008894837821505680) (lf 126456320278586) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311039013063) (lf 96767089967126) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857051963562) (lf 999917875672891430) (lf 130857051963562) (lf 130857051963562)) (lf 3187075))) (node (node (node (lf 614411) (lf 918836583665713163) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 981890277923536960) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 127556503011396) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 206716307144808)) (node (node (lf 10134659219) (lf 12482723864) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 16442818572) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862815) (lf 8191210129628363997196) (lf 140202833862815) (lf 140202833862815)) (lf 3227925)) (node (node (lf 88521223348365) (lf 918820092602056732) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 16443441336) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305676349792728727578) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 11476983971) (lf 119860189937736) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 114359544709146) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 909834889216999492) (lf 17114718439) (lf 17114718439)) (lf 9059893259))) (node (node (node (lf 95118293049477) (lf 112155958018059) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1008916274136907848) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 828743704692031500) (lf 52232641372183) (lf 52232641372183)) (lf 2105533)) (node (node (lf 10470203538) (lf 981890277923356696) (lf 10470203538) (lf 10470203538)) (node (lf 864795044787617948) (lf 16443326538) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025212113) (lf 828747003763834900) (lf 123710025212113) (lf 123710025212113)) (lf 3244321)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 84671790792716) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047274597) (lf 8781587012478017601562) (lf 7047274597) (lf 7047274597)) (lf 3440993)) (node (node (lf 15503515811) (lf 15033172052) (lf 15503515811) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 104464611000356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657385143260479568) (lf 972891882009526342) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 10470121500))))) (node (node (node (node (node (lf 548883) (lf 85768618082315) (lf 548883) (lf 548883)) (node (lf 7046832167) (lf 14630469718) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871749) (lf 122056797306916) (lf 130305886871749) (lf 130305886871749)) (node (lf 958547) (lf 1071984269159415912) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 1117004865827602443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401453) (lf 1008916274136924232) (lf 401453) (lf 401453)) (node (lf 136354476007624) (lf 8191029985643268849676) (lf 136354476007624) (lf 136354476007624)) (lf 1941693)) (node (node (lf 10256524826167014998022) (lf 109957874253848) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575611) (lf 16443490398) (lf 12953575611) (lf 12953575611)) (node (lf 123709890961569) (lf 6493974571253223391252) (lf 123709890961569) (lf 123709890961569)) (lf 3162411)) (node (node (lf 10805829787) (lf 8265006130714777223212) (lf 10805829787) (lf 10805829787)) (node (lf 109964384813188) (lf 96766418878476) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047258185) (lf 828759099197227040) (lf 7047258185) (lf 7047258185)) (lf 3391845))) (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 16643981412) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 12349423658) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8265123241897275113548) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 7453223273088327909388) (lf 122610245066955) (lf 122610245066955)) (lf 1153061708849987774)) (node (node (lf 120407060603027) (lf 126450683117592) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588751483038) (lf 134704671129620) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859779) (lf 1071957876316946452) (lf 1859779) (lf 1859779)) (lf 3375425)) (node (node (lf 53330676293661) (lf 1008900881242652716) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 108861583835156) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040960171) (lf 828759099465662500) (lf 16040960171) (lf 16040960171)) (lf 3506545))) (node (node (node (lf 1105927) (lf 819211) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 7527172407557188288576) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 14899675230) (lf 6510223433) (lf 6510223433)) (lf 7986798679)) (node (node (lf 11879456909) (lf 85767678558232) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270038) (lf 1144050653250650198) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332690034775) (lf 8781415867995595816972) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 1279039888305635340) (lf 126454307012636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557105825) (lf 936836691678330912) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 1044953870872936470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437)) (node (node (lf 1335331) (lf 12885590080) (lf 1335331) (lf 1335331)) (node (lf 128107668906181) (lf 114359276273686) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 936849888971980842) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 1155085) (lf 1035930178205564986) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8486511185782886891584) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 127556637229126) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812360920)) (node (node (lf 12013723795) (lf 704536) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 16442933274) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144037465621479582) (lf 8560181039900245147660) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3424537)) (node (node (lf 121506572181645) (lf 9372062967922403770396) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 936857581996605510) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7674638252865355120666) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 12349341728) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452495) (lf 1044949475108126800) (lf 140203773452495) (lf 140203773452495)) (lf 105562176487448)))) (node (node (node (node (lf 1204357) (lf 837764098019508268) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 16643981398) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 96768163708966) (lf 130306155323533) (lf 130306155323533)) (lf 974931)) (node (node (lf 139275) (lf 5772050443) (lf 139275) (lf 139275)) (node (lf 106114751783085) (lf 8265123239698251857992) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007624) (lf 7010456379322219577356) (lf 136354476007624) (lf 136354476007624)) (lf 69826438225983)) (node (node (lf 18143619768341) (lf 112156897542168) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 1103475376589717516) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441441) (lf 972865490374623252) (lf 141302345441441) (lf 141302345441441)) (lf 3391789)) (node (node (lf 10671579287) (lf 9371810775139363586092) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 114358605185036) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121032777) (lf 909828290536620064) (lf 8121032777) (lf 8121032777)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 13422878792) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 139654620758136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 104465416306736) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 1433759) (lf 1144037459110920203) (lf 1433759) (lf 1433759)) (node (lf 12416606359) (lf 1117004865827799116) (lf 12416606359) (lf 12416606359)) (node (lf 999920078253867210) (lf 7305658327697637818380) (lf 999920078253867210) (lf 999920078253867210)) (lf 17249067233)) (node (node (lf 120409073868947) (lf 7084324429206577840156) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1044916485665652756) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280644) (lf 8191246162823429537812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506497)) (node (node (lf 106113677910173) (lf 109963645616186) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 122055723565076) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878251) (lf 882806693040783396) (lf 16040878251) (lf 16040878251)) (lf 3375481))) (node (node (node (lf 1237127) (lf 15436177510) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 900825485301841984) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 14497071166) (lf 123709085573321) (lf 123709085573321)) (lf 17114783975)) (node (node (lf 14027202705) (lf 900814488306286616) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 1117012562409193562) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 8560081960708442816524) (lf 69825364451407) (lf 69825364451407)) (lf 3162383)) (node (node (lf 103914654638235) (lf 864776896133988380) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197630113) (lf 792723702625468452) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643239) (lf 7674566195271317061658) (lf 128108608643239) (lf 128108608643239)) (lf 3178833)) (node (node (lf 3422871587) (lf 12885721152) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476249747652) (lf 87971265249306) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941677) (lf 936849889374634032) (lf 1941677) (lf 1941677)) (lf 3359103))) (node (node (node (lf 81000834017446539126980612) (lf 105558888153099) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 918844280784126024) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 14497218640) (lf 14698569875) (lf 14698569875)) (lf 1007707)) (node (node (lf 7748434236364146507923) (lf 15435874328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 16443064362) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 8560199054298754662412) (lf 1843297) (lf 1843297)) (lf 3293467)) (node (node (lf 8117414157133615939724) (lf 112161729380396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 118761215451216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 7674701303260138422298) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490139)) (node (node (lf 94569074278532) (lf 123158993305676) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 14496825376) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976913) (lf 1044953873557291070) (lf 7449976913) (lf 7449976913)) (lf 9060401176)))) (node (node (node (node (lf 1204359) (lf 1008900880973791243) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 126458467762266) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 108862791794726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 123151745466379) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 1008916274405441608) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844703002698) (lf 8191048000041778364428) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 14093884496544365527102)) (node (node (lf 50031738724379) (lf 6711574552) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117023) (lf 1103469879568367636) (lf 140200686117023) (lf 140200686117023)) (node (lf 9445746397716005126304) (lf 828759098391920660) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359035)) (node (node (lf 14966579351) (lf 900814490185564204) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 84672327663636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 7674701306558673305632) (lf 136355080093896) (lf 136355080093896)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 1138772) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 9150485882748046737466) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 14496956464) (lf 14966972619) (lf 14966972619)) (lf 958549)) (node (node (lf 1187857) (lf 139647305891940) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 126450683117652) (lf 12416508055) (lf 12416508055)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (lf 17248821441)) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421873) (lf 765696606900404250) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304034852) (lf 8781587009179482718228) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211591)) (node (node (lf 123708011454621) (lf 119859250413626) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857751474244) (lf 87970996813846) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 130857723248810) (lf 8560172045895129923620) (lf 130857723248810) (lf 130857723248810)) (lf 3473785))) (node (node (node (lf 106507) (lf 17046757502) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 981890277923520576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 114362363281476) (lf 123709085524113) (lf 123709085524113)) (lf 1693419988264583272)) (node (node (lf 1812127763) (lf 1008900880973791256) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 9371981940512506298464) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862875) (lf 1071957875780075532) (lf 140202833862875) (lf 140202833862875)) (lf 3293455)) (node (node (lf 121506572230805) (lf 8265042150715703230492) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602263833815416992) (lf 1103478677137915946) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805324288199) (lf 7453232287984164061210) (lf 135805324288199) (lf 135805324288199)) (lf 3473749)) (node (node (lf 11476967587) (lf 112163608428616) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 107762474844186) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1044953872617766960) (lf 8523735119) (lf 8523735119)) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 105562445217856) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 8486421118188385828936) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 14899937374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105589)) (node (node (lf 83418980732527781374738436) (lf 918839882200645656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559213) (lf 16443228222) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 5903633724897170210836) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490077)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1103509466953613406) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 972888580521803802) (lf 7047274597) (lf 7047274597)) (lf 3342687)) (node (node (lf 1368103) (lf 139651667968076) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 93469494558756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 8560226106682844512324) (lf 7315726417) (lf 7315726417)) (lf 139647037456408)))) (node (node (node (node (lf 1335435) (lf 1144008872681259052) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 126458870415456) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 122056931524646) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 1433745) (lf 139647037456470) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1117002666804543560) (lf 1466419) (lf 1466419)) (node (lf 122610379350227) (lf 7453205258689818394636) (lf 122610379350227) (lf 122610379350227)) (lf 140204310388927)) (node (node (lf 87421711769747) (lf 1008926169741606936) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866543) (lf 1103486372243030036) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913040483) (lf 882806691967041556) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 53328528793629) (lf 1116987273641623596) (lf 53328528793629) (lf 53328528793629)) (node (lf 127007486189767) (lf 96766955749396) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093896) (lf 828753601907441700) (lf 136355080093896) (lf 136355080093896)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 1144016568389894202) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 13289062470) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 3288604689) (lf 774704900767711256) (lf 3288604689) (lf 3288604689)) (node (lf 12819259543) (lf 1117012562409111638) (lf 12819259543) (lf 12819259543)) (node (lf 15101305037) (lf 7674611223571009454092) (lf 15101305037) (lf 15101305037)) (lf 3482023)) (node (node (lf 18143888236557) (lf 10469687324) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 792721503602212896) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 7010456384819777716246) (lf 57731273252903) (lf 57731273252903)) (lf 3457353)) (node (node (lf 1008911880453079196) (lf 136351925076026) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128107132035271) (lf 12349259798) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 828759099868315690) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1155211) (lf 102260353220619) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1116998268757917760) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 111063962566726) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141303956185305)) (node (node (lf 10403094675) (lf 12885426200) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 9933070356) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699612367) (lf 7453367388276404027404) (lf 140202699612367) (lf 140202699612367)) (lf 3162391)) (node (node (lf 103914654638229) (lf 85768618557468) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 134705745166440) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7453250302382673575962) (lf 131407143526567) (lf 131407143526567)) (lf 3408215)) (node (node (lf 12013854883) (lf 123158724870216) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 127553684439066) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 936856486981271620) (lf 16040911055) (lf 16040911055)) (lf 9060401163))) (node (node (node (lf 112710479093893) (lf 981896874993221643) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 109957874352200) (lf 16040583343) (lf 16040583343)) (node (lf 65426780905495) (lf 972858892767887372) (lf 65426780905495) (lf 65426780905495)) (lf 2007277)) (node (node (lf 10000416900) (lf 1035933474257109016) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 16443375696) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 972862191839690772) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 4228112411) (lf 139649520484396) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 87970325725196) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032807) (lf 1044953871141371930) (lf 8121032807) (lf 8121032807)) (lf 3490145)) (node (node (lf 15503581351) (lf 819284) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 108862657576996) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260479536) (lf 1044953874094161990) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 837755296490422283))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543830572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 15033172054) (lf 7046832165) (lf 7046832165)) (node (lf 112713566560397) (lf 127554355527716) (lf 112713566560397) (lf 112713566560397)) (lf 958515)) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 109957874368584) (lf 4362477613) (lf 4362477613)) (node (lf 15034163400) (lf 8781325796003048243212) (lf 15034163400) (lf 15034163400)) (lf 1810621)) (node (node (lf 10256777031044682629126) (lf 1035937872303685656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405487) (lf 16443572328) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709890896033) (lf 828750302298767380) (lf 123709890896033) (lf 123709890896033)) (lf 3195179)) (node (node (lf 10805829783) (lf 864785693166534700) (lf 10805829783) (lf 10805829783)) (node (lf 112163408068740) (lf 12349177868) (lf 112163408068740) (lf 112163408068740)) (node (lf 860261) (lf 8560081971703559094304) (lf 860261) (lf 860261)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 17046683748) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 108863060230186) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1302663) (lf 1144034160575987723) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1008918473428697164) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 972867688861040652) (lf 122610245066907) (lf 122610245066907)) (lf 1153061708313116862)) (node (node (lf 120409073885339) (lf 136347495727128) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 118757188919316) (lf 1581121) (lf 1581121)) (node (lf 1859747) (lf 972881983049285652) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 111060607123476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906660523) (lf 972874287541518372) (lf 15906660523) (lf 15906660523)) (lf 3539313))) (node (node (node (lf 188423) (lf 1138788) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 900825484228100160) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 15570763880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114800375)) (node (node (lf 14026940557) (lf 1035913683047514136) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675349635222) (lf 1008926170010091610) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701915) (lf 828759097855049740) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 1279038238836817932) (lf 136349911810076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288670369) (lf 1044923082735419424) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 6272613645666841002010) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)) (node (node (lf 2617548835) (lf 12885606464) (lf 2617548835) (lf 2617548835)) (node (lf 128107668971721) (lf 14496743446) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693613) (lf 999900283755282474) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 1116994971498381370) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1035933474257403968) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 130855172161606) (lf 6107619411) (lf 6107619411)) (lf 9445854497302812360888)) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 16442982432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161129118) (lf 8781541968785162420236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 102266124582956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 118760544362566) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 909828290133966874) (lf 135805189808295) (lf 135805189808295)) (lf 3391835)) (node (node (lf 6778363941) (lf 13690896460) (lf 6778363941) (lf 6778363941)) (node (lf 14698504387) (lf 107762877497376) (lf 14698504387) (lf 14698504387)) (node (lf 140203773452463) (lf 127557845844072) (lf 140203773452463) (lf 140203773452463)) (lf 105557411430411)))) (node (node (node (node (lf 1335429) (lf 864785690750451723) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 17046683734) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 12349390886) (lf 130305886822541) (lf 130305886822541)) (lf 974899)) (node (node (lf 90119) (lf 119852807913483) (lf 90119) (lf 90119)) (node (lf 106114751766673) (lf 981894676641169480) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007624) (lf 7453178237092054122508) (lf 136354476007624) (lf 136354476007624)) (lf 14093884496544902529118)) (node (node (lf 1261025489527685140) (lf 1035940071326973976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953575583) (lf 1103478675124649996) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 8560009907512451268628) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440941)) (node (node (lf 12819095707) (lf 7527172396562072010796) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 14496661516) (lf 56630687899719) (lf 56630687899719)) (node (lf 991337) (lf 999900283084193824) (lf 991337) (lf 991337)) (lf 3359079))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 7527172404258653405242) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966989007) (lf 108863462883376) (lf 14966989007) (lf 14966989007)) (lf 1108019663920054450)) (node (node (lf 1695903) (lf 136348502524004) (lf 1695903) (lf 1695903)) (node (lf 12819308711) (lf 9150621000632472748108) (lf 12819308711) (lf 12819308711)) (node (lf 999920078253867162) (lf 7453232280287582666764) (lf 999920078253867162) (lf 999920078253867162)) (lf 17249067201)) (node (node (lf 6862900449933387776138) (lf 8264916049926136627228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 1103512760522489876) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076773038304280612) (lf 972888580119150612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 123705863954589) (lf 112162668904506) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 127553281785876) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040681643) (lf 891813892295540772) (lf 16040681643) (lf 16040681643)) (lf 3408249))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 918839883811356736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 127556100358206) (lf 123709085556937) (lf 123709085556937)) (lf 2089207)) (node (node (lf 936845490254913676) (lf 918828887084204056) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16644571321) (lf 1144034160576069722) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 882806691430170636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211535)) (node (node (lf 121506840682651) (lf 8486367050803601473564) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595545776) (lf 1103486373316771876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726957799) (lf 972865490777276442) (lf 135805726957799) (lf 135805726957799)) (lf 3375445)) (node (node (lf 6644097059) (lf 126456722931776) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874296258756) (lf 91269800181786) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906480301) (lf 999900284157935664) (lf 15906480301) (lf 15906480301)) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 981890277923356683) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 918844280918343752) (lf 12819243183) (lf 12819243183)) (node (lf 119860928987282) (lf 122059750096976) (lf 119860928987282) (lf 119860928987282)) (lf 1007675)) (node (node (lf 1220629) (lf 16643981336) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 16443113520) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 8781559983183671934988) (lf 53332689952801) (lf 53332689952801)) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 11543412780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 134705745428584) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 8560172040397571784730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211615)) (node (node (lf 11074289796) (lf 13691027532) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921869) (lf 122056528871456) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 972886384317087812) (lf 7449944145) (lf 7449944145)) (lf 123154362794008)))) (node (node (node (node (lf 1335431) (lf 94564711235595) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 111061815083046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987)) (node (node (lf 1187979) (lf 9060515926) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 8486511190180933402696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002650) (lf 8781343810401557757964) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 141304358887647)) (node (node (lf 85231410240267290920763402) (lf 119852807929880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 1103472078591655956) (lf 12819325103) (lf 12819325103)) (node (lf 9445746397715736690848) (lf 7674638249566820237332) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391803)) (node (node (lf 14966841503) (lf 918828888695078956) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 87970862596116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16644907238) (lf 972881983854592032) (lf 16644907238) (lf 16644907238)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 1106006) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 918836585276473402) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 127555160834096) (lf 16040714443) (lf 16040714443)) (lf 2040053)) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 16577405095) (lf 136347495727188) (lf 16577405095) (lf 16577405095)) (node (lf 15101305051) (lf 7010528436916257636364) (lf 15101305051) (lf 15101305051)) (lf 1157564758855778496)) (node (node (lf 8043618172539877081226) (lf 109961632350236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421857) (lf 909811794976522266) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 999917874464931860) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 123708011454609) (lf 123157785346106) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614661) (lf 90170020102166) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723052202) (lf 8560226089090658467876) (lf 130857723052202) (lf 130857723052202)) (lf 3506553))) (node (node (node (lf 221195) (lf 17046683659) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 1035933474257272896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322191048) (lf 14497120324) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693419988264583272)) (node (node (lf 3422740499) (lf 94564711235608) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 9372063005305799114848) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 7305766414088694906892) (lf 123710025195679) (lf 123710025195679)) (lf 3326223)) (node (node (lf 103914386186381) (lf 900805694092541980) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 101166881923120) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 6494019610548032061466) (lf 135805324288167) (lf 135805324288167)) (lf 3490133)) (node (node (lf 12013838499) (lf 13422461000) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 108861986488346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735087) (lf 1071975470382039088) (lf 8523735087) (lf 8523735087)) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 1035933476740448320) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 9150503904843137646664) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685190164) (lf 15571026024) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 2105581)) (node (node (lf 85771907383428) (lf 105558753935384) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 16443277380) (lf 12953559197) (lf 12953559197)) (node (lf 193520556703776) (lf 7305586274501646270484) (lf 193520556703776) (lf 193520556703776)) (lf 3522845)) (node (node (lf 4228128799) (lf 11543543852) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 81373255860236) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 8560199061995336056858) (lf 66527500755045) (lf 66527500755045)) (lf 3375457)) (node (node (lf 10847144907794593103878) (lf 704596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531386436) (lf 96768029491236) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315529777) (lf 999917877686157380) (lf 7315529777) (lf 7315529777)) (lf 10470088732)))) (node (node (node (node (lf 1597579) (lf 12483354682) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 136354475212896) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 127554489745446) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 1695889) (lf 139646433148939) (lf 1695889) (lf 1695889)) (node (lf 1532083) (lf 9150620998433449492552) (lf 1532083) (lf 1532083)) (node (lf 122610379350171) (lf 7674566187574735667212) (lf 122610379350171) (lf 122610379350171)) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 1144034160575987736) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866527) (lf 909808496441638932) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 891813891221798932) (lf 1892579) (lf 1892579)) (lf 3277119)) (node (node (lf 35736342732825) (lf 1144008871808516140) (lf 35736342732825) (lf 35736342732825)) (node (lf 927851487757353094) (lf 12349243412) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16644907208) (lf 828755800930730020) (lf 16644907208) (lf 16644907208)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 102261292974138) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 13557497930) (lf 1712209) (lf 1712209)) (lf 8121147479)) (node (node (lf 5436088337) (lf 10469212184) (lf 5436088337) (lf 5436088337)) (node (lf 12819161239) (lf 123152013983830) (lf 12819161239) (lf 12819161239)) (node (lf 15101304989) (lf 972870987395973132) (lf 15101304989) (lf 15101304989)) (lf 3514795)) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 101165808181280) (lf 141300197744817) (lf 141300197744817)) (node (lf 56631493189671) (lf 7010483406417541988374) (lf 56631493189671) (lf 56631493189671)) (lf 3195211)) (node (node (lf 8265006124671624773776) (lf 139650460008506) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906183) (lf 107762206408726) (lf 128107668906183) (lf 128107668906183)) (node (lf 893029) (lf 972874287944171562) (lf 893029) (lf 893029)) (lf 3375485))) (node (node (node (lf 1269899) (lf 981886979388424203) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 981890278594658368) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 114362497499206) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141303956185273)) (node (node (lf 12013707411) (lf 13422362648) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 16442884116) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612319) (lf 8191237151226128269324) (lf 140202699612319) (lf 140202699612319)) (lf 3211543)) (node (node (lf 103914654638221) (lf 1116978477548617756) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 118760007491646) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 7674611231267590848538) (lf 127008828350631) (lf 127008828350631)) (lf 3424599)) (node (node (lf 15235080355) (lf 13422592072) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 90170691190816) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 999907981276201030) (lf 16040911023) (lf 16040911023)) (lf 94560952975371))) (node (node (node (lf 112711552835717) (lf 1008918473160097803) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1035937872303784008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672326) (lf 6272568601973985820684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2007261)) (node (node (lf 85771907383428) (lf 918844280247222296) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956091) (lf 2007256) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179297) (lf 6051252713483388846100) (lf 123710025179297) (lf 123710025179297)) (lf 3326247)) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 112163609419970) (lf 90169349013516) (lf 112163609419970) (lf 112163609419970)) (node (lf 7047274569) (lf 8191093047033168429088) (lf 7047274569) (lf 7047274569)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 15435874388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 111061680865316) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657385143260282928) (lf 999917878491463760) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 864776894657298443))))) (node (node (node (node (node (lf 1106053) (lf 11543085067) (lf 1106053) (lf 1106053)) (node (lf 1333122667527847972) (lf 819286) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130306155323589) (lf 130852890460196) (lf 130306155323589) (lf 130306155323589)) (lf 1007735)) (node (node (lf 7527046286980976582794) (lf 1144026463994478603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532529) (lf 1035937872303800392) (lf 532529) (lf 532529)) (node (lf 16644833497) (lf 6272586616372495335436) (lf 16644833497) (lf 16644833497)) (lf 1153055660864929980)) (node (node (lf 10671546515) (lf 1144024264971190296) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 16443621486) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441489) (lf 7010483405318030360596) (lf 141302345441489) (lf 141302345441489)) (lf 3260715)) (node (node (lf 12819112095) (lf 8486367059599694495788) (lf 12819112095) (lf 12819112095)) (node (lf 112163609419908) (lf 108861046964236) (lf 112163609419908) (lf 112163609419908)) (node (lf 8121032805) (lf 882806692772347936) (lf 8121032805) (lf 8121032805)) (lf 3457381))) (node (node (node (lf 1089541) (lf 12886040640) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 136354877866086) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 14496907306) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 1433735) (lf 123152013983755) (lf 1433735) (lf 1433735)) (node (lf 12819308723) (lf 9150593979034708475980) (lf 12819308723) (lf 12819308723)) (node (lf 122610245001371) (lf 8560027917512914272268) (lf 122610245001371) (lf 122610245001371)) (lf 1148553160883421374)) (node (node (lf 120407194820755) (lf 1144040757645852696) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 1103503964429336596) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 7674737328758622568468) (lf 57731139018789) (lf 57731139018789)) (lf 3440961)) (node (node (lf 87045020344130017658339344) (lf 1116987273641754668) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 114359142055956) (lf 1646665) (lf 1646665)) (node (lf 15906463915) (lf 8191147092427720228900) (lf 15906463915) (lf 15906463915)) (lf 3359091))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 900825484362317888) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 15973417070) (lf 114912858317001) (lf 114912858317001)) (lf 16712130791)) (node (node (lf 11879587985) (lf 11543085080) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287171734) (lf 9150593986731289870426) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701911) (lf 7453277316283856453644) (lf 69825498701911) (lf 69825498701911)) (lf 3293453)) (node (node (lf 88521223397525) (lf 139648446742556) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197695665) (lf 1103475378200330276) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 828750302701420570) (lf 131407277777123) (lf 131407277777123)) (lf 3457357)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443769540) (lf 122055857782806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 1044953872215113770) (lf 7315497005) (lf 7315497005)) (lf 3506557))) (node (node (node (lf 80999653353768227677749252) (lf 1144016568389681163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1144019866924908608) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 114362765934666) (lf 5839151123) (lf 5839151123)) (lf 9445854497302812229816)) (node (node (lf 12013756563) (lf 15033171992) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 16443015204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1144037465621381278) (lf 972888579582279692) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 105564659515436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 936859781019861066) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 936849887898239002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440987)) (node (node (lf 94569074278532) (lf 13690912844) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 108862389141536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144045712428351662) (lf 1044957171689521246) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 109960223064088)))) (node (node (node (node (lf 1597573) (lf 864785695783780396) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 123159932829786) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 104464745218086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007715)) (node (node (lf 253963) (lf 136348770959444) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 8486484168583169130568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 7674539165976971395084) (lf 1794139) (lf 1794139)) (lf 14093884496544902529086)) (node (node (lf 153933775577108) (lf 1144026463994478616) (lf 153933775577108) (lf 153933775577108)) (node (lf 17114341567) (lf 792710508485935116) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 828752501322055700) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457325)) (node (node (lf 14966579355) (lf 900814489246040108) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 127552744914956) (lf 56630687883331) (lf 56630687883331)) (node (lf 860233) (lf 1044936279357980704) (lf 860233) (lf 860233)) (lf 3408231))) (node (node (node (lf 2483200005) (lf 1106004) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 900822185827434554) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040730831) (lf 111062486171696) (lf 16040730831) (lf 16040730831)) (lf 991349)) (node (node (lf 1695919) (lf 136348770959460) (lf 1695919) (lf 1695919)) (node (lf 12819308695) (lf 9372062994310682837068) (lf 12819308695) (lf 12819308695)) (node (lf 999920078253801626) (lf 8560036924712169029644) (lf 999920078253801626) (lf 999920078253801626)) (lf 17249018081)) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 909809595953266710) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678058756990325784612) (lf 972891878654083092) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567)) (node (node (lf 106113677893777) (lf 12482936890) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874309) (lf 130851816718356) (lf 57729796874309) (lf 57729796874309)) (node (lf 15235375275) (lf 1044936279626416164) (lf 15235375275) (lf 15235375275)) (lf 3424633))) (node (node (node (lf 1630343) (lf 16643981323) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 9371864829330008408128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 108864805060676) (lf 114912724066449) (lf 114912724066449)) (lf 2023655)) (node (node (lf 1543675923) (lf 94563637493784) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9372063002007264231514) (lf 1531963) (lf 1531963)) (node (lf 105785658223678075989245982) (lf 909828289194442764) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244303)) (node (node (lf 86322065875085) (lf 900805693018800156) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 1103503965503078436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777095) (lf 7453223280784909303834) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 3422904355) (lf 136352327729216) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874766045382) (lf 93468823470106) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1957999) (lf 1044936280431722544) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 95117487743109) (lf 1008911876090232843) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 8043699260418551283784) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 127557308317776) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1007725)) (node (node (lf 46731190542357) (lf 17046683672) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 2007224) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818512) (lf 1044953870201847820) (lf 193520556818512) (lf 193520556818512)) (lf 3440925)) (node (node (lf 8117414157133615890572) (lf 11543429164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 127557845344360) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 7453376403172240179226) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383)) (node (node (lf 94569074278532) (lf 126457528238156) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 127554087092256) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 972891881875308612) (lf 7449944113) (lf 7449944113)) (lf 9060515864)))) (node (node (node (node (lf 1597575) (lf 94567328940076) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 139652607492186) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 114360350015526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395718072385586)) (node (node (lf 1187975) (lf 6711590923) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 9150593976835685220424) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844702937114) (lf 6272613637970259607564) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 141304358887615)) (node (node (lf 85232590831888008332066826) (lf 123151745466392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 134702523645972) (lf 12819325087) (lf 12819325087)) (node (lf 9445746396616225063072) (lf 972874286467776532) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3506491)) (node (node (lf 8191210140627843104918) (lf 9150503889449974857772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 113812943986883) (lf 90169885884436) (lf 113812943986883) (lf 113812943986883)) (node (lf 15638249672) (lf 972886381901168672) (lf 15638249672) (lf 15638249672)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 704523) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9371864826031473524794) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 12752191550) (lf 14966972615) (lf 14966972615)) (lf 2023543)) (node (node (lf 3288473613) (lf 1144040758518464614) (lf 3288473613) (lf 3288473613)) (node (lf 16577405079) (lf 1144050653250650196) (lf 16577405079) (lf 16577405079)) (node (lf 14832853197) (lf 7305676342096147333132) (lf 14832853197) (lf 14832853197)) (lf 3195139)) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 936833392740794394) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 1044953870738718740) (lf 61029942616135) (lf 61029942616135)) (lf 3342663)) (node (node (lf 864779649745649808) (lf 12483067962) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125765) (lf 91269531746326) (lf 119310502125765) (lf 119310502125765)) (node (lf 129757540335786) (lf 1044953871812460580) (lf 129757540335786) (lf 129757540335786)) (lf 3539321))) (node (node (node (lf 352267) (lf 17046790270) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 1144019866924777536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 122058944790596) (lf 941365585509941392) (lf 941365585509941392)) (lf 206716307161204)) (node (node (lf 5570224147) (lf 1116987273641295896) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957843482) (lf 1117019159478976612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862863) (lf 7453340366678639755276) (lf 140202833862863) (lf 140202833862863)) (lf 3195157)) (node (node (lf 121506572230797) (lf 8486403079600620503068) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 936845487771353136) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 7010528444612839030810) (lf 128108608413863) (lf 128108608413863)) (lf 3539285)) (node (node (lf 15235063971) (lf 13422477384) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 111061009776666) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 909831590682116158) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 1116998270033264704) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 981894675970031688) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 127558247841886) (lf 47834326425623) (lf 47834326425623)) (lf 2105565)) (node (node (lf 85771907383428) (lf 105558888153112) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 16443293766) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 5903651739295679725588) (lf 123710025212121) (lf 123710025212121)) (lf 3211553)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 82472767504396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8560226083593100328986) (lf 57731273498697) (lf 57731273498697)) (lf 3408225)) (node (node (lf 11745419427) (lf 14630469716) (lf 11745419427) (lf 11745419427)) (node (lf 12249124497688531386380) (lf 12349374500) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7047094321) (lf 1044953873959944260) (lf 7047094321) (lf 7047094321)) (lf 10469212171)))) (node (node (node (node (lf 1335443) (lf 12482723851) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 139653010145376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 130853024677926) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 112156897607756) (lf 1466531) (lf 1466531)) (node (lf 121510733439131) (lf 972865489837752332) (lf 121510733439131) (lf 121510733439131)) (lf 1153061708850118878)) (node (node (lf 120407194837147) (lf 1035951066443415576) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 1103492969312894996) (lf 17114325167) (lf 17114325167)) (node (lf 15504007363) (lf 936849887495585812) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 53328528777241) (lf 981879283478380588) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 104463537258516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960227) (lf 972870989006585892) (lf 16040960227) (lf 16040960227)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 15033524320) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 981886980059775034) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 13960151120) (lf 5436448841) (lf 5436448841)) (lf 8523800679)) (node (node (lf 5436219409) (lf 918820090991050776) (lf 5436219409) (lf 5436219409)) (node (lf 855785096216887446) (lf 1117015860944044118) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832738461) (lf 8191120057635816423436) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 18143888187405) (lf 123155772080156) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 909815093511405600) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 882806692101259286) (lf 61029808136231) (lf 61029808136231)) (lf 3260747)) (node (node (lf 1008911880453079184) (lf 109964048269376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119311039013061) (lf 108861718052886) (lf 119311039013061) (lf 119311039013061)) (node (lf 893005) (lf 8560081977201117233194) (lf 893005) (lf 893005)) (lf 3391869))) (node (node (node (lf 1400971) (lf 102261292744715) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8486484164185122619456) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 14497136710) (lf 1728595) (lf 1728595)) (lf 141303956054201)) (node (node (lf 14161191059) (lf 13690830872) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 9933119508) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479630) (lf 7453376395475658784780) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227927)) (node (node (lf 121506840682637) (lf 9150566931048665137180) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 118760410144836) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 8781415875692177211418) (lf 135805726941383) (lf 135805726941383)) (lf 3473751)) (node (node (lf 12013887651) (lf 126457259802696) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 91270202834976) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 936859785516154954) (lf 17114718415) (lf 17114718415)) (lf 1105944))) (node (node (node (lf 112711552966797) (lf 112156897542155) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1117002666804412488) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 7010438364923710062604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2007229)) (node (node (lf 10470203524) (lf 109956800512024) (lf 10470203524) (lf 10470203524)) (node (lf 11732417495893935505438) (lf 1769595) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025113761) (lf 6125039689778361270292) (lf 123710025113761) (lf 123710025113761)) (lf 3457321)) (node (node (lf 4228112407) (lf 864785692227010604) (lf 4228112407) (lf 4228112407)) (node (lf 918844288368394372) (lf 91268860657676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860263) (lf 828755800662294560) (lf 860263) (lf 860263)) (lf 3539297)) (node (node (lf 3288653861) (lf 16643981396) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082829) (lf 114360215797796) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385142991847472) (lf 1044953874765250640) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 918820090991050763))))))
set_option maxRecDepth 524288 in
private def p28009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14aa296c6310a591e163d887908ebb1ec43ae46e38f621b8a3bec7b10f091d163e087be8e5f1f043a2470b8f821c2a36cc7a90db11b2e3dc86ca8e5b1cbc39647198e5e1c62388c72f0e211c0639787008deb1cbc37a46e58e5e1b923bdc77d0ef51dae3be876a8ec31df43b047558efa1d523a4c77d0e911bce3be86f28f1b1e843c947478f421d1a39dc7a10e751e1e3d087868c2f1f3430b47738f9a1e32390c7210ee500163dd80048e631eec39846718f9219c23e1c7c70ce11efe3df86708f4f1f1433846b78f8619c230bc7a70c2d001635b80049dd319ac77446918cd21a4273bc05f1ced39ae31a8e6a9cc713f47314e6580be399271dc0c91c750f9e03083e68113016c044408580b602120fec04d03f9087e02f821e9c43017c71046638c6a198a1cfc04f073d020e02d80828103016c040408780b6021a084c04b0211199631a86649c130174704412f80ba04ba096c05d025904ce02e81328747013c1d14e4b86c2392a37cc6ab0d0d069e37c81a69e47148c012470f8812115a0b3c7a10e1d05960b3868502c91ba62e6840e874b14240dd411980aa04620acc159006a03fa108c04f0749046608c86e904213c8627e8f1f8312139a383ce5509cd1ba638386e89e3b032422b47418e421d0278dc053016e08a401580668207033c08581029e33095478bc0c3052d3c5601083849e2701740c78f0c9e2306140584f0f813202742744f0d81963c2e21680b09d6b3ad40354f0984de0a5a783c7a50e5e1cb4198473d8f761cf2782c05f04d202c2781c0c30f2f013413580b08e3b027405782928dab027414b40938daa024a368c09901560a4a17fc0930da21e5c38e82fe8d971b2c049430185a20c02780c19305911b9e05582968dbf1b7c3734eff809604240c882c09dfb036477c4efb815e116a77cc04b0326042277bc0ef135d1c7e0bd80550e3d3bd60f68ef383a6094a39bc7210e6d3bc619b82968ee3036407d471f85fe0454375c71f0ee21baa75aceb501253bbe01b823d03a6079a776c0c3051d3bae19b82c8841b0b441064ee988ca130c24a4ee789862b42772c18d1dc709b41914ed981563b62765c62f1d953b8606d816e9dbf0a041984edd85fa0ca276dc7cf0e2b1f0438a47078f2e1c1a76cc099052d3b5e33082cc9dab031c14b439d809e10ac1ac839c8e1300ec07d46c78e121dc43634ed38186090c1474ed18f5e1c9a32ac6551d9f19c43d687c10f7d1bfe3d086fe8caf18bc23186569d9b11742784ecb8c721952764c7cf0ecb1f043b243bb8776115a763c28706511ebe3d887ae8da71b4c0494ec58ec21df43ea474f8f821d3a761c1b306a11a4632084c70d213b062ba8e1e8e0b10bc05846cd841e024c36687048e071ee4381473f808a024c39f81048e271f343894ebf819214240df46c38f761b0a75ec6bf0d213aee70687809d731eec3824eb783660d4a75ac6cb0f721b02367c6cf01251cd63d487349d67034c3704eb180c23abe21480b08dc31b8404946df8f521b7a39fc6df0f521b3a370c6d10dc2040a36dc7b90db51b363dd86cc8df71ba43cb873e8263017409846d781320a3a35cc6f70f761b5a0f8c6b90df507a60f4800d03e104d602e80e102693ab63e9879f8bf61aee35d879e9d57383c32943a1809e0d641d047cb8d1e1afe3e586bf0f7b1ef43384ea980ba04d2708c6391c2139ee056832283b7076c0ee862c8d7b0bd425f8e7a8caf11c43aa86570d7a1ed2753c19f09e13a9603a84188283044c0a04ea384fe0ca2750c63308c211c274fc19506463a2e05784e689e719c42798e8b0f7d199e32486350d620b2c3334e9d89e23a6e3bd86bd0e560caa74cc1a509e13a5e2788e958c6611843bc875108e13a4e0d2832a9d230a1c7174e8f89de3a363a78e8b8f821dda744c6690d213a1e31786569d0b110c2774e838dde1d463d887509d03191435041eb807607aa73fc76b0efa1c5a3a6c74d0ec71f343b14e7d88fa1d343acc7cd0eb139ee0d7807502d538a630d8e289cf30bd43434e7784e6087a73ac5c91ce712dc1f0840e9ce319a434685f91cdf1f2c3e687989cdb13bc22ec7af0f621de222ac455013a1172735c6a90cc939a6319846108dd399e005802106fd39960e9823b043d398e21b8e409cc30c2417244e386c2138a72fcc6b075a317a72ec2ef05d1396e04c809d09c139663568e5785e61a1a72ac09d015a06e2729c04f07391b863cb86e08aa715242a9862c9ca3028c05480249c9f16f431885331c9b19c43c287b10f8507560ea81d70c59392e02784310739392632284de9c8f013c33186470749391606f846c9c8712ec20a4e418312138271fc02101f9070625d84188377070404c81ba9c7b18d432286669c7713fc71cc42d08b538de06382949c6b031c1a282969c67191432585929c6309bc2f344e380c210c41f344df89c602b426f4e2f8ce20ca43df87c10e4938b62e6861d1c5712fc17b86869c530bd4713c4bf0d0d38962498e238ce21d8c3e687bc9c43076410f4e1f8c5e19542968e1d8f5a1e0e3e087829c3708ac70cc6710e1e1e843e24e1781be03a40b44e158896114c0584e138c5e18e4334856b0ade15c42e78e118caa1a3c707c7ab1c1b1f343e54e0b8c5e18f432b4e0981d204ba703c66b098611942494e058b7e0fd2329c62f0ca52a9e21f8443154d) (q (ReplayFast.packedGroup 6 0x17ea380c78b0e02081a3cec77d0f39420e32390818d62199283ac06100b600740049074a0ff03bc750507d85f61a8283dc229196541e621f85f8a0ef12fc030805b20ee0f141e18410a0ef028c04a806100b60074004845b20eb0e0c2085073a00e13c2838c44d0a2d41b6030805b003a00242e4906ca0df016c00c800900ba03ec0b64cf9897e105263ccd0519f204ec63c5067896a419a836c417082a11341c1506b80b6017c827824ca0cb0bd402d805d20c941a60f28844a0cf018402e84d3095d419625e81b302d520ce23184708ff31fe43f080ef1065418e02d80190012017407d8164a0c31ab4351505f8a8e18b282ec7a70d7617e282dc2f320b3016c004805f0036415e0f682548f3f1e7c3d350558f4e1e1c295505384a641460508095052d413e004801b03d941363d386bb0bf922062df85bd1101412e3368744a09316fc3e15047898a1252822c0a1012a0a4a821c6bb0f4d3ed67da86b6a0833f4c237503f8c5e194c3d6903d8f061d14307852c993f04f464f503b84e207640fe503984d640ca81bc1df03c218b281ac7650eee13c2819c1d103f940c67ea82f7010540be273902d81321162815c0cb08b11b2e0638345051d109602c84250d9540a60c682df0259409e31f868ea04b031c811c187016140861a28290a03f031c80ec1890161406e2848484a03310e41d1501784d20a4a80ac2690466074c10f50138b7a3fb2808c4630929403e01f8f40a01b0a14717500b8bf6402635d87b29d933b2424a411582f2034c08a50078ef61f0a802c05f04e602c2801c5c90b6540060738ea89fff00fc0124ffd8d561a7a7fdc51f0c9e18b2107c259038e088c1074ff9848e0a66061808485230a6404d82909fef0c0c14e82e29feb12fc03f816e9fe716342c28a229fe317442bf85fa9fdf38343464fed8a3614b27f5c51b0c2d3fa62638fe78d2213c47f2c77b0fa903fe358868681f303fc00580f89fc716f43de4fe185fa3f7e338871905ad3f7610c8c869fb710ec2f34fd9818a11621c3c5cb0d0d0df61be800f070d3f5e3d386bb0c013f5606280849fa71d543e14fd1898a13c27e7c6690e893f363a787830a56184c2374fcb86ea0fe27e4c4610e9e11ba7e3c36d1ce93f1617e82d69f87086472e4fb99f7211c27e0c1b3069d3efe17d82e49f4312dc7d04fbd8eee13ba7ddc5ed0d19125e26284969f731d543da8e869f6f015402c8f8f08c61d9c7dac75108e13ece30a82d89f6318e47434faf84e60c8a7d6c1a509e90fde22085bf07ed3eae238846f01da0db40b78419033210f427a4fa98c4612aa7d3c2ef0d0d3b46768832a9f4b06c40d680b09f470a141174fa187c212aa7cfc2fb06553e7610c85b29f371dac24c4f998ce2181c7434f9784320b8a3b4c7470ed13e567678e869f2701540298f918346050a7c7c46309313e3602d80c101613e2e00581e68d7b12fc35e82f50162016c0b54f898d061a142074f87896e12c27c2c359076e394a7c1c03901051cce01d81ec8d871b0c3994f0b831203247854f818052011405a8f8102061b6e36d86c09f0304fc03342ff8a3a16c212ec25d064e0bfa7bfc4bd02dd3df6676853f19bd3dee0c580e102593de62e684168a2b1294704450f8a2a19dc2874f7784da0a4a37bc0670dee06a27bac0db0306051c096406b817200b41f9806a9ee704b409880e909553dc614980af08ad3dbe01a80fa8a17142c3434f6d830e06fa7b5c0cb05253c8e2928f229ed3123c27046e7885a139a2acc5590abe18b21b2c187036d0d8e37381b686970d941b1862c86870d2c1a186869ecf10ac1cf4f65830a04227b1c0cb052d3d8627f81be9ebf0cfc3434f5d8b9216da7adc5df0d3d3d3e19182f11e9d3d66137828e9eaf09bc1494f1180963c427aac0cb08ad3d4e19d826d1da93d46168817b02293d3e14e82e8860f0c1c0584f4d84da06547864f4b8bce3d2628e85b69e8f0d541c84f45807e0dfa7a1c1090042394a37bc6c30ded3d061af83829e6f10ec79b4f3f886e084279ec43707453cee28e856a9e7310dc7294f378d3a3ca279ac01f01f500ae113802a9e67337c29d8cea9e63008c0f64f2f8a9e0842125c24b04921a1a796c3591ca53cae33084889e5309ec2f34f2786b20842792c01503cd3af60ea81ee9d7310e41ac839e9d6b0d541c94e478b96093a128c72d0ce109361288683049938fe2de87449c7b1d2c2224e118b921a1a702c01f01f91f36062840901091b1e2e58252805700ac0e380670d8e083a3e4c5bd0f8f19c4396832a86bf0d7c1ae862c82fb05f436547c58d5238f235fc6bf0d191f063e187bf8ef613ba3ddc7490f851c6e06c8108858f3ae438d42bf857e189416347b9801e38fa3d8c0531d691ea63348ebc841b015c10647a18cd238423c9c6351c8d040e0b98102892f19ac24b44938cd6124a297c6310a5d14c63188530822b015408a406b80a601aa107c057041d045e02a8116872701241c9406780a6019a1c8c04907210e56024839483eb011c0fa4105808a04121eac05907a901a602980688f23110470244758c6611d2239c63308e511c6319847087af01641eb468d8cd21a32169c66d05a512663358498892b19ac24a42d98cda0b6216bc66d05ad0b5633682d48cb318bc32c446f8c6611ba347c6690d1d1a4e33486928a6718c4299452b8c62) (ReplayFast.packedGroup 6 0x1b3c1474069827e01a2002c05703920012034c0b500d103f60278c5f009e056461d83a70912198400b80fc82b30564027804b177e000c0c08be70216097c0278c630b061fba12fc04f02b206045f38c5f0ae2000c027804b177e042c21e8c3b0cc21cec1d84181809e142462f4159809e000c61d804f00962efc1d380a5012e317c245824121ae31740ac90f517cd056608584ed0fd9000e1d380a9012e000c22d81c5009e05640adcc3b18720ea461f4159838a185c07ec04f016f00b46278c5d075e318a016c8ad18b20ea46374003838a14bc00180a7009e012c021850b01fa097c44a8adf016e313c5f38bbf174614240ad818118ba056420f8b87005a02e41f98e35185a096c3d885f1044a31942d18c24816f0e9c02580b7177a2f9423c8509115a22242ce8c58816f02dc28490f7172902de1aa83a9084e13ac05480a70086226456d8be9030211e40ac8b8b1c6a30c405b87370e420e5426685350a7e1a242f38c70816f014c12d80b70125097e07e81c50a5e013c61d8c3917c60ea42848c3e81fb142c27581c50a5e000c1d3804f02ee2e445778b9d187630e421383a906aa30fc2808b9f04be2e145c9816101f9097e36480a9012e010c0098053016a00b4049826304be115c61b8c2307d201a409b813b20522f425cfc04f1876012c5dd8479084e02a405387370e420e5426685350a7e1a242f38c469723013c5c890f717452e4e28386870152025c20584569723000c29781c5074e012c87b8ba117220eac23c8bad1112167256fc013000e140425e80f511312b6e0258bbd07522f0a456c3ad21d522668838ba6912b004c00380fb15b922263308c5911120dcc44a47db874e012c5de83ab1e562f22285c04d21ee2e620adc15b0a151e8628490d68e771cec3f887b30cb11cfe23c87ea8da7012c0bb818117651b3e1a38f5e8c2f14bc330856d874e12222a0c33721c914f60d184f48a5f43dc5d441cd8152025c0e640fd8026001c07e415b8026001c0ad80f488f70bbc09644078c8a198a0fac1ff183107c62ec86a0839b101c22b41cb824a0a7417240d78c9a437a001d0f70006013c06b8d27220e07161d3801681af013c0018d2b01aa13ec69440d5874e435a001cbab074e000c120848b1751000e0268b9900962e445ce80a9008643f45ca8173175213ec5d391070ada10741d683a9017a1984001838d08ee11ec06a81c501ae014c02c805516ea2e945c984a7218107160268b99014e025c131825b173e3bc45cd40d782e61b4c0f881f481ab2ea45ce866115be01345cc8adb038a073406a87810f5614bc32988ac81ab07340e5861680072b7c0268b9900962e4456d80430fb6226488787a104c61b3c39f87350006035406b83950a8214f488647a1975e2b6c3d0510f8a7e09943678735072a000c39f510d8ca6185c3d550fd89fa2ea244dc64f0add1e865cf87a10d3a226a875c3ab18a530768758c1ca1ab146c2954ed38c721a325f6c3e10b612f2e2e6807f08312de65bc8b9516ea2dee09d8b9296f32de45bd813d17952de609f813916f11f8e0528097037e43ea120c7df21fe090433090d5014a025c0098007037e03ec87d456d809e2eb41d68ba28483029486a80970fc606fc05480a7009a012c00980070ada2f245e38bb709c203ec5c88203040242845dc8bb509720a3c1208ed302dd15b605290d5012e06fc054910d17da43f42738bef009e2f9c0268bdf0a76012c2b68846a21b435404b87e3014e01340098007021603ec5d68b9904060a5c5cd456d8ad615b4314869d0591442e027804b17920eb45df4e6b8c8a39aa3f1d0d50fc543a617890e88fc71f8c05380970fde0a5c2c29109850e30d2883c04f17460ea45d050d5a1fe420433090d5015202942738c42802f005c0038382a20b16f483950818c920b2c84050ff814e025c0268007002a3064333829721fd440e1438330a20307fc61950ff986607b40ff8c00a1fb02a4052864509cd43ee5f18b9d009643e60858bbaa1ef004c00380faa1eb0b2c0df4ddd9bba14fc6f44fef9fde1dd2879c7bf1d1143c62e8868c8f7f1efc3ea50ef865243b639687d6a1d707fc61a4ff585ee3fd2874c4b9024a05a2873cbdf04062f82872c0a7012e0a5a871d0a10fbd438625c8686a1bf01340258319053a0b2286ec3c5187d436e003801503d943668478fbca1af02a404b845aa1ab0134025830f057d415e33f9056a1a716b42d78566a1a30a74867c2ef05c943360c58108a19712e40b750c988720e7a863c51d0b7143162ed90c38a3a159a860c405217f0d6c1f350bd8c9a1a8285dc4a51d5142e604080851c4f0bc4713410582f2034c08250b786d218b285ac097012a0d6c01e8024a167097c0fa50b1807a0e12857ced10cb142b63a88726a15706d42288512a1530bdc0b58f7f01b63aa2853cfa52125429608882d49fef0bb47fb50a391d2250407789faa1431fd4417c0ef105d21060f28840a13f01340fe801b016142763d687830a55426e1768686a133192c34f50978c76194a72bc6b31cad425632485970cc5424e25e8512a0c3193418790609d871a0c33a8ec2a123061c802508f8b7a160c1b98fcca11b0f8420b508b8e921e223ddc7bb0f21422617b85cd00fe094a78ac00b1e2908c62e281e5050208c2044c03901113d26030805f1e91421e1a6908584fe))) (q (q (ReplayFast.packedGroup 6 0x457e14e82eaa28709fc8a1515d8b8a1d12752c4bf1d491d361ba874ca2b718cc3a251598b860dd4820515786e611ba8aac4632081454e1ba8fcc957b132455e515181de23ba8a7c6190c36159a54ec309153944de89b8788a29b131c34647738ee61eaa760c51b0c763b02751c2fb1d45452e14e864f058945263968edea28f12a43165145815606da820c6332081450e0cc8330a283068c0ce88e6a117191434f453187f2422c29850b786ce42da89fc2ed053a0c0c172513d88be11c289dc037010544e60d187c6a12f15d484b51378eaa11d289ac5c3000944ce18c864d0d453a5e2638e96a263131c8394a9d953a1a8a897c29d062e0b8a896ce4d0a5944ae214845aa253191c2b751278992124a892c64109921ea2891c6690d912ae62638ab8a2430bcc07f511f8346447622184f4a2371aa473251198c5e213288bc273222b063419151138e1e0cc27dec7651f79435e2de90d6a223008400780faa21f3eac32c510d803e3aa2227c44f0161442e31a86af0d0d43f618c90fc9f5712fc3d687b50e9e1dec7d551078d5a1a7a87ec64d0d4d43ee3aa8788a1eb192c2b750f1858643ae0c580e1025d438e064845a8d4b0c2435250df8b0217ea86bc5811c1d43363d68658a183146c2b985bd20a942ee31f90f0a1672ec42fd90a983fe1512850c317058542763238566a11b348c2f88d1e9b97372c6c184ed1b99397e72f8c748e9b118c7c7874d08dd41d63b18774a0db003c0f650578c321a1a818c18306a13ee62308fb88d4b1ab435240ff8c6a03fa128c251065940be05581be88bb117432c4fe7898e0bf40d18fe6a0530dcc73450278ade15a42c88e52a04b1134240850c9fd7190c7f54fb98c7a3ee2809c03f0831401e2278b2d86f61062593d0ad1d412c6e5938b1b0d162cb27cac62f0c6627fa7afc5d1204d3cae0c180b0839b14ec0e64f258cd21d143d68eca9de3000c4154ecf850e3f5a755c269052d3a063d68652917b069445e46a58b5a1a92732c6450d45398676d868e9c4319a431c8f949c1f3b3c32c4d2b898e0732693c63d1f29327e25e90a8992300fc1c240058aea0012638c67b20ad3196216902e8603098418040d58b960352617c4bb20e92ff625b908c972709b4812420d84c208322a0c4b9172505660c7815880d3063c2a04029805201a25e5c4bf17952f1e1378e34978712ec8364bc181c243325d8c5732025040e0228102975f0bb473047eb8d5a1faa12fc18f04bd141e1398506880f1aa42034515831e14525d5c6a91d012e961388e20973f184c24c4b93824a12ba5c8c43b171b09d40584b8b97fa07fc6174b87886e3e125bbc44109dd2b7e334866b11492b6e33687a6953b189417148ad84fe0d4244cc7af0ca522560d9909291133864117470d833209fc1a9422d845a172c1418806845b16ec2e585c9045a201c421882d0e1a07942c2877d111214ca116c5bb00a6015c116488986ea20c2116c5cb100e210c0f2822c8fdf0c2435047eb861e42f23edc57903ca17147f647a1803e002c0f6473f8b7a14aa39dc6290ad51bee31582c48def031404341c9839242ca2c5c6ab0d45010e0218c9f1a9915f62c1857d0b162b5a369cbef171e2f247c08bac8adb163c2c68a9a8a5f15cc2c185811539142e54d857b15310d563ce85fa84bf03a485d40b9817210843d841cd8c723aac34641c581d212a475441598866129c27241178b92148c1ef85b081fb24a40f2894081ab086412740b580720202016c5c30a55001631d851b213a194a001c003000a012c5e24017897e05ba001c0050096000c29783a701aa00b45e14003802e13ec284804b000a14bc07e8003074e2b845d98bc70da607142668117016a2dda08bc4270096025c003850b2062097c5de83e907fe2ec41aa8bc101a204e424883d50df6045a05ac04b000a005c57080fd0a5e0714266850909f62f1c3698bb30a0213ac0018029016a04fc0ac822105ee428437b4159800a012c0268bb715c214bc053809703022ed40ff8159177107161d381cd0fb500b6795910a802f0e9c07e8005002e2b6a002c1c5000a000c29780fd0e76042c2b683a70cc200b421e87a10e7e0eac5f2473b800a03f41d387eb0e76122a3f5c1c5000a14bc07e87ef0fe2198401687eb09f611e462b83ab18ed1fbe00283a70fdb194424447d988c611ba39fcc6f0f422fba39dc73f04811c863468e0f1d0d1b2680384f48a83129c09744cd8a021332283c2db1cc913362838686871711b43164043827e04e4648400581fa1334002838b0fd5001626680030d922fac29780fd0fb205cc0268c19019e0e9c05380970086040c36e85410dc202f405a80bb18d62e34619850b18aa0d540188005184e08dc1494541809a306412d82631866150462546c9874e03f43648c6b0752005c62a46c9899a03f41d380a9012e1b2422d470f8ef61caa364c4ff0e7e31ca266c0fd00060e9c052809702162fac0e28c55075231ac26681bf09fe31cc23c8834899b133486b46178c4618ac164452f9882071400180ed0a5e43ec07e83a718720ea43d08c3e8a5f0e9c2978c3f01fa0ea400b8c388a5f0e9c054809708b6012c5dd80fd0fd6310423c84fb1885142e05480970e1d13360d990e288f7057434343b18b7a19c21cac4b70829097e05280970026001c0aa847b010106060038f2482b3) (ReplayFast.packedGroup 6 0x2ff2732c6a91cc9493625c924ca20b03647b246e18c624412209c0450dc109760ba825c8823104c3408410a2bb18c48ae503d8c6240f295dc28d051602c2956c6ab096a4ab207bc03d1cce03da95cc2fb1d8d3996322869f04f6399295bce6724c94ad6232811309294ace26c8512a4970324382432d850a0cb2741c57b2495050623180ef08e23a0c0a052b1869a4abe137901e86230c4c18880b09d871aac18886a104de3b0a956c4d30a254676176919ca557068c27852a9807200f40b252a78b662e942b74d9f80ba016c6cf52a580b6018420b52a380ba0184258527d98aa49f463a51b580ea10527a7c2f100ba017c04f80a11e9e46d2950c2fd13552ee60858bb88ac31584316529f85ea06cc7bf529d832a0c8a94dc64f0ad54a667d78187031a05aa94bc09b205d4a560c18ea8a52705bc0b580db0e114a460c38164a51f009409091a4a51b131c3e042b7856e18b287ccbe321f22e72912c18f02c9467e33689bca32f061c93881bea21b017402f82e8a0f719e40b74dbb85fa465a6cecdbb20f636726ded10d043d367e04a809f233d3326030922489cb13940ac819505c932966528dbd1992089c6d24ca5994a088c1148cbc994b32941128d9ea5170bf416a52898dce12ba147c09501420a3a926c12324994a1e27384aea50b09a413785b28daf02ac36b5283831a3aa27c5c01f1f1548961ad80249e4b18bc7924eff97522f140858bea86cf0d9c1f34ac79dfe0b1255dd16d1576131c56346eb84c21baa7a8c27703f91bae168922481a303447a886eb06014a0621b839ea4ff0bf4195527d8756317a93dc11f095949e6327926f0c5939867308bf6a4ef12bc2365275858a49ce072862ca4e3026c04c8322a4df0a7c9375251809a029c92847cd80721f32730ce61185149be1508024a4db09e40fe526b9b8e37ac1688d7a8e4318e43905269824612c276dc2fd1d123b6c16b526783220c8a730c1ff1819247603f8cf892370bf473082d6922f0bf41694915922a246c2648916923324742618918a4cb00f407d52638c92496a930c4bd2215497e06e80df0c59497604e80ad037d496e15082c0a4b3061c1915249a49230a27bcc4bf1ef1495e25c84aaa4ab19846ed525385fa3d7a928c04b014a0c8c15f524f80e605aa64fcfa5016201cc64f524d88d612b2925c5bf0ca946e63298ecb237149261018c0ca48f110c2208a6e860f08647fb4305860a0c1a922c5cb097a395a921c2f700e60a34129524184de1a8291fc437079d48f6286851709ae3e9291dc1e5132d48e631e8654a46f118c2308a58a4570dd491552358f0e14ca919c6611b65474e8e987bc8d1b1904762868ca463191c3578481245f16443314ec98c8213242328ec90d1941c6357848120e148b6178831d023a0b92915c37314e948a61ba837314dd465618d919505c5489e22884490161349e3178d26a44b034438f5223824a0b92762cec508fd48863279162a43f049489f521d8982173c353521b8c62435a90cd18f0161485e1c48566a3bb1e2c3c1872d0f360ca48ee85faa42b190423284c91d923a22909c10b08fd48463548e6523f61382907c07b002d48363be8bb0a41704440b4520988821b22903c2870b0a17ea7f7cfef09e1245626284c712293c1e7838600a40b1b943bf5203850a4034900c74522f30bec3cd91791755436622190d8a3ff09d45d551fd850e36128fdc6a9175610ec7324f35801a3cd28fcc43309c1113e223844ea3ef04948d451f588823f5a8f9c4c309e147c61ba87d923df43ec29951ed850617fa8f5c43f07e947a60b48f6f02d5460e1789182a3cf1aec39451e5a056032c0578294a3c7173c2608a9ca09b0a1482651e18c961a828efc0c9037e02b422c504da09a38bc8eec5cf05f62eaa8edc10b09e138863178e20a3b306948a4d1490ce1475e14185faa3ab0a143cf504d850a41328e9c7630929474626390ba8f471dec3d151cf85f6446a4ccc285133147361b79040a3970ab417151c9850a17ea8e3c01f004611b28e2c283050e260a8e1c09d09cd47063a287cf0d2546fe1b78e68a37b1ecc3c68544a37713043514e6d9cda3a1a711ce232021411e231904684570a0c11551b98c7628a28dbc46120811f9e00187e6a36b017400891a4a3670a8c17151b18882110c4e951af9dd2130c7de51ad886610d454e51aba356285c2618a0ca357131c2628a02a3530bc48cd82e5234f061c0b44e0f8c5e383a8d2c2e505ce017c15151a380ba017c17351a188763902151c2a3054a00928cfc1bf02d54676184834ea33705a40b680c1037d3e663db8f98a333105c062845aa32f0a14194519584ea1a828c9c6750d411ae617181a98b5618b2079c0f30d7206a28c8c6ad06121a8a759c0451d653b4e26387bf1da5463e0d78350a31b43bc347516386060a748b1518ba0163b2a8c4c4391ca5461e0888498a24f119489351858c821a3a8c1c12523030a7418c82e4a2ff0a7418c82e2a2fb19ac8aa517b8e8a1c9419851798b9e17ea8bbc4c71d4d422e3549132953b1aa484546a585da1a943568a9ca2eb00d404051738ed645c62e187c29573131455c516f8a4218b28b6c4c9098a2afa32ac62f0ca945ae31482e29d9b3b347434f9180ca3e428b4c29d062a0b8a7dfc1111f7d459e31a829d22cb1924316516382120b228b0ce6d1d95)) (q (ReplayFast.packedGroup 6 0xc8c43a82fd0142002400d81fd03da303c1008bf887ab0e4440c80110ae214ec2bc80a1013e006c45788b310c24204191887305fa07f4607439190320044050800900be006c02e829d1cba07bc425853b0af2205c83481fd17e10e0602e8bcd02f2018460a83570846007400484790922133c3b7876d0e6a1cf41c883d5074e0eac1f48381182120663278571218615c440c8f3b10420ab405180a100c2017c2b88f4b0cea199434a482190321a5402e805f22be15c48408bd510ae208417e882697ab002400d81ed17f2028404a8205052e30aa43bc05f00ba219617682e6903315c414746958b0a22ba175cb8117e608a4610428f8c96147498c40118ae2304c1478c3b00221a047a4401180ba2f5402f8c2515ee028404a8c5b05d6192c86186950d3a312400882d10d06219484d8fa710ee0a5440c828518590bae62d82eb2546028c04f84e885d7188c313862b0ad60ab402e8bd500be309462482eb17f5316e02e8bd500c2316a008c05d17aa017c6128011003a002462491a517f70b44432428f80b6028404a800900be006c2b8908103da2fec1479353852e0932147c28f040a30b29a8c579115d316e2578c5b1145304e0508009003607f4609820103da2fea8b7c64b22dd4d3e01084691f0e4bbc255534d85de08dc13682e9031a02c290cc2f724310f661ec84d109554d2e10c82ef01aa09540618082a1bf16f486f4f29886a3ca29a4d34913fd38762608fa0976338745d8534986ea27c29a3ca1903ca25ca798c03f1e620e0a9a2c24303d14d0e31a859ca68307944b65219a576486299fc1b30a214cf62028384a67716f499cc51b20a94cde0638256a66b030c0b749198cfa187405192a309c1245648a891912414cce32782c8a663172c997c51d0b654cb683092af0fd54ac618491fb22362eac17686ad25611ae617085150d714ac6958919ca65714742ec85b2a65319b4717532786420422992c2c1058a064493a8108a6470c241a6507d8652173c83e5255a4aa37ba740cfcd1d014c8631682b90add4c7e10a8e5ca63b173c82e531b8b9e17e298cc5d90acd4c5e2ec87eaa62b19ac35b52af88764aba989c5d9153915061f08540a62310ec21982fea61f192c2ec8568983b30746024bbf808a01245df42a585e20ba415280faa61b1a04341816aa367008c00d8015001a0bc48d9473383a21cca7a6ca9d1e9a2eaa762c6411d8a3a22985c4610c821a442638ec481e7033c0b980f2a61312d425e812ea60f00dc7ea4e7d9cd2118473e5147a28e0ba297fc5cb04320b9c171862901ce01a42db4c998c66238209ed2ff027a3262982c0db01be12b2981c5730ba218fc738530180be09d492552ff827e32626a3c6ad06221a8a67dc371005931ee28680c90a2104ee63d8cfb0276342a64ccc990272322209ec13d1a8d2b5e2c68ad6a5fb07945115009a012180256bc5850afe2b5a15ac1fd056a076a97dc2f502d54be681b821e98c3063416f8f7298b731842488c5aa5ef40dc73b52f58ca2167269dc1751a750e761da839c87270d5c2118392a5e717042de8992a5e302640568456a5df063c0964bb997722e6a976c05700aa321a4b0c2f70b9649824a6c961118a06944a652eb91ce238c26388eea5d31abc28b52e7a33606140b450ef88620d84108494b9ebe0a1c87748f791ee06940d188c291ef23dc0cf894aa5cb09bc36a8e30a5c70f847c352e1896a134c25652df807e07ba96ec6490cc926562de899487370e6c2b352db8b7a40fe318903f0c12181c89646e58dca1d5a96cc43307cd4b5e2e480fea10f0bec3cd9086a5ab193c28e8568a39f0f942554ebb9ebe3aec5d851bb8ac60f3288cc03f19913f661ff8fd89f771ddc3e78fbb09dd3abe35784810cc52f9e3a290730e4a13048e7832a97670bc4172861f10a71724713483d830601740648eae903b06e40db84bb068511ee0c1812c82bf057c23d46db829e04ba138c51d0421090602f82710161078610f81e10b6100a601486db0205073622084f2815302a441a40d785f646ea054c0a5012e2ecc2608241015206fc24387df0096004c00392d681532ecc26080a50152138442986ad0482073441e804d0096035c18782c90c3e1f7c426881d1c161eb43da877b1d4e1fd417a84b90d0e16ec33691190e892ece429906125aa1f7c41e80a5012e06fc0258823034a2ecc0d2804f08f22f9a96bc0fb1dfd4b566398241090d4b4e28e8f9c90a74b4c4298651090d214e41a883d109a214c2638240a5a702a405284e7107a214c41a84c718e51eee2df87baa5a343b493f52cf9d0e1edc966c72d2205119e067846708fd47de25c91f6a5970494964c2f105c94b1e1e985b0a58b18bc8254db982263ba2352c6a50955211e230847c839b193441e88350152029402784e710a6131c630883d106a214c26392c50ca2073441e883510a6131c02680a9014a139c2438db8839b07343278846839b14fc0e652c5907a213441a82410c8a131c42942d38e2a0b4a726ce4d005940268048652a587042c5f752c1809a012c859c6290c420b127cbc64f253618a416447d385de3e5a3c2c51b0b7a1f3c3e887d30f061e1435d90b2a57f3e7410c916a9f3b172c7ce52bd8ac649b2812c4bb20490c060bd8300a33b1ab48ce4f7980fe3de2838c4bb20e12256359889481ab0bbc06a4bfd8b92) (ReplayFast.packedGroup 6 0x4172099c6ad02651b662ba85c50ca9119e26290f2834f4e3473440f188c218f47438ecd0f5a1eac3da874f0eb21dec7508e6908fe119c277803102e6042c07880bd0db2069a841c5f11b213c9e1e88f27079d39be2c890828e0f06243834c1b8b7e306a2ffd0bb0ba239bc2ff53a385964ac29d0c2cb1f814e7e2e8878521754e761878c78a737190417e8edd21da3a229ccc4bb0df14e5e08991d2a017402c329520b88c620cc24a80ed24154e5617b807f2526095a863c633218d4cfe25e933ea72717347d353918b821ada9c7c42f1b414e3687d852a9f7303bc7dc45438a3615dc2a1538b89a62a72115c5c104551a9e26e938b095e12ac0c686230d4d43f687e938b8d0219dc60750fd895e43f47b9538989b6177c883435585060d529c3c5d905fe16e42e58ba4a64f19341609327058929ee318863314f54e162e38744a70716dc2d8938184ea179a366c0570d994dfe01e8382a6fb031c0df537b85860b1413b8704a6f3146c0164fb58c663ed29bbc13920e504ce09986a2a6eb0c240999190a6471ab41769322a6e7397431392e29d5b0bf434846939d5a1a4a5e6cbcd07cd2076063881ca6e3192c26b85e30d3d04ce356834f069a4abc350412d825a04cc0c784aaa6df00f48888382a6db018c1128d9ca6d70d2c7294e05801a38128a2c09b22894da64ee936793a60dd44ea5365928627f407788eaa6c70304043536180723d0284dc6b321354d7e21483e6a05b02b4816535d82d600d40b4535b8d6e183c29553598b9644829abc0db025d4d5606d8183025d4d4601a80829fdf13147f7533d89e241d42495035898a40d424a457d95762b52285c57d0a152e0e26a8b8297db17245f647418c321d0298cc023043e09d408b52918a4a39725efcbdd17c207fc5ef528785be097a1aac5850b8217441aa87daa4f7172c10c82ef04a9306e22085f8980716fc7924885a4f622145ee8c0309da2ffa442c8850402306c2768c16a4f731bc5f784ed18ed49ce50889710fb6284a070d13f1fee0c0c070903b0591428614e90a0805b0dd40164e1f8c1e387a924c63d140547360ce87c6a34b0bdc0b4515f8b9a093412b86850b5a10528a8c5bf2399439e3038e0ea18f03bc7da501d93ee03bc49e4ccb934a11044cb4ca780c210cc80e4c5b98b6332c6538223198133d6022804919e9430e22681c0a10b063c8fc507b831e3aa2834c29d2001417e311862b058540e693685b29f831acc17a8fc097e32fc462f50238c92405e5e082c29fff173422b4fd38b964cc412785cf21093d1e230837508dd3cee0ca84e69d6b172c10c85b69cbb0f847ae4e2b8cee19d420784171c4703140404df98cd637c63198e22923b173448e4dbf9782457a6d0c27b204535fe07c90f88db7036c36d4c7985ea0d4262dcc5b1b7e089c6d44c5b845208946d04c498cee41ea297c18d2521142e297850a985b179c21a85b6985730945ba4c1f80b60bc460f4c25818608dc80b4c2187fe021a60fc07b251d30761ed8c158b920bfa609c7350d35304622b856508b61d062e68e568e0b076c0fe469b883a0ea475a456588ae12ec22d44258b96095a0bbc1770849158606587048abb15742b2862c8ab7156c2b043d78e820f5a0d4c69b0351303e34f86210b61302e13780b1052e10ec83042b78542039415b470584de1c12604c3a91e8d2fee0638f108dbf038c93942db86be3ffa08ac2db05ee39da082c1050dbe04525fcc54d20bd2fce17b807302dd2fc662a83a918d52f562768d7e827b04f463c46d385de1b4a5e6c419008212fc07c4929918e24a4077896c970712e493d4af9897e103a45bcaf5116e2be25bdc439257a158c011821096b3033c20948b9890e2d6245bc03906b64cf245ac439042122ce81d903904a922be31a82cd15dd1b4e72e818d05c50bae9248c44827f21cc45486d3027e080c5db8f8116fd04fe5dc82eb170604fc46248a9a1ce2fba451d151128d223e5ee888584022f7a439cb9b10e62eb243ac0e7025921ce1018b9890c73074439886317ea21ce60e82050402302a431c20317e121862e1874490af069488984f090970ebc6fc48278706008c96f4771807a1dc239ec2fd265100462c680108277110427a4043808604ea34ac4bd0df10b1e31c87ca84e31304830401180220b1c4578573116a176439e40118d2a0b1c00880a3013e139c051801d04e222a445c882711461314457888f01460254030801d0012017c7ae8459110a0e1422083751be1209e030805f00ba209c25986810c4e16da413c0a3013e018402e9286858f0044051801d058e0842410c6770cf2367a163c57121020b1a40ccea10c663f4a404c46d22cd0b1e163876f10110b1e11080a1012a0a541108009003607bc16346958022028c00e86951ca648c4108481785da44323b7c5cb1e911db62e68e2a8e7b018402f90c68e77170480644cf852e41aa211cf4b0b690f562328494872319b40d1917a8703017c02e829d1cb90c065bd8b9485d730b429d8c0a858f016c02f820d85d608345be822317050836112822717e9071e312873a80230e4440c801110964d4429b853b0d12028402d800900be006c02e85711cd607f40f68bf118122f345bf8c1f038e089c1c08c0f06020b1c10643818d120abc34e8bb70702306a1c8c8190142027c2b8839107aa22d445b88632102)))) (q (q (q (ReplayFast.packedGroup 6 0x164c71981f09083000c3ef830910ee4e8a417c7df061220bc356864b03e120be2858571090a101a402c57f0b0a2a623fac7df0d5a44ca352d1910c4612d435247f389a641823f8c5d921311e8e3d18c1a8fbf19b44d546df89a61aac28843399d3613d2180d29502dd02a63358e24814f0b7c09840a58006172c5c882191d6a16d431486d30ac1025e0638eaa81071b7c084404f8a3a172c2dc8ba52251000e02790ff0005013e00193ef1de1013635982f51d6d012e5bb8c1b0982173c883401587d6124a009c1ff15d1001e2e585b2800702a4041804b002a001c00180130fea06cc07d8ed0809712f43fa401580060054027804d0096436c2e58e570c3e186430d90f705920bec19c8337061e2f7c4318595012e1fc470987f2812f012c570810b15b9005600186b3014a00541798387097a436c4024015814e025c0268007002a0a4c0c0c1e71cc10296026804b0c3e186416240838fbe060442090db105e001c0018013026e03d404b80a50602020c2e68add1cad0c060038013026e03d405285cb00060bcc026804b1cae095c30f86191dd5029600182f3026e029404b8013000e1a0498484bb0106095c5ba83450601210686d8137100b4fb402680030096004c00382bf067603d487c87de830306040538097052620144208e8117e93b460538097052601340258007002a1f7c0f38e8117722f7a740c2831009393624086669b6343ec39f41f5850e437a001c0031b623b5c86d8c0103ea43946194857898e215a447c88f17dd36c602680a7012e0a5c86d886283970bc40e5484d891e0f9a41ac6491d5d07d602681f49057147494d482385ee01fc2e68256865f1c3c19747e78d5647823f1c5c31d0115d62e1851b1c99000e3ef8003104621340258007002603ec87c8199009a20d415f8e0b05f63b42001c04d009615d4960916724a21f149f787e700061f8c4154dad9b6236b23f1c04b009a15d4960916724a21f1487b84810fc54fbe24080a8a7db01347304d9b9b5a366c6d8c53f1b6146f628d91bca6eb0db421e8e74a1eb14742ec90f4a49f146c2b9852aa35706bc92751a3853a3f0a860c63121810b8631682e125f141e6176830923464dd2795c5b10b6e09d497c4eb39b4619846d24dfb8b7e41e26fbc67902d1328602e8f2a991b4da44fd836f13d92b468d58ad1141d15b62c2856c94d3088c650484b8756212a530cdf71bf60ea46ff496380a60164646495f80aa3aca4aec62d0e63128c219836682ef13b40bb46dd92c6257c264895c86ef1b74398837694b7296c53484c914c14fae02b805300b232e2529c46514a537566ea84e0a7d318b499dc46b26754f9e25e91a4a67711a40125083a106360a861c5cd218502ee02c80ba9bab13a435586a08bdb17dc2f68dd4a61f3d8c05791369eaf16fc22085fd0b9e2a74784c4c116ed38f633692012651352628b81890a1934f6355858b0a224c3c2864d3b8cd64cea69cceb5086a3e72604c03703d905ee2e58525042e16ca0b8c17102f205cc0bf8d4882e330240b8817b1a79302669d8d3897230bbc10c86c68d873024361806a8837017c5c8417d80aa05f20bbc41b017a05dc71e4875831a0b7443a4c1181963d5c2178c111e114f9604c80ad08b52b4650f84c914092af655e8ad0a7c70c2417682e29c033be41644de583ca25ea2ccc5991bc9374670085ef1ba14f8625a84d1095d4f7e35092af0d454f760b2816f09724a0a89bc0cb08b532de02b8053196d00b61ba9137005902d620a80b5081d171e9ee8aab0b8e269a9eec5c50b86265a9edc2f712894f662df87bca7af15dc28d8cfaa7ab1934269858a9d1313043208e88a7a70f8460a53d18bc216ca9e7d36b0add05060cf8140a79b19ac33689b2a79718c42de904a9cff39fc24b53c9888218029e3c5d905fd4f1621a83e6a78706643e353c180b609329dfc27b06454ef60fe903b04d60932451c8a314014eee4a589fc98f714440c28c7aa773177417f4277a0be09dc2ba4de58a1637929dbd01d11c93bde77b88d898f731ec0db8510a76b03040db53b391da251407789fe8c1b0bf433487bd0f521c4c306928aa763068c93f53af8c66270a9d6c62926f54eae93682c8a75328644a081a313954e3e2de890aa70f16bc31653718c5218942b482b90d4104b609684b0a6ab1194264847ca69f2aec5674aa3888610fc55151c98b82472299fc51d270d454e2e19152a61f03249c740e1854203828a6c64122990f761ee934ea5ff0bbc97f518f85ea463a981c5bd26053d860c48f60a5db1acc99f474189761d02604c41d18113d660658f58a5bf061475f43d9896a0f62781c05b1e054a3e28e930e83af075c96f4919813e24627ecc4291fb1090602682409e9f00747a750078976401a812c6af204949d63559370a3e3051c9aa418b80a64bb209ac18b0269139621984e4a1570bc49475027854249d27ccc62f1f3114c62e1853084bb191c81340bb81760972068c17b01a142162e191f09e9f00247a750078d6642aa753c071200d2e362d885b708722e326dec4a721091bee16f809901364a0c6de80db17e50cf60c6900486670ccc19e86868aeb188c37d41a78a3615d40d34e8186ea3a0222ec45d1d4d2be621e83d315f13a0e31d8e82a74f146c7a3857321f600b2879c4c721e54e961438856a71b0a1c8bd4ecd8ba2) (ReplayFast.packedGroup 6 0x12cc25683d309721f1c3c8813912a528ce0f885bd146529be4ea911b05f616f40f887bd0e2629dc820837514de29b253bc45f0c2a42949704a6f83e228ce35b87511e8e274a4f0c2871ead25562e68e58907b000c03f8ff517963de441e816c822b277453d81f1022a435c53f411593ba29ec08a85bd14f607c453a86b70ea23d1c544494f8b9a4482189c003096e19142698e652236401c1898d47244e46b49f088951ee520a61ba85bd1f9a1ddc3cd8b7723c6306a1b4c2f700fe3de40b683d3230d05de28e92a6809f013c4ea414185ea12fc96b404f93b2013c0d38177135620a44a7836911ba24d40a089da86d3000c73587c50c8a0bd483b8368929f1f1473586450c6a253c07c88dd20c2136427e90f9010614742cb494f861e3f02414c1a7059605de4ea81770b0a27720bbc1a7009e29ec4d58177137e4bcc4b481f1240520162e493c682ef276435489dd07d229ec40281130b7a118c0f887a70f7a4e5c35d87630e2613047c78a9d2236173c17d905d0bf60b5c12c89bf105205dc3e348058c6a1db449a478985f61cea36cc77d0c2614b234bc5cd00fe09520d3c9dd13c229ec08ac1f121ad013e4e989d50b7e013c08a81a70d2e0dd436c8a8f249e1e243aa8f4715011b6636c86978b7e013c08a81a7022229ec54681f10f7a37c48be876309823e3c54e880514dd069e32286352626147412f818f200218b208ac6970a162ce428585bf153616fc54c837503e2253c8aa8a8e809f045430e86230c4e18ac0d386a912aa28cc98985d9278e4cfc027834b086e0972519c9d313aa045422f89dd06ea16fc23787530f0e493c4ef41a7834e1a5e2ce869692af454c8664697851e4a3c271933e834f07c428586970a1616fc0d38a9a92ab188c1b387311eb5069e08a85bf08be2a641ba81f12081045608a8681034e255428e93c709c628ca4aac9d313aa27741ba85bf12aa2a3c92787890eaa39a4540495593ba1b661ba85bf22f90da61878132834f045433e86770d02069c325851d0bb24f1c35084e32641069e0f8850b0d2e142c08a85bf153616fc2c9850b06fa07c454c83751ada1b641ba81a70226253c1b446d9a1822a3a1b4c957097a115454a84411be5045608a84e30db246b41f3836912aa28ce31a86450c5a176489482b9175528b60f8873a8db3045427186d914ea29c42c085bd145a18ec5198a728db3045427186d9146716741474a3185e60d4a36cc1f114ee142c2df81f114fa16fc54c837522f9045608a86d912a928be2cb8e6a931b177c54e46d98a3a17642dc41a786ea28cc51881a7145d1a5e53a8a7114e618ec14dc5bd0ca9045608a8b6b0d2e18d435486451756446c81b85e10b4616ac260821f0d0e18b417b829b13a607c453b85bf14f6277436c89d508c60dd44a781f1272e28c24a7c1f121811b660f88951129e255c9ec84611fd51a5e08a8b6b03e21a5c5b28a75131a29c4539863b0db12d9608a8b6516d7192c2ec9193278d29f653f8a7d16d318ec32a46978d2e274a59cca7514e229cc2de8b3894ef2a3453b8a8f2452430254dca7f167229f254cc5bf0a162a6c54c8b398c7628b2537c3eb263928b60f88654822b045431a864525ee172c9e3895593a627744ea837503e243044ef4115822a09cc17d820b14f607c45168b6b043e077c59c895514dd2ce68b7867b278d2556139821f0a4a077c2858593167216c433d895496731a740d48b3916d212445b94b6b94f60bec51686978b964f1c34b4a6f951a29dc547837521811a5e2df8696945b07c45378a2d14e2044c2de8fde96c3031422b411584e6045433d85cb12ab193497c469793c227544ef936913ba069c4eb411584e60df408a821f03c2077c34e85d9035218d44aa4115842e1a5c31a86a90d0e045449a469786fa1a5c30d85b10d3a17644aac50b0b262da459c8b7316c21244546922914ed1a5e10b89550d2e0bfc4e98b6583e2278474189de92ab07c4343811527b625544a885bd1a4d2d7610c916b1d692106001924b1eb22cea3fad2851dd91f7e34c82df25c51a662e483e11cba16d428e8f368a833e842a0862716bd07c633481f113c5175e3968f9883e3175c34c8bab0bb2173c5ae87df16ca4bfc3fa84d303e226fc4ed89dd126a25a44ef81a30ae621025b2c7f523061f7a5afc4b707c2397463084ae96bb175c84587de8f2b29fc9158a9a8baf39b424187f50cd22dbc29a864b0a3a17645f68b7106fa11545af8b6b08421a643508b5d0cea099c17f85d71c961e546098b6496df142c2c98b6e9d2b000c99d91cf00493a0625a84d30c4e188425585a9175d39b63fa86ab09a644cc3ef4e418c5a38ce0018f229c4b000c26990671a7a2eba709c5d925a52ebe2698ffc95c312dc7084a8b9d2a4aaa456c3191755210676f91e7239120be27e8a9c8feb19ac4ec469986321f7a0f8c0030fbe181c337866b0d5a0bb418488770fea07c426984d909ae2104548864d0d42173c2ec85e1151e02c42bd900b036a22b20f8c66b03e221045488a8b0fea13043ef8607105e18943108699175e36f42d88e6d0b92491a417c66b03e2210454887f50fbe0c2417686ad0c0e19bc35085cf0bb210ec547857b201609fc720835083e31fd43ef84db105e0b2c0f8482f80060c2443b907926464674312901f04364f8a0f8c7df061220bc356848b16de)) (q (ReplayFast.packedGroup 6 0xda61b68368a2d70bc40b751558cea19e4127429981b603ea121c24305312af623284c9272d2ae655c8abc8323064c0c886a2a2870f3c1e88399070944ee91284e0a2430dd45275099a132093a43ac4d310ea162a169c2d30f9d3e1e66481271f0d41a65e090690591446631e863b141122d645a8f3f0d3d436e81d90daa20f01dc20a50ff951e06d41798350a1f7039416150f78c7a27d2878c037007605ba872d033059139e625e86b31cf13f7e33a8fdea1bf037c93250db83fa09ac12750d7818e0a4a866c4871e4d432e1d68ba6a15726d417e89c8a07340ec81c4a3b8cda28ea853c94d033a068c48f50a5831a4efa84cd13b04a52b4e2618ad2a123193419084d90d452b1682680b484a312d434340d78cda41cc06b8250957b2af4562508b83560d3a0f0c1e10b6941e631384aaa0ef0bd4865504d8132470a81bc65109153f267e487cea03f12ac33e862ca00f0c7c0585005862a0c5c0584ffd89ce063c2584feb881e4d8420a4fdf8d02145a7e3d24d23d13eee830843b0fd53ea614e830321e244fa078c4c701e1389625a8e249d8b132423282c1058a0bec0808ec4994f1aac6534fa589b2291a7ccc4d107c612aa7c6cbc105913dfe0fc929a8bcb10ec5b245e38bca178c0584ed3898e3a843a78fba8baf0a142eb83308bd3131c3178fbb0bd21d123e5c6690f9517ce7538a828bd317cc2f48ed29ef30c340584f7785de4afa41ec4bf107903ce08580f29eb712ec28b4f5785ee3d3603f84bf02d53c8e35981b318f13c662de8f2486d312fc1b44f138bb617740584f0d8bb6431421882fe8f231e4417f4f0b8c624152782c5c523b13bc618482ed0c9a41843f586b91fed3bae0ce938c994f329c34f4ed788824172768c09d015a06da538c5bf0b7a29c275bc0391ff1377e08e8a8e9bb73ddc1a74c9f8d5a0cec64f43ef87de37666ec83ed07d633326eccdd907e6333a1f7ccd11bbe0fbc6ed4eb18be230a2755d2831d5213642c54301860205b274dc6a323421a82741cea925f539b6178829d063248b491192109cb32a1420d4e158b0a36a26f9c645194e2a72402c3e1100937c67fa914310451a5e17b86969b433c641274c6197824b9a609c6270c564f3a189cc1314da02c40628f7e822b06348d3404f822a0c4c027830910ee0b2c6304d6d833e1b8208ac11513a91a96352864d227e418407084d9025d351e23090c6822b013c18981151a8e16742b6848901f224d45218d369a8f1ab4429859d120315b42448b6c8d4b134c352441b897a2402043c0c3010d000e001841a9943000c6504d3d80064fa2664c0032675329e0018d3c993f000c9ef4b8d80062e32630c00325610cf6001833c8267000c0994c1f8006329a609c003214d302e0018c1e9727000c75842db80060b6a5b9c00322311586001856096e3000c6054b6f800636825b5c00326992d9600192189673000c93c4a9b80064cb254cc0031a8d2a560018f4c9527000c9804a8f80064aea188c00306212a3600192ae9513000c8554a8780063322182c00306092a1600192269507000c9374a818006327a227c003089d0a8e00182a294ff000c8484a7d80063c1253cc003203d29de001900494e7000c5c94a6f80063e32536c0031f491af600186bc94d7000c7854a4b80063c4a524c0031e1902c600180b0948f000c70a402580060092189c9d5062626fa522c1a322050c4e1898a7b13ba07c42de87c30eaa24d446e80ef1d42275a521c0ef11b925461778950915b06741984313834e18d402786a91486214c52285bd14f607c43e1875513a607c41ba90c1062617644564a458c6a013c354885314f607c45498a710b7e1f0c3a2877b0f362782521c1a7009e0bc49308993863245fc2d18baa91fb0dd447e4991a786144a4c7ce331f39254e2df920892a308648bf494989a63e82480c0030d5648f23c8ce4b0add0c4e5398f47150d0b567d48bae809f275402781a705aa1e4418984b7129e191453d81f125e61adc3a8938912020db473489d6920317241f084b7233239d2189d06706251e464ee879113ae16f423081f1126a431c46e4791937e1e440d38a7b13560b5435486350eda4bcc027890112a213042c281f10e8a1ddc3cd894905f62eac2e791d50bf6264419384f092a3446c17d8949850e4ca2480c6a90c6a1db497981f11496264c82687c3087a1d545428fc71cd123c61f084ae8f23069c02782d513ba29ec2c285bd0c8a134c2c582fb03e21e444788a47120247344a848f18c8a134c2c582fb2716173c23081f120ba10f495681990f8e23c486389488f231914269858b05f61aa431a81f10eda1e44523873b131d1e462de938b03e211842e7905d26ea410216ac9d50f22069c16a84c11486254c4e94a4394f607c45388a93146711042df87c092a7161441489da85ab418416a479185aa1fcc02744b39ee612ba16ac9dd0b7a069c0278a7b03e20b5426987450eee1e6c25989dd009e0b5426984c114f607c42de86b70ea21d143bb89d31e8e2ddc54142d593ba16f40d389ab009e29ec0f88a6f0e8a1ddc3cd82d5096729ac52289e114f10b5653d804f1356069c4ee8a6f03e216f454e85cf0e8a1e6c16a8a431492161460d42d5809e26ac0d389dd14f629bc5198a6d0b7a07c43d387470f7a1c4c35b875122360bec1ba904108ea117c30a82d50222) (ReplayFast.packedGroup 6 0x24ea4accc030fd6173c352895b060e256487386530caa1ecc33686bb1482306c51a4959a0c2130455285bf12b1256e83084c11f761fac18786ad21224f5498e936d147e18bc32a860b0c7a492451e91a112b54db6440938ea63b0e047fb90ff00052c8e2de862f0ca61eb49b6862f0f5a255c82589ac8d4b1a944ca86b912d6255c4b646b983ca40fa352cc030d4a1fac35c8b229daf19b476b4b23932a173c4ba89b705064c7235cd0610fd6193432882ed1fee44fc35c80f92146121c59146a598061a944ca830f27aa1f9c51f8f368d4b300c18486a50fcf17643f352c38cda486a7ccd065097a3e6496153cf9d6a34e41f34c03980628942c389f312ae28029e4c6590f6a1dec09d4ddf86ea2802601c6511fe63c64601486584322d744328f77086a377a369c5cb04323e743698f1318594f0e17d85cf1eed4efe2e889ee9807163460189eca42f147490b53ada14624a48ae87aca74709ec1a8481b80ba0184257480f85ea4382405c81b10160bf4407539f85e245fa963ce5b00053e3614e8f8d05c947ae6fd91eb0b9e4b1a79bd1190ca91cc679b87310b614c76336931c9cf702bc73d539783f20b229c8c6272759496e7fb913f207643ac15f5187a4b63be415f4e83836612f48c38e82858f18bc163538f8d660c3c3f58fbb212243fc996538b861e193409952bb87864aea9c4c3c1078614329b6d04b135d4da62df93c8a6c30f845f684b71d6a4e0c21d80ad09654d6e34282569133181c44c535587c22fb49c18abb085e02d29a9d2ed078a22528e5d03b23950946359825097f32a84032899a8ab32fe42ac934e820f1934083534f816e0f2c027534d813e025405080a3213e218a267c0950142133a8ddc55123752e2e5c58d52a697017c02d809501424d4a99fca851c8629bc7ad527d8642401a7b3c4fb150a0c7c2c541078642041c1644dff9bfe013a2cdc59b009e49f47b38907009d25664ac845d12151e4628e8790a6470a1c991533b87b602c2953c5c1254d4ce62c289a6a65b17842ef80b0956b161455a4243806e090a552c5bf15494c8e1418988a64316fc2de8a4ca59f18ec967531d8c5e1e7a98cc1e51dcd15d61ba8574a54f0a0c80547a38f4604ea91fc44d26bd48f62c1923c92bb192c2e5851d0fe225749e349a38b7a268a8eac5c123a9390e5428e429c5719d471592a5254d483690686b69e4f48fc7934aa7816e013a3cacaa70f294c0632682c31df21a8a87ec1870d452f86098818d031e1a8a353c6a721f92ee65dc8be087170d7c1c5520986de0dcc4ac492d834a24b28f1c58d1c1d2d7e904840e934717044d1494989a63a044a48b5f23c54bfe32592c0a5f317249cc492d833a24b2979c5c10b7a261219cc1a506712b3e334866b159d4b9e31893389113019444452c3970602c2960c51d20062e942b452af81964aba95fc669247923fe2e085bd134d0f5e1eb8bac91fb23fc47e8902a5770f0428b4a618a4a2982958d04d09654abe9428294a54f42dc012529b950e390a46ac5c10b7a2352562c6e7158944ae895841694c338cc530805f22014a3e66484ac9e4349747904ded891a397a1efc52326320f7a55dc09b013a179a530ce330b56167c0508aba8d7f19a435f484b94c2212c6f783ad1bd90e5e1b0839727052a9e553928f15694a562e48f5d24de16c2947c36f06e62aaa553c37106e62a82482caa7120949e622685c9038144b62df85bd15553dc62df938e9dcf18c48964eb9a14e23ea728c5510b6528fe335866d147d2b367738acc9577148c8808e510bcd0f7e1ef8f5c932b17042df89948afb2aec2be934f09862b0a5e4cbc9120d31a675c8e5e97933dc41c14b99892231a25cbcb9703fe2e6254bc021070529d67898176920f315463583af18e9241653a8441152d0f5e9618bc881270f5c04948cb9206241c4828355119530b661685b2a4df09d410f5251a20238c461685231ca144062d985b500c238ca600cc1922023002927c56320313dc61ac8e5e9c07026c05581b89bff394c5f84dd381963dc22f6c5ed1c06374c2f88dfea4973cf480c8a9ca48f016c0308410a3df032422c50c7898e387a814c37323de40a236cc5bd0c6607949c886d9218d4816902810ea47b18cc3d3878706e614ac3099040805b15cc28d802ca46f193471247738ee6194a915cd49276948a618c93d4a44f19345d75225853a0f745415223809e278a90cc653233b1eb43d787832339414e02f805b20a51b7e25a86de8fb31f641b4c0ed06d1484602f805b04a9482687783c894a348dc528510f85ee01fc8874983833e260a4bfc28312fd480e7fa91e79046025c34b51e38c46162a8f0cbcb150e24728e7c1e512cd42ae8558a1e9487290c49a5141a28a29ba45ed1411179264e3418992a3570bcc8d551c98c824d5270fc63f233121d63038e1e8c4b189443a40a7831a029a8e1c5bd249d2d761778b5ca34f0d7472243dd896e0f727b0c0c91ec14246355909092c701544b146b985be1ae28d0c66d272d408e1659022a33b18c49ad4b6b80b62daa3c2c5850f0946662c2939e9c3f19bc70f519384fe4db283ec5cb269522f645e893e9827188c60948758c5621d4970490986e60dc44844dd180f60102529c7b70e5a1ecc35d828520fa4722528ca5314a117b62f68dd0a30f06cc25e929f01b64bea8b7ca7d05c5))) (q (q (ReplayFast.packedGroup 6 0xaa99ac64d061e461c83051918c46464291cc8a30ba24d92075c0eb1c81025e12a809704ad45867a8926d175542d681d8f5105c53a3e2c6857c921310e44844d2b898a3a3c41945eb8cd248e469585eb22c13f4625b894e9d1b3a347e8427784ee42d2998c18326f939c62e8863f098239c2746ce8d10654c7631a931ca1f743ec3165325a0ee2f2a98ec6a90ed93f968bb8fe523a14c6632486af0cc90b4e169868ea603128c270412d896e0f840964af988c619ac8be87c101520db457c50438b8215fc2e89042a5ff1704821d04323ad4bee26392b389de3f9485d503983a240e2952c9cb034a23a2951c5c11251405e14e901705c9394628e8ba51ca14a360fe91c70e09496e31989fa950f2a1c20a525199220f2a921d28524a147ce56b85951b5141d6774907523e53ea692d864f1f5140d62319034a47b19a4785522d83ca25a290cc69710460db41348f631795474e7508e8d22ed3c2e82086131e1544ae03b80cca1670bcc9c54e1d88be3872811c1e512e137be8958454934b152c85949058cd244c23cac1e5118d1df600f829f26011236246879506fa241422a8dee8d6f18c42de86b70efa289c9a491c2925f0a741819023227d235e4d288d7033e24ba8d9c6750d060d4a8cacfbb09c241826fec4df0afa1154482848b1bf9422e17a830d2115150e1b98542a323189c31593249293026c2e4894900ea0f84721515786e627927e4c6310ae93b3632084c90d7d39f62de923c947719a451d478d8cd24a32321cfc92299150e1c686431cd239f43a984c10f1a150c34f4e37853a1f4a711c6691d9936c6307861103e2455c2c18db08dcf3e845f68e5d25c641340c78002801b0f8473a8bfd252a003471145699e2615a22a1c5cf0a85111e2e483e11cea111c9c1862725c63e840c786e6852b0a5471b9334a20f17341228586a1ff085c3ef50f780be016c1294215842a46ca7b3d0910c9a3d9a879c05d00be016c986825487830f0420b50e7a66216dc2ed83668edf172c3b78f130f210e0e004801d07064a9285ac32320bd0f6625d92a307b202c2853c05f278142361c1937f241d404e25f807b202541de03f82f7097e3fd483e816a965b12fc03d8b2c9c533c4c60e4d1380fe0bdc2e484bf23ce1a5c4118ff502d6084c10b8f6301b60a5c67c90b508311f7e25c924d0fbd0e5e1cc83968bcb42346894309897e173482d82f50d5a415c4aa861f061238a4716807f1fea4bec06d85e520ee0d422f2d28317da1a747d043098d5a0bd4184922d232a46442f286a0a0fb036c9325079a4ca2ff283bd0570d461a840c7826f14923aa42538414979312345e4486590ca2e42836c3c3078a2f2a7e3c195031a3f1a834c71d1c61415678985c9200616c410d933aa00f12fc1f0811f095d3e1e06c91e89f07008c8364f37a4860c12793d32d1eed3c660f481329de3171498c4ce38226411a657ccaf0a7e338a741c1e31d053b5e03e83829d4714742e484b70a82349c1f083dd2772305472e8217004a2904789844f220d38fe2ec92fe9a774f343a24d2780fa0dec5fe4b5d8b9e4b4a2a0c3e11d6a2d743138540947f19a44cfc6311c7d22662e7820b2005161e2eb858713d9175e09985870bae163450c93a92791175e2c38d3b0b1a16fc2eb8a070c7a194c32a866b0cda2264355864d1d4628fc6938a53133d3a8e2c39229136d34ee2c381331395349e14e8e8291333c9451247278d561c9a3f1c63d0fc51c9e848864d265a1a7c85e84d7200d175e31787250e4e22643a245878b0e34ec0998ddf13e6349c14e83190fa6265449b89c113d625ac0d185d69a4f34ec69345879a76349c14e858724f641f47e187d301aa166c005818d025e4c2469c84d107c641e2693c5bd135a19b469389e69d071f4c75180d49bbf163478c4d3b9d0634ec2e1858d0266181c1ba89c312720c642c68ed71bbe27e491487e713ee19ac79b4ed784fe0a1406a896c9a77163469d4e958a3a2ce2741c58d0b86181c1ba89af0cda43dc32a4ddf834611047834d3b8b863c946ef86068d7307fc80545878b0e25ac69d86b88c13123c27146078c5e4864304860720a9396e33486b698373c946f2903e8d4f136c1f186a6921716f460d49099f060f22481c90b12260dbc48148fd921223f269dc5c50b8625aa60dc5bf13d9300e35592b29483002c520483d85ee20f2083c2a1020d17a632085e896d719ac8e94b238c6234ea54dc09521fd290604f8f86947b0c948534a359de244fa4afc66d21811f7e40d8e948a831f7c2a0417982f2257a4adc64121e51bee09b93b68d4b1bec053459b81862daa099cc03262e300c3f5895b04de3eec2c686a505ea19442ca81330b96166c54d81ab14de017c12a459ba0c64e3c2438c748267300c4ad87eb04de0c3c2c686a520c2193417a8293208a1b4406181330b3628d47418e5a946b0c3c32682f5053a44fc8e590688b37300c187858d0d4a0bd44ad87eb04de0a4c06180cb035e418432884b927aa41dc0b581230b2a121c88892651e4e166a4adcc030fd61764601858d0d4a0c3c356918f0fd631e40d586510b2a4d3499649599d06091c73c46a598061fac4ac86a512b60c1c2de85cf0c5e1764591863b143626e476b89ee92b7300c83084c10fd63eec18786a50d5a42449ea931d26da18bc9e686550c1618f492489b12342) (ReplayFast.packedGroup 6 0x18c492d4349939a23ac0d28a1a868f18ec8de9096866b123c26f430389061662115c6b30d0a0cd428941b98ac210ec28940e191fe1afa034caad21762aba020c069060e07a409985c9125e01042ca82ed1fee087414e90b501c20c0c0dc822b057e1b3c0f491d684572f0489f41b980d21634582406980820c1c49781e90b2a2b5c07d8c04808303847fb821b053a205c183913f06060bb449780690372010433d867305fe40c40f485db1e2604cc1158351231e1232115cc25016b032c20a4041860e193c28e81b90b1a01a4020931701c23fdc10e829d102e44fc18182ed0c5a03a40f481330b923054708909b09be3e345e090170aa20d24115812f013202d49f2834706f6105c8ba83d7122a31da1a3c02506be38aa115cc150b9203a408e822b1e26009403a9111002d08ae907807b21be105a0dcc92f262e0104034851d0c9e03847fb820b053a0c1c89f83470cea19cc316822b21be03e40a784171fe606e2115d13f053a147432783470ce618b4359892f262e01045678ff704160c1c181839b1f5214541a481e91f2a23fc33887110afa03ec6be822b11ad0e6e89f829d0a3a193c339862d01d201a433a82ff0d66010498b80e11fee087440b82ed125e047478981af02de01d403680c5004a0d2c1af8487079237f21a3c92f1fe60bb4181913f060e40c403480410a3a193c14e892f068e43ac9ab8e09059218b433d93b305fe1544594434785da0c0c89f8307206201a428e829d102e0d1c2e48c1520aa463c03a856119f10d1e98b892f00823fdc1058307037101a602093170c9e3fdc10d820b053a205c183913f06060bb449785a700d20d1c81880b103d238a478681330ae206e21a3d13f053a147432786730c5a03a485b804108d906e656785c71f2a03ec0dc89a71336265c84289a083730a0c70d40fba5fa25e2034cff7262e169c020851d0c9e038410e829d060e44fc18182ed0132027403486730c5a42dc1b38e09181606bc722801680d33fdc2d6913f06060bb4497868703d203ec787806881f702741768121231e06bc61280cb02de444407d9265179901a60f4809926ae01a42c681b916a22d3c5a68b150d16228a0dcc069017619a476593ad163502ee6f28a2480d307a49d980ba80834c5c28e864f1fee0a74183913f060624bc90f812b00820f842d68069095218b40f48587276603e405dcb151636379487640418c9e44fc095812907da458c14e88171fee0874664921f0a2a187422f851d262e038410d830706060bb449782cf01f2020c80b80410cea1acc1a3834905fe121c2b180bb27664a8c851858d183502ee69a8d2d1a16349468b8cf51a52109c05d40418a3a020c07c86871c2216ec2d181e90b0e4ecc24e9363093e09040dc804106fa4e241cd449f836a121c5d4449d86a20a4c0658c2b0a26121c5928fb51dfe2fe446043eda27e04a4327829d0a3a487c0708ff70436205c183830305da24bc255862d0cf619cc0f482ff262203e42468351184a292420a858727662c5458f8b2116ea43b41f6923a891b03e433d8a9314de10542c38401a7662b72070d13f053a038424e849f09421004327851d203d100633e830701c2487c176867715c224bc2ca8ad703d203e42c393b31a222cac35b90ec81c319dc18182ed227e03840a68351060e1a0433e8e790e3a214c815892f02a60484818829d03d22654099848d0802193c28e93170c5a2b3c22f836705fe232c2a89162919724bc18182ed0cee0d3c89f903124420acc2b183cb06da232c1eb88ec9197410455a4401a27e19dc18182ed029a0d4438e892f0b2a4332070c2ed060644fc1838677206219f43408ff704360a7440b892f146a3ea4875812f26ae382400580211d2a03843109397068a0a4c38e80cb270608441f384bb0802121c5f883c91dfe232a9cbc2ed060644fc1838677206204bc33e829d102e382400580211d2a3fdc10e90b51f1624bc8ebc59510c540c63689030a1db4bf44d34e938b82475a348ce9321da1a42968d2d11d594d8617691cb853a472c7c653558b2e420297fcf83279d4a9e2c692a6a41b0a1c90652a18c56188c9cb520d850626128e7d2a1137d46fe32482cca2a319a44518b189bf7131c9cd4b738c5a07540738b728e6b24d449b893b237e24e215ac279056a0aa42ad46c58d8a1cd434d85350b29298e9a381a5147b473c4e5494d929a28f40cf8a62987b016c0308414959b30f4621849117a12b062c6903e95732b3455c8ac0858f19a416348998b7a48323e8c4b70b924d849aa468da5fe226470d46439f8618a475a438f8fae3ab21bbc58306e237ec3ce8532820711848a8403188c218fc263914d0c861a343e787d10faa1d3c3ae877b1d4211f4278803102060e3c1bb51db898e11848a6868d0f9e1f543a7877b23b63a829c2c631270908ce11981e89f1310447c486e902d202029f6c54f20314fa616e9000a38f471c0ea4acd95722b329f1c283050e23220c3c1870312446a817d25d157640bc2f353e1869622d29efd11b1756136499653db84260952122c245052125fe143897e8dab02bc36a533182de4cc40b653c9a6fa02ac76a4c1998ea30641018c32952f002c54b53c1a16e0f9a9dcd25d21c54ede1368baa976f2ee41eb88731152080c0858bb6a7173cf480c869ea6db2fdc2938c38a67710bc54e402b84b2)) (q (ReplayFast.packedGroup 6 0x236c1d988e90b7a0a921f5c3b311be23a41a385c311da278446d82a587d60a941f644f3a2ce0c6414e861701ca232a1d9c3b311d20d1c47688ef0aea48c4475863f0ba21e141aa868f118e39342fa88da8767237447084f311be23a41ba843f0b0616fc7e6873907651cf6143873c89e713cc35cc8ed068e23a2279c8ef09e61ae446e88e911c219a473e46b991de238c3209231204a23ac26088e9233223ba2bbcce3098a3ef22bac8ef09e723a434492eb11c2239c1a390d911da237427985911c3e23aa279c8e111c6190434492eb1932239c474834711da387c47584f30eb61f3c423914d0712173c28e909c89e716f47e743eb868e23b44f084f30aea0d1c47685bd0aee120446e83eb11c24afc4774577868e23b446d84bb0d720a1c2bb46b98cd219ac47788e50c8a38922bbc34711da16f431885438ce23f5c396843d0662066497443eb8b7a236c1a388ed07d60d1c47688e311ba150c47044f3868e23b442288e687d70a944754347868e0fac472866b24350fae46d865107d61f6447788c70b8a16042bb828511be201488c860726ea40221f5c3471bbe23bc2de83eb12a213ac27943478b1a16f46ef88ef262e1fac47585cf0c763b0435c834687d7239c32887e107d623946ef88ef21221c9c4a488d887d7160441187ad07d523662bb88de904716f431887e38cd61d122bbc8ed0b0223843f188e28aeb15d447588df0b860a9446d45758c6215dc46e8575118e208c32284811c4a23940f2866b1131208e41188de8aeb237c2ba8823904623b22bac57711ba237c4a8857511b115de46d857711be170c9eb87830f3610fc143860093c30b2c3f593170d520c3c99a877d24d9269e25d939287d70fac329484589d6236c3188845118e17144d3900d05f62eac2e785d907da47524d3c8c711b60a14335866d11ca23648c181bb117a0a4459d484592a213ac2de84f28fb31f644764823a26a0dd447047d98b1a3b2c3d6866922ba231a3e0d2851e2d1ea60cc91028f1b08045bf47618f2a23a2390c0fb1b5d1afe78992d28843190426384610cd218cc89888190f1a1f0c35f87a902ea02f43b0842104ce2d6423f4697875e2e8207ac4511d4900d601a80db029e03d232bd113255517d617d82fd1c6e2362152c5d9054913ce46d84f311b10a965d582fb153a130432288e9054a237447085f5175e23943358e7c8beb237447090d911cd0a9635486352462238c47382a51d39150e32286a90a850fae31e88e2854b13cc46c8c9911c21f840cc88bd07d60bc447290e121d2049425c911123d24d7400f82a50b4e28d2279c8e7193219b43de8e0d0bea238c75688ef09e62f9a1f5c66b07d6239a279c1a51932238445e81990cda1f0c3de87450eaa1dec706879b0bea238c75688ef07d6206473488e501da0db427989e111bd13ce33687450bea1ef470688e31d5a23bc32286a90f363fd44638e75087a13cc39d43eb8f861dac3aa917d10660db407684c31dd2381c3e0811107a610f41f5816511be01ec03a84bf1f1117d6476858d1c1e23b22bac6491c9a3abc91885710b7e0e6c2ba85f5050e38f439e8a248aeb0e6c4e189cb139a19b42ba45f58cda0a1c71e873d14023f2451443db8cda27e41ba87c30eaa39a450243698e3a2c6a184c5bd0b8225d448583090b7a27ec5128fb10f5a1d3c1b490a31d42281a1b4cfb10f5a1d943a78639108a0bdc03f836914220b6c5fe85cf06da1c8470e846e86d3195c23187d8861316f42e0897512a216f44fd890b061217044ba80f900fe0da407c89a720f10c262de89fb11d20c244a08fb9140d0c262de890b108a27ec2e089750b7612fc17b807f1fea05b40cc818307b617d44e583090f420c022fac5c10b7a25d4422890b0b1a19643da87b70ef61cb419885f509ea2864393894906d10f6e03f82f710461a5c9ed80c714fa292499683db181e390c35681be8ee7163432c45458c761dcc2a24b4f80f2094a5a6c4bb22152cae5a78b51169a4b6c5954b4f947a0a1c5a74bcd83ca25ba5a8d20d169f0a441668c28969b1634595d32303d203ec14882cd1b452ca658f8a6c96430c7c3514b1f89a62ebc13d858a96371ab4149831124812c5618783508fdf1ab43f74acf8d0619d46ed91b2956b3ff426f4aaf80720e121ddc42b07752ab679f854f07a1244648881a3118129c63188fe2949706cc03f90772185232e3268e0122351c0638087da85b701fc5fe89a707c217345f6817b0b6a189c314861b0c42084c97188cb05b61092184c5cd0612255482d81af0356186c9968bec9493307c535891c9487186c5f64a35999249a401249a7824611ac971452b8a5a14ac0f192189343061c0df499b8b960bdc12b8e4700f243fa4cbccc9167125360f482911b51248614881e91b45245652189d4921f253475c48d794ee000c6ea48cb897e247452584aa902f039c8b245fd824a468a279c2fb0d461a8426085cf09e60c9c2fe47bf8cee19d417b8073266e2fca388c5cd089e2cb48f046cf889e247235bc19f1d19171e7a48f128b331abc28684bb0a1e066433386490cc64fb41cd837d17e207c4538938d137d15f66348906893f12046f943699422281c2318e0b0f5a1d3c3b28ea106d239a224ec4c70f7e4532246c90f08822482241c4a725b1109e2b98a1887db23a42b988ea85333f5414c816e8737) (ReplayFast.packedGroup 6 0x23ca46ec6690f9e1f5c4cf872d27622932441c9d3098e19a422184ef0eee267c4f645eb8bd2220c3348aab225a267c3bb917708422a822f4c4c70cd217a42f548db874e17448638031153d17d62fa81491da12366323922e918f16f44ee4845898a470241fc3e1156a3e821b8c37122ad209e17b8386892b12543b18a708fe7110c97d401588ca132498190bb0f9e1e0c3b280152385025e33a809718911fc60d292d08fc3187460945f5830617d23edc2f7169d1ade07786b68fb3172c9ed468f8c421a3a2d0c6b30b411f260138eaa8f0f031461045218a423dfa3c2c2f721e51d6e00f8a408e7306349f445db8bb63072398c66910311c063208ed28d9b189c39846b98cd62af234ac57316451a3e30d93908ca717047d143978a460e5a31dc51d14c1189601f88268b43026454d430789021f1216bc2d7058e189450c86310b7a0c1c56d89b485af0b5c1edca1d058e189418383db14364c5c50f869514310f6e16385350d72286216bc625058e0b5c7e88141141e24fc33585a1143e0c1c4da811307b6286c2e88ec914090f6e16390810b220f6a2d0c2c70c4a20fc2c9c2cb21650b5e50c89eb0c4a1e1c2e58585084e0b5c4ed44278b7e1aec3a3878719f60dc428c91ea85af0b1c1658e6f13f24de450d42c7800e27ac2df82c7136a0b5c50e862f20961eb42c942d785ae0b1c4da89c9084e286c2d08a1927961c921edc68f14310b5e16390ab136a19b400389eb0b7e27244fc86331d210b1e0038427143614744f585bf0c4a384c1778f9d1d6a086469c8a1f0b9e18ec1638a1d0c6a191c14e9167228e0d9a003c0070b0a2862003c9c9000e28642de82d7143a0a1c1ed84271436384c31242d7800e194c50c85bd1c1d001e50f863b000e173c4e482871d8e1ca435d85fb0b7a2862003c427143614744e4862525a6001c5f689b50416283c16b87150e4a3b1a16bc6691392189416b89170222044c302893f05ee3d3450c81990f91109e213829b8536287c4e4894b0c77189417d8e3721550f6e4da866d13f218cc8ad917926510a6e312895107b6287431d89b50cda0a6c50c43db9432146c3128951139216f4329828707da18c431289b507b61d148ee89eb0e4a14ac456893e8ca7189433689511369189632986251436287c4b983551431194e36689c9238a25cc2e086251436194c50e857f23ba1f6c50c46cd8e72276c36681f30c4a286c2bf8973050628649a387008d9b194c50e86cd0c4a286c8408667181a0ef49a381e91cc236b499a90688e730e9c312865326aa2872366c65305962872312c625238a194c50e8291268e07a475986cc8dbf137c5688da68d9b471450c8291268e07a470a46258ca628741658653143a1ac432386651cde28649a389a30ae218944ed468f93b639f44fc46538ca225cc50c85c50d1e2caa2c9c58d0b26194a35cca1b0d7216f43f585cf0a3618ec2c6900b0a8a1b060ff8ec08d7316348dc87ad0b7a4b144da46958b7a19447108a1c8d1f287402089b50cda16343478b6914351a3e2c693171e4a287a31ec5c91ce603145fe4625940a40a44fc45a18bb24ae45d545938c7a2812265c5bd1549073e33586710e3218349458fc50996073c36642958cf219dc14a457b8b821f0a283c3d7055e3132269d00522dd12ce36a8ed901963d8c53e916886271b547aa42d59a3e198469742999852198461a413f8ba215ec8c540678b06428a013c02709a61aac3f8402789a60a6488d86250dbe120483384b50c8a18d491392ad1d020b542b0813f0b2619840138683054e0ab431684a90b6e141c43140278532189436f8481096a134c956802720ce019c88d82d5244e3994355910b0626168491484b28b270a6431286df090228ba09fd229096a0a6491384d30c4a4ab403384af0b42442c2d692e108d618ac01390671cca1b7c240911b05aa02c406281651d0218d432280830ac2492c3f982f90d1e08841269033027d0b560c688f125e10a6631292ad0dbe419c848864d163e291c244420f995e33c2033c4d3096a10a421782d4804f03e401386230c32191497081510fe61aac25a83871655009e31292ad096a134c8338b1f175e009c25592e11706054452385a10d2a442c28585931609009e31292ad175e10bc58f84d30d561a8c09b86df096a4c14833861d0d7205440c6814f21c2291c5428561016202cc2d186c709120a6438480270e0630a45c28bf72326083c03346b98d56187431292ad175e134c3518137096a4c1436f87f3095e16b42d0869505ee05847ac86b908a61c2424486c10e070ab433088628d8330a45c28bf71e36083e3608703041e308a35ccb1f0c4a4ab425a84d3095e2e4c35586a31f8e0bdc5d787f30c4a4ab4217906709a612d48038457093e2caa312c6250d721652312d2270c9a419c31285df1651189635c92370a12489c26986ab226642443f984b5036e12cc06380c10c4a16b43638b2a8c4b134c3559133096a42442598625244e193491b87f320ce19fc17c93e1216e16b4126894924a2122235cc64d163e48dc28493d5244e134c355913321221fcc83384b50c6a12049258e810bbe4cb44a48b2914e629bc31284b30c5a16b42d0846b22161a3c1be8aa68d1f19845639033049a0be22fac1492281175e17983868aeb0fa42eb43ed91d20d1e15283b3068e278447642a58d72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3602886ef0d52056433a807900fe171e3a691550b8e1f7c36a83e68b8f01cc03f876702f6047c1f185c71c611d360a4815700f20bdc31a82170b5e009470b88168e93121461346ef82ae18d44134605845a1a1a29cc9610a71164e44b885b10f2222c1ba895e8a730384412822d100e4984178881f106219b4319805300ae194c2e08e1881c3038442788310c6a14e41168e790fed14e60a286ef0ea20fb483f8836828b0154029814501de0fb229bc5cb04323cda070c0e1109e20e44188fb707da03bc3fb8537028220b229bc05900aa1d3442140e181c2213c497881f0d6218d416b8855045a20dc407800d0fed083e424805300ae083c29c8ca9195616b429b8cb0841f21242c9805300ae33042d6820e8a73014c29c853b19ca16b465b459380b2014c7998cac85b31d2482440e185ae213c02880e10b26201a070c6350d5a08b440787f700aa014c02b83ed033e050c37686f30e2624bc40f82d90c0a0382470c55124d9237611690e091b7194459548d382220f4c32148c985ee12e44cd90f10fbd17e62fc921d09dd22f60f2858d0b8a40fa45dc30b1ef122562e089749107199c240804d112a05046e9481d89764b5a386c70d23e9028602f80610142028c21147f9819611542e68dee8f2700243c947f39de6095a3e5c0230ecd1e4e00d87808ecf172c29282170ecd1e3601282a3263d1e0634081ed24211d9e2d993c50b6d1d6e87c83ec8e970b5c15288bd033e24ca2bcc51b0af23bc2383d0a303ca24a235cc1ab18f11a7e07c80110ff23482311cb170d0d07460e88c088bef4d1c3b0819f01f917ce1e48dfe8af715ec79c45eb971e1e345be45d5850624a22c0c6350c8a4f822bdc4371e7e16443c9457781363bea249c4ff23dd116e6038bff0be22fd2223ceff07d9111628e854f09c616c21d0ce5f0742241a20fc6692085100e3d0870887bf19a43e58745210d00c626385d10fe64acc22090c700610e565e28c7308f2317a183c64d0b1505f632682ef23020c648bf9133031e4b1c35040bf8cda254a022c581144d001632684bb089a0e9c1f486ab004e13ac1db80050c3e18a404183070d461a7c81285130e723d4c153827b15ae16546b48dcf1a82378c6f3928d017e011420f8c0d088a096c0be874a860f001425d844d0d560c1c7ad839501820a7c15085c924f23a9c94d4395800a18a425d844d09ae0edc01388d7060e1aac7ad8f5d21de307c1e4840327a10c1e25d844d076e001430f86290106120427e8ad70b2a0c1c16682a712aa4d841ef8bc30b9217cc39343079a4235046c7810b07d9001625d844d072a1a0c61e867f076e1aac0138005060e3abc2409071204a15c40cc83410982135c5af836d06f615dc8a2845b251a4cfc9b290a307a616f486a84470f021e2c17d82af06321d8c3968be101d6117c1958493138d15de25d8683187a39640d8831f27bd116e0028307072a41c41a084bb089a1a0c2408b5f06f6409426b86ab0cfe30f41db8027103a4514946933f088e1a7418c82f902f607b41ab444797560b242d48082800b1aac1ca867f27c22b5c2ca844708b60db45d693b326ca428c184800488b711349a744478cfe1a0c17b8e7916550e5697c839507fb2b5c2ca8b04876f1aac26c90fd18050e5631a92f886af2e5c5cd422f8a9e3ce454e41a184de4eda0cdcb45168617dc59d4179830e3afa070c66d0af5024e2c291fc80c7018c45d88c90346234a031c92d130624aa024c91111e900362638669001a28cc00683e9088212742ea85d309d61a2403184df18ca123c070819f0342066c02484e7031e064c59b817916610126219843716ce2d8c02c804906ae024a070c68909d6018c00683e918ca110409b87071681018e2638b00801b220c2f5813701c20ff40068fe700c6188c3bb917711b6248a031c5c90d1219a427584b707c2111c3e8836d06f6189c31d8fa10eb62b147e88a6514aa16f48db400d9fce03841fe85910c8e17ac2e48f490a3a04dc167866908b60f8475193d31cba2e9400685cf041615ac1db83b5229a198c1ca87cf0d62018c385899f25e62614906822e88b703841fe85910c8e147422d81131b723b243b385cf0eba159c1c491c888b716442638669210229746b688f887fb131c334845b07fa18c42de899f0d721ddc277844313b10ff6070845b0aee191c2f585db0a3a1a2427584df0b920b3c26389dd0886256c24e84ef05fa173c3bb8117200616c412e87651ca6434c7288db914ba0b2c9ac83fd1bc115de44186230eee45dc46d8ac913ba2acc221857691b7212431885bd0d7210845584623910619a43b2899f1b722b2222dc0e10c6a17ac2e48137059e1a2427584b707c2116c3e886270c5218847d0904d1c723faa22dc3e1096e18d42e4851d0bb6191c373862b1fd6116c9f292b081c317ac2e488830bd21a242758a270a3a038446d84b707c24f4c37385cf0c3a188c3158feb087a127246dc5e9098e236c3bb9177124a18c42de86b91d0a2a42070c5eb110617a45138137098e190407088db0eee45dc49286310b7a1ae450a48db8bd219a43b2899f1b722b2a070c5c91e924f4c75185cf1f2a0382441c5d123a2431c3f987d50ef645dc01889128bd717ac44188db11ba131c33488e1033e1b8446f8aa891c3243446fc5912101237633488dd1d5a29344cf877722ee) (ReplayFast.packedGroup 6 0x7142d79164802f023c0488015000218d400b818b01e6045c322931d22361ce49e0411785ee062c08b805300ae429465a81bf21123b640ac41bf80ae014c0c5813518fa32fc2718cb702f711e404541599d52008406d8ed51fea0f9a08bc26f0d8d03ce000818b011e024417b8a9d01e63b9436340f380a6000402b8cc3011e2a7465f8091002a047465a40178c92023c04880150b5a2a7431a80171f5e023480081c5270d02360478a9d01220054000805500a6324c64a811d1915005e04780910b5a2a7400082f700aa014c04684bf2532005c6498c9519161a2c42a401785ee045c0bd800100a2060c08d8017004a00ec689408d811e2a740488015000218d402984e3217e0f9c9e0802102b204d494181bf0116073c5888c8319c2337423b80f3011a21ba079c05901e61dd4277823f110e22941f880a8839f022c029811d19ca11e464241bf80a6336466a8c7f08f2224c44e84c5112105660478a9d01220054000805500a6324c64a811d19160a9c644411d8d16022c45584c31149023e00a800100aa014c02b808f031e06544b18c870b5a2eac26f408f802a024400091f9011d02961538baa811f392431a89631d52400412f801f0c5a13840298059015e10ec21b851d011e2122048c001012201540298057023a3f72048c00100aa014c02b8fdd012218d4429800100a6015c05282df1966197c65e40a5842a0244052821b211209bc7bb40a58242000404882f70c6a214c2e480a517964784809803d012d029602881210e22029425f83fb0ff22e42052c5c900a2029467c4091802a000431a809102b219148d693c1043206fc16e818a82b3024400a80010c6a014c02b8159039e08640c58cbf0e720b6c32493c085b7000402980570852497465d8c97047b13b416b41cf8002005404881bfa4f63ddc2d492fe82b30154029805702b23f72048c00100a6016402b82191971023e7be81fd195900562fe80150002023c08f81230b9a0bdc028805900a6015c1f08bfd05b633e465c82751526158410b871104ae3e0c846408f87c2258a00ac2f70c6a005435488dc802b12e400082f700aa014c02b8825011e00540b58c872532322c2e3896300aa014c22083e323de323a047c05500ae148a046c8ab05fa26d200ac5cb024612e40008015209a023431392570b5e023a046c015209a027431a84b9104e172c091800105ee0144029808d24ae0f9404782170b5a00940488f75007a232406581bf0c8e097431682a9170906fe2e590ef116606fa048c3e5000212e42e5808f0b5a027431a882705ee014c5f993310f7e477c648809121de40e40dfc20f0cb60f242cb40918c6a191c12e862d0552334466985f11989023e17b825504a61c24998408d800212a402c80531711022e435889d05fa216a00ac123023e12e400082f7037e05bc38485cb04ae1f6414b400185ee18d400086a911ba01fc42188311072015402c866b1f1e18c43b591711059000603f822101160234047809100aa016402b8015047a000411f886f10fa227c4da85bf1f8a073c38b86031f3508fe02a805900a6015c079874307ee164c434423d91560d8444340018002468a00ac00100fe12e400a853100fe015402b85fd104a08fc2f78d5d1ad608f411b8273253a266a2f7c05500ae110444388591f8a1c643eb8ead10f108fe03f823f0882171e44382fd10b108fe17b863500aa016402b8d711aba08fc11b85ad21c2358c6bc85ef1ace19746bb45319fb240b49444015800201e403f863510fa16fc2fe84b911560054334886f00a2015402b89b51f8a1c643eb925310920f9428e899700aa015c10b8b330ce10056437805100aa016459a84b1095e11ac23484c10f1a18344da40018dde19d435480150002047c091807300f218ec2d885b7042e000c3ef4001802a1bbc3548149029e01fc110813700aa016402980570a6204d400080f30e860fdc43488870b27216443d8e7f1f8903ce02a80570e2603cc43688a51f8a2172079c7130ec6015402c8057092e12647d988668003022c000808d011e024402a805910de21f4455889f136a16fc0e78633167e2cbc0798b1c8a63005437786a90cea01e409084cb8c763ad21b0c05500b2014c452889d07ee1da4774401586c21bbc354815900f218d400a84a90fbe19240ea401589961bbc354836100fe01640298adf0a62005444388b105b30fdc31882d8802b015400a887110be228444b82fd24290056271823d1fb219d431a8057002a2124323851d21ce2dcc3a48591079500560f1863f00aa015c2c98015098e21a476d88588a6301cc03c8051023a048435f898f1e5238da00ac05900a6146c29883751116005444644cb8dde1aa41b0823d02b219d4039807900fe088431a808b011a023c048805100aa21bc43e88ab0996229c31885c7113e073c4da811d0d7e212400a88928b8f21bc02a8057249a049425487df220226d40ea85cf0c6e246a1b0c6ef0d5219d403f805100aa015c1cb836110de148e45584cb114e26d433486311fc10e5e039807900fe17f408e81210432035435f87cb0c76490a1b0c0510dde1aa40ac867500f201fc1b085c70d523f6433a839706b60f2c32d83c886c31bbc35481591fb219d40a482f70e9a008c010852307ca0d8475487670b5a205c86d85971109205e84e865d0cb631023b3ced922a9)) (q (ReplayFast.packedGroup 6 0x163416b86590f661ed435d877b02860c243269061061e13042fc845d09e210f449e81992649050e4b888bd1421012e4f48a150b1a19643da877b0f661aec41d864d0fd6012c2e783db24924a9c9c7897081af013c06b8149138d035e50885850b7a0a1c19289f70c66035c2c88a13028625449e689b31f9227a498e893d07220a6c24084bb0a85035e508832513ee18cc35486451d5e0fb416381a501ae26cc0be814fa04625320a4c30f21020b2c2c881458d521914351877d22c2461a0a1d27323ba271a08ec2991865045e178926081e717040d1914881c30384113822916a503865a382251691023e6ce9193044e368a046c58d2765022e402859480cb06944fc40598c6619c202bc2830d1901564f8894500ca25e2029ce0314d50056341840d261a41f40b74001800200543d68772802b0164029882d00aa150400a884280a7015c385808b00a608c440340578e16022c02980570119016602c8842811b194c40a40598e5e0164418408b800202343b9405980b2014c2e18fca80ab1d9402a80590115023641287ad1086010400ad3cb103d00060708825002a0004403408b811620e2000c00100a6015c142865302ce1ca4028c07b0661000600087f6802b015402c80510dda1d8c045801480a30144000805500a61fdc0a18145033a1fa2045cf8f093211944454015802a20e203dc19d07d9005600a8855109e000407080270fee209416b8f9303461bcc3958f9f1f261bd43bf911b09824aaa00ac01500a30384412401580aa015c02880151f261bb43898fc50de21d1c37a866900b2014c1fb807b10fe150442f407b8c620ec200ac0510cd2000402c8053002a15043ff82d91005005600080510ff600544008719071d014607088250b9619a4427805105de150403d887d114e170c318805900a61e9c3a383f906ea27e203dc4b52215014640f805500ae3f1438a872505fa3b1a00ac00101c2015402b87fb1f8a1ff2000c84f01c214e402880150c6a192414e807b022e000485b811c800301ec00a814f05be08b4412800105e218d402c80530116333c66b808d19360534343865f19cd023602c805301e5022e03d8015029e0b7c116808d04360144412800105e218d402c815702921a1c354829515be022c6eb8d8b064e3722045c0530cbe1974777839b01163bfc159808e8117015c3ee87610116235470d414f80aa01645eb81170c6a005414e8649216e014403d811d8b5e202208bc22d011a005414e864900a2000431a812100aa01648d48677097e045c9e08bd6822f0484005809d24ba42e40b240918c92472a046c001002a01ec028808d104a0164029809112c60b7c8f88cd7193603ce1938291198d024602a8059029e2f5a046c01500f60a7432480510c6a42dc2d7916724be11b203dc015053a1924028800105e218d4029805705d244bc171807b055a023436d93eb197a197c33088532782138c862820e811b0054178829d05c60004028807b055e0ba402980571702055c0a48635045a1a1c32f844680f70a7417882e9273e192431a805900a6015c6e08cb3216e13940a48dc5012201ec9af808c8123015c02c8dc100a632cc00b808d811a0b5a028c015024a000417886350c920a740e5805105d20ab410e91f703d618d402a805900a6023c32e90e10522169c5c5408f90c6023c2f54051853a0bc4028805500b2014c25c92cb024a0c5c18a8d6519120ba41f18a6f043a16bc9ae8d3c802b209400a800100aa015c40f88551f8a0bf438a8725065249fc1408813034a1f72047c2691dd902365ea8dc281171f7414287e4802f0ffc7ea4015802a005c0458a9d0b5a015402b8bce8117005c00a800100aa015c045818b011a023c6a280c1252e307a047c05700aa355c02a80570522355419382831019023600a8001002e022c34e805700aa357c046822d0b65023602a80570a3a149442490ef1ab214fc7a88d50811746b432286350b5a2eac0ca930125ed005e00a8645000218d400b85ad153a2eac94392f6802f00540458dbd0c8a18d4029805722362a740c681c519660a9c2d4862c802b1aa40008635002a005c046800100aa016402b8d5b04e6023c11681e0811f016402a80571ab600040468e7703be2e946a985d91aca35cc42486a90c8a18d402a805927c219846b7853b1ae90236000801500aa016402b8bab011a356c5d2926f0b4616ac6a981d30fea353c0ff8d60811b000400a808b8d5218d400bc15502ae181200ac6450c6a016402980571972258c00a911b1756097c2d185ab1e550056354864500a6016402b8cb912c618d473b92f703be4a1c6749313199e4f841578cdf0522320423c897f198d000631a805900a6015c00080150122023c00b8cb912c6022c88d8a9d25061ce407481a881170234000801712c6014c02c8057197202440458cd724e20cf2045c059002e014c000808b19da0054048808f023a33a2045c00100a6016400b809112c6429466b808d002a04d4640808f19d2022c23c8cdf19ce3e1466d811701e62ae208bc05300b2015c9c08cb881e7014c02c80571972158c2a78cad19d6149c65190150406331a046c0150122000400b808f131a014c02c80af12c604d46408ce9222a335c046843902f6337a046c05900a633a408e8cec802f024400a8635002e02bc05691ad086a0c8c079808d2002) (ReplayFast.packedGroup 6 0x12e00187ad0f661aec31786890e8a4674335800706e617ec4cc89c280871aac013864d0ee61eb44a8804b00861a8c2608765045216fc49b89ad13ce4ad44f440438006009c3b987ad12a2012c0c987b70e5a0bec021819904520cac9904193910208a2021c0270ee61eb43a789510d5619345f0804b0e4e064c22980c50ca203e424480430e69064e393809d004e012c2c386ab0c9a172c3288f8319220f9c9e385950325035e09e83ef1afe22fa025cbc30b961c9c03b84510382000c01387730f6e1cb43d6874f0b1a194412182fb0fce012c22886ab1eb6035c244404b804e1aac2c6800317861c9c22880770c9a1dcc3d6874f0f6e1cb42e581c12122026c721835b04860bec35086a30b5a16a43f3809d14f2094c025867f007e020c54190e484870db414c8199215e090a14cc36d08a2090c194827f2255090e4e18a5108dd08a63178d3a842b12ec1c1844d187907be25e8826839b19ac2618df926ee20620dac37d02fb05f405b408ba62e022a0d5c5bf0399023e6ce808f14d23312045c9e1011606ac56b830f036a000c356834d16b606bc32685d70f26327a0dac00305e606be0f48720835727842ca408b93c216543f585df20c2124c2f085df20c206245378341068a06ac0d7934d011606d499641af83d2413c7c187a10532172c3f98025007e0f420d5c5e10bbe41840c48a6f0c9a0d041a286ad09fa022c0f4904f1f061e842e587f3004a00fc0c9c8b5269d022e2f085df13c241840c48a6f15ae0d041a28003084a03ec6da8ccb10c640ec62d40538d4610ec35040298f4204ca001c02905ea022c356864d1f760c3c83087eb000641940d98f23008242440f78a8f03263c62001c02905ea014c001801b00121e04837400380a600a4830821503561fac0d780031f76022c3288a8d0bc642242ca813308b20a647c18c9107a2398c9a7421580a600a43f59061061e3eec32682f501161ab48318c7903de2d940c78f5702661e8438482430451014e3b987b50ef6418426080290fd60c3c7dd864d05ea022c3568f19008212fc16b906f00a631e40f78193897e0bd436883690d7a01d4770907a80a706642784029a62e19442ca805305360b1c3b987af0082022c34483a7000e18bc0148227262900a6830808b232a064c32686ad061e3a6c1f484c117c21634328832505e60d4407c8487042a350c69b8d99046e00a467742c7a62e035a14dc7730f5a022c3448053074e001c33582618c5e242c3a2405380a61faa04fc3091c1d014e98b92f5013e014c2c3826105333e0c8648f45269d09862178f1c80a7027c98b86510a16014c17992f50b9a09841a28b5b27320c0a130c0530b9a027c17990f704c238ec21780c921c61d0454c4261813e4c5c97a804f0ca241842be84fd0915027e13080530bbe027c2c38299209e2a3a14cc05305e61ab458a409f8bbe014c2e58261013e1ab41798299151e2c5214cc2f3003600243c08c3c84c3027c98b92f5009e194480c90911bd9027e356805305e6027c0f7c26f2745027e217805304c2014c179913720d60a6a029d2f50b1a41840f7809f0532014c81b81e91b3217dc6db429ba0c20c3c356805306a10a660f792f50ca20a640078bc9009d0a6602792f51f764c5c1cf865103de37b204fc1ef0116027c8ca41efa62e4bd414c801b001207bc822934c85334c5c84887eb25ea013c78c87ed074217845424261861e42442d080b120d6441c82d40b5951e0a3405a42158b1a37ac6a18d7b24d6371c06989b507da098422e871e816b136454c408b804e194410a858d016a12dc4aa848701162db205ac7eb061e085417980b520c2137426d80270ca21ab42c38f83209e2a3c1a880531922121c6ff8aad0be508560208f1920c213743f58215265a18f41b683090ee61eb43a7858d0c5e1d148ce866d0c2211bc51c421580ba017c9b941c58d5a4e720dfc1bf151d02d625c82f520c2137426d81c5016a1ab42e5905b20ae4cb418886a0816b418405a8f18838b418405a81c50b963c620e2d0610d5a06bc05a81c518f21a7425c8027101e186c2d88dbd23563c620e2c28d1e3102d625c82f509ba136c01386ad038a0f842e48e110bc2085448c80b1231e01d405a428187d624dc07789e484e7206c94742698c9a0c8478086a2847f1c344a942318cba197c63a422d85e2442a09fc5d10ae6146c2de85450d8204fa114c6a31d3644ea083c321020e232a113c5bd112900060008420844b0004209421588761a7479d420f85060a1c4c541e18b7a18c477541df87da296c0ce86dc839f135c46b41c594862b820dfd04f0f0906a6533912114ad06361b8936682af1a240ab418b831a063c88d417d8cc2056a0bdc5611529059e62f866118c5056650b8007074e05520abc9f7000e0dcc2de8583074e36c47854155a1024c5c2cb40d781f20012028c09b013a2a02025d15f0b0d001e50b80d713b228542c6800713d228544fb89571421001e0258a1500a224f400381551c16280a0aaca1513ee2cac3d687830b1a173403f82f71f56284430985bd0a55001e50a804b138e492474387b70e5a1ea402580070d562854028893d089a492474389c70b1a4c944b8864d14a501464e3828724923a1c3db872d00a1012e50a804b07da05549248e870f5a280c3c1874f02ae24f483f89f682af292c98b927282ab))) (q (q (ReplayFast.packedGroup 6 0x13ec1dc802f0ae203f4147842d0cfa1874632883f09bd03f610d802e817300bc2b8861b0c3203f2017c0b90c6a16745824029805200ba078c01b04062bb2017caef01e200bc09985710c3618640808adc826700442b8801b0c361864339863515ae02348a7856b085e0ab40fd82cd231e1ae405841018e6603f62b5821a805f00bc1dc8afc81e300bc05ccb05078a2bf2017c04f268600bc21580479f06394a014c03f003619fc33d81e91f0607b41c284090fe5006e014801b0c6a2402017cb0515ee0eac57a4029a686006e014800900be006c02d8c71208900a633e86190c3e19fc33986350cf600bc063804701f202e417083450676188c16082c3276609ac3cb8109003e00a42ed81fc8173031c1b14047805e22bc31a834505c500be017804715ce0b6c017863515de0b3407880fb020202e407e41018c6a165430f86731f761fac0df855104d103f616d802f0c6a03ec16680fd225a1654145828d008e15c413f867d0c36187c33f867b0c3a27fc4f891530f364da42fd86d31fa60b5c2e78c250b624d4c7cc816b0396120a07ec635144503c631a8137008e2bbc3b987ab0eb21eb43b2874f059a04cc0218337064a19f430c861f0cfe19cc33d861d017202ec31c817503ca2f349a0846101e20b5c95d935301ea130423f920b020203f44b841758c721dcc3d587590f5a1d943a78325026e19f430c861f0cfe19cc33d861d140e27ec23080f105ae4aec9a980f5098211fc9058101142203f6164826b1f3102e68368afc808f19f433f9345252500be16d830101f215c413f86190c3e18d457782cd064a0cdc1648bc115ba4ecc021877311461ecc35d8ae515e62ba4571817504c6011c09c86eb15d608cc2ba8ae701fa00bc110823715b20c248c580b90c010c0607c8635080207cc2b8827f0ee61ecc37f820885cb19f433f8bc11f0d0b8e0d988b885c302b405586190c3e0d1419d8bfb05850b6e58282c78c6a3fca11fc0fb15cd08b60468b12837b031c0de421b8c6a2b5a0f8c213250a1b1a0e5c02122220c020d3c0ef23a5013e91189d5039626fc0d389dd009e275c2de83ed043618d40f88d471cf224d20e5c9d5009e072c25d84b513b2118c4e981f122b227720e5c28713ae27541f681cb126a41fc85688ac8397069c02789d513ae1904192821b045a26ac8e7939b1dba463426487250b9e27643a7823f13be27747a393d313a502a626393a4809f0b5c02789e313aa0b1c16d89dd039629ec4ec84c508c60b840f8821b08c616f417189ab098a37e446980a885c70bf426280a9108a0f4c2e782fe85c3072c4ec89dd14f6069c4df892f210226ac11485bd2342050449a42c793ba072c53d821b034e27544b489d90b8a131416389bf125e42044d582291bf2044c57c8934858f13144ee85c503e245743bb8e99058d0b6e11f89de8397013c0e542c78002275a0e5c1cb058e27740f882d7137e068c16c42c78396069c49789e305ae0b1c4d541cb93ba29ec10d81a70c6a278c49a81cb0d62203a0e5c5bd03e226fc39e89ab03960bec16d85fd12d108a61be818d08aa08a492a42d985b2440a16dc6310b8a403216cc99f0e4908fe91188c7047d0b1e00689d6847f0b1c11f81a7058e15fc17986b10ba218fc53d82cb07bd0b1e0f889dd0af225a214dd2011c5d08fe4df894b05f638dc8e7421b847e172410d423f8536069c4c989e2843708fc4df82870b9625a411f89bf03e229ec163878914f627744b489d305360a740d386490d0616ec31a81f105c60b94105821b0b4a0444170845f111224d40e5849513b10b1e4ee858514f608fc4df81f1058e1a2c8ea42c794f608fc51689be8537172c4b4804f053627740f889ab13c636ec2e48725270a274a14dc23f137d0a669198daa847f013c4f189dd034e172c16581f1133e1f3c11f829901f224540f4922d1a1d08fe53d81a70d021a0c96b90810ae20b2c33a85bb03e20b5c11f89d28533069c16593a113ae0bec744888284c301cc03c8e37053a40147e18d39024238ca114d1b105ad064e5d690cb1745012e24089fb004e055c3358635064a1aac1f682870096064c9a089208327013c3b6837d06e230e2025c1e11271010e0218003009608a40c993a913964b3c51041938ca216340018b2b00860b5c025862f0b7a1dcc4a886070f5a1ed40c9836d133e34ec3bd8e750cda10f44d4853d1261064e2c381e30ee6064c3d642439cee2e9430b42298452013c12187730f6a1dec021804b00060b5c13089c3223e24e2130c773211e1eb2121c7730f6a1dec0218229009e012c00182d727524472114c04b0452161c0f487730f5a012c114858703c625440c9c1930cde09820c9cac1032627b2114c7730f5a0e9c3448805000e19ac31783090e89014602f80611eb9012e001865100962544595404b8ee61eb402589af0cda267c4fd404b80961dcc3d6862f00a2089c3a2866d136e22f44b2405180860b5c2e4858d00a2184430583090ca901462c6910e8097012c02889ac8097012c2c68957032716fc4db866d23c50146336877304c21eb2025c04b0cda26ba025c7730f5a18bc3a285bf0b7a2a7a021c04300960bdc02884bd20dd01464a89091004e0144393404b8006236a021c3090ee61eb4013862f00861d143358a108087010c2c687730f5a1aac013862f0096173c85e83191a75) (ReplayFast.packedGroup 6 0xd0c16343478c8a2eac2a3855101064cca1a1c2a70fcd0cf62e580a701160d0c071824d06c20d1a071c0a70116173422883430381029e04580e30116093401380070c8a0cf427e81b10b162a7405385ad0e062b3219ec08b004e191406684fb0b160d2c330833c86974c4c3e593bd1cc10cf673580eb855a218a025c04b1385038e228912b22be20ba045c34b01161a04342824f097a12ec85383692122038c1b584d7153a242419e40e38696429c045836921221a0425d8685049e12f41b18645018201bc07c80eb17560dcc08480e301ca16ac0934373811612ec25e834b018203e41b8ceff07d503ae28787c5004e191405380eb055e1f12075c2a70d9a03aa1b5c0b114ee47fa1b4c645018a13e42c58a9d085e49f21b1d23124ea0df45b08361a462013c2038027088a2fc21a5c08b097614041a58481009e1914357938b03690d2e04584f7262502de5d68697174d022e853808b00ee1c9a045c34b12c2120432286af069a0edc045851309ae0df4027817d2496191411680b726e219842ab8e6086bf1abc9b840b78c8a02dc2a78b7b10c5022e04593b4869b120427d80c52676115a05bc04f0b2e4e2c05b434b8d5e07bc85386af0cce0d2c0628726869748ac28b43438d5e0d0c02788d9049a0d1e81d8c00868b1a049ad4343874e0cf426b8f2d0f8a0d0c28e85d917560ab48944343880e0e9c2cb433d8b322a7219dc165152e41ea19bc5f121510cce01380068027004c75e41ef802607ba195c013104d0ad600982b48653004c8e340eb802603aa193c01321f50c5e00991908623004c807430980261c12181c01325190c060098e9485cb004c1c3425180260942171c0130ab10b860098e4085b7004c97c42cd80260e2a163c01312b90b0600990b6856f004c2a942a580263842145c013056d09ce0098e788107004c041426980262552131c0131821094e00988528497004c9c9423f80264dea11bc013066508b6009936a8453004c84d42238026157210dc0130ab5081e0098b388407004c37c41f58026451a0efc01325ed076e009876c82bf004c0af41d580263d020e9c013204d072e009925e8393004c71341c780263e9a0dfc0130999065e0098e5682eb004c0ed415b80260d2a0acc0131ff5055e009824a829f004c1a1414380260d7a09fc01303a904ce0098686824f004c316411b8c623c12087cef71261040616b8945137636e450540fd8552071a078c4b7000d03860099244805f135409382728037056c02740079422004c017801b000e038484082cb0d62422c49782f501e203f4080835312b208a2080c01b01c20b2c003804f005e06cc22a8aa3187d03f625f894e81e307a4811801b01c20b2c5fb40e181c2271a003c0f11422006c240866701c248c452f83a7000e00bc1aa8961130103c65088347074e001c3448ad1074e001c070801b01e229641658e6f1c3e2822078c0e1138e0e9c003801b059639bc4fb80f123b60b5a078c5d1142503865088157142e16f407092070f32383407882d7229a280a078c013050e006c0ab8a170b7a038490387a50e5a3b744d9802f0d5e214c4f489610b7a0384903879b02ae285c334938512e10386009828700360c9401780e10d5e07bc14881e920462fd2070c01b02ae285c2e88a1301c2164402785cf0b0a0a1c2de832505ae110c30087a50e5a3b744d992d3052207a481186de81c3006c0ab8a170ba2284c2e78585050e0c94017814f12c24b4c16b89b31bf6280a05cc26124f5006e508801b165602e450a8043142e285409f81e30b7a00bc17b87730f661aec2c6801b0c5e271c5098fd30e7a08644d940b9942a1dcc3d986bb0dfe1eb43c1858d003600bc59585cb0172271c509864f0a3a0a1c0fa85bd0c02081c2e78533087a07cc2d8856f06da2f2c27140b9942a2ec43b9401b8036050c50a401b802600bc9228a1500360f6a035c43f009d00be035802f054902361b9804e80d7280c01789c7127a06744fb806b0dca41fa035c6fb021d011600989a6805f28440178a150ee61eb40018a3f142d006e001801b142d00be0ac868905960ecc07c901d1739006e2f48a02802f10e4797401380d602340228017003619fc31a867b002607a4129802f15f62ba457580f1160a16741d3853503921bf439b85f1160e153c05c406b80362bb400b80e11dde074c0f6803f03d2088404680450c6a2bec5748ad915ea03c42f8806b160a2c1c362854f15ed0386022801281732bdc1c9869b116d004e017801315cd023631a83fc808b18d41fe802f058e005c5828afb0aa217c4583402f80362bb2014c5730089005e57e802f0c6a15b401780110ae200a400d861b0c32187c33f86730c6a19ec30e83b9077e02e40808133085e09e407e801704ae093c06281d901620a3c2d68219203e0dac58180e1089a14240ba8351011a04d408d858726a2077c116411b8cfa0b948d2408d8cf6006c33f8257002202340cb8079023600920bac0b9055a2bba046c63526a2023456e4017877202e400b8ba50c6a047e0208b2a81c318d47474017877202e40998279085e00bc00880290cfa19fc33d81751e9606fc07080c50f0e3f6400b80b10a12003c9ae811f247d06fe017858d0c6a4ce40174175805218d4021823e81c3006c0708b0d1612088c5854133877200bc2b8861b0c3218d42b38ad68203)) (q (ReplayFast.packedGroup 6 0x4782013c2ef22d2368200ec5cd0976065a00bc54b0aaa049a008c3130cce1672002c0050902013c00b802702fa0074002802b0902004479c8023001e012c73581e710c6493c1568baa8097001401584811e72003c0118f3d003a0044330855703010076013802b002e0014240804f02fa012c00e8f388097068401584d909ae02c40618027000a13f400b8481009e00440be8f3900424444025816501160222013c005004e12041be4027800a009c04d8017090230bc3934027800a005c2408c2f005613dc27e84d709b2009c058806700ea028c00a811719f20d6c9bf833a8147172407a406780ce022e0028661002207a407c8bf70e0e2e72033c00501f200ac00b8481009e00440f48089170e019c0c9408983d203e405b8067a1461c1c2c48c0480572a74322858b002e0014240804f005605f4322858b00ce0ab40028661011212043578e65002e00440eb837d0976144c71a886280cf399454e80270c8a39ac06b80890c5200142409327152e019a044c005090219142c58a9d061e3994008802700ce022473586250522035c7304089854e2a5c1664067800a120400b804f0c8a162c54e817d005719149f691891cd60a9c0ad4017800a0044013864509f6162c54e8089002e4444722802b0396049c38482a705723982015c0050902005c88884fb153a10bc0138e4501164dfc322858b0022077c07c8137011214042cf85250b5206fc0f58161082e115c0598703170a2fdc614802b1845005e00b800509f63994322858b0a1202940518645000a13ec54e842f002e019c008858b01121424240804f004e001c33586af069a44cc0b28135016a43e45dc8661241a16141eb40b591a2233c08188cc8147191400284fb002e39942c5850901460296052805b1ecd02960b2852f00ba2a12051c645000a13ec54e842f002e00442c580890a0214242408027069a115c0b781650d4a0bc43e48f8b0419019e8328a99018a4a7a00bc0110c8a001427d858b153a02242848481009e005c73582af07da0f5c03382ad10e5022e00284fb0d5e44ca00bc00509f62a7424080110cc2005a044c30f1eb1005e1318c290baa2e72002c7c5080e022c8488645014a2eac00b871b0212020c155800b0042151c0ea80050709005e0088667014a0a4488d808b2122005c06580b5018e12ec27c8089080e033405140b5819602945d584070cce009c3229145016a035e2a88302816b1f140528bab178e02d2065c0a517561f142039091002e12f40638bc70362028e6008bab23f6154405140c7814a2eac3e2808b002e199c00880270d5e145c7ac80c727c61d846d240c798023bfc8d382b4816b005c60040a58022199c3e282ad002e0a44600408b8f8a101c32286af011602d4052938a816b022c008866705221f1400b86af11b216041548c008117004433382912122005c35780470116013c46c84530896028c60040a5a4ea153c052822c814745840fb909e81171f1420383a718020ab415483470b2d012e013864503164c243e4916b025d005e0f48011802e022c00887c5080e009c357804b17562a7415684f91f06028c87a85cb05ca165c11d923f0b69012e0088407009617642cb404b802e022c827804b0bc23e92025c04b0022005c21786670c8a1abc2c585110d021a1482980b508a649f205ac011080e4c4c2cb40a797a61244628404b8022005c04584ff0a0a413c6f940178096004404584071f06028c00b8a9c81471abc2bd404b8022011c045803f03da009c3228328808f2fc41e4804e8023022c02385090a021abc0ab809901f2009c24084fb0c8a2a74217804f014e004433080a308ae032c518804b22662f845bc92091871028e0518046814f0df4051c5cd042a3d9a04cc2f7252500460238481009e0044851858301f2191427d858b1cd60abc28480e2802303e45d680110c8a011c27d858b09023d9c73582ad01f20044978817b10e5011e04584810132492c93a80468133022c240804f0d5e02640ab84bb0369026604580270c8a0ca4240804f02fa0df401f8a9709761734543408b8d5e022c0518099018e032c06180b501ae12ec0ed85cd0382029c99580f90902013c2c78597152e0424071c3d707d9035e05a84810116028c06180cb018e027404c864501c6492c7968e4b045a394c7a180212222035c25e8bf281af009c09780f70cc2035a07bc5d906bd038e05a8481009e022c05180cb036902d604580a30186032c063809d013202540d086450d5e106c7ad80b511b203dc45a83c91e2a42c407140f780421ee4071c10906e102d67ef86af1eb602d49258f2d06c102d602792e90d5e3d6c01380070cd62fc473380f7261204245bc8eff117e230408188c28147022c0d080a30cce0a5a051c08b01461a0434284f724222a7405a80ad16e102d63408685242206843228a991db202c2051c0b50c8a1abc05180ad09ae014c0bd80e30a2608ac17b8ed0816b120402781a1016a002400e8e5303720dfc22b817c837309a414b40b58342191405880b51db1038e7328a9d0c8a162c35781330902038c0588b6f1ffe300a071ca9d0c8a162c35780ad1ea606e2053c239046a080a045c6450116093405380e3131a429c04583450c8a093405380e3194e162c24f836b14fe300c7b3845681c7009c26c81ce814f0cf422980a7080e1f1407185970d5e) (ReplayFast.packedGroup 6 0x3aa2003c4ad000d0c162578006860712c4003430187c2001a16fc3e3000d04a60948006859b128c00342a389a2001a13ec4dd000d098e253800684c3126c0034257894a001a095c12b000d0496092800684ab11a400342518972001a127c4b5000d08be2c8822e83cf0a740f3424980b6098211dc6a90b0108e62de9206846b00144d0422b800a39b2103c207061108a62c286d883eb16f491e41e7a21a134a0dec0f922a106ae1508326818f21dc43240a5834606aa043c951005101be22082d6805304d409686691f2a1e9c0de80030b96021c014804f0b06109c0cb84b7045215041f083dd20ba10f401d40298052021c08185cb1f2a04b409a81bd018e01bc0c0873d03260bcc12880a4805304d409686691f2a1d143cd878f000607b4014863f0a3617447118899066e17ea063c087026a04b43348f950e8a1f3c0de81c10a82031c1ee8d2719923e842608301217607b2043c135025a19a47ca81bd010e08a41f0891d087a3fcc82e4087832e06f42fe81810b963e540968669026a1e9c3a387450e4a000c04385cf0ba207b417f83d303ca1eec1fa82d70be2038476e8192810f06f42fe8181025a3e54043813503cd06f61158007025a3e5433481350f7a1d8c2e581bd0ba207b40fa82fe8457173c0dec007025a3e5409a81bc845304b42e785d127a607b2043c0e105ae1104096849d037101be5ae82ef025a3e5433481350b9601bc3a282510f9e064c0dc8087230907d61e991270371079e39e8192837b3b340dc40a5814a0b5a09ac5bd0005035606a81ed00060604336857881ab08840f381810cda147471f85711f2a03ec02b40a1830219b43de87631c1a17240508007098a338c57c8102814302840f690c7037102869e985cf0141029600681b88147176432587ee814345340dc408785f60bf471b818080fb1b5c08180550326068c04381bd23ca3272037c2ef0b96086403780d524f6484406185fd00fa0284793932d06361a9c05840a1863a028a03ec06f24f6172c177921101aa08640508d39014a01f2050c19704fe077c00182190b9618a428e87d303da00a417d859b07c616d42e785fb0f361e648a98e0d1ebe04d2037c9510bfa08ac2e580a103c6000c10c81970b7e0bbc7ce8eb50b9e0f941bb8c91009e08a484c86c700de2aec06282a303ea15342af83ca8457078c00186290a3a1f4c0f682fb1d7604b2114c5cb0142086475a8d39014a1ad40e384a12345085e2c1804e842b03e40dd93a92146342a109cd890cc2365a101c97523b2272a08dc9c3023625b20fbc3c71096013a0f8c4610371048e09180068007000c5114101800604020d7c003035d0156001805483db000c51340fb800603ea034c00300d1079e00188fe83cb000c9a441df800644b20ebc0032765073e001916c8383000c42841bf80062afa0dcc003141506d60018aa0832f000c4f841938006273a0c0c003137505f600189fe82f7000c4c4415980062b0a09fc00315a904d60018ab6825f000c4be412d800628aa08bc00312f1040e001894481ef0b7c88b40f5a49a001a06bc29d024d02e625d82a4816b0a0c1438986815f12ec11440a585de0a345478305014704a4173409f8b96147410992850bba09f2021c1271a723ad41b382ef1d6a08640fa40038006010c2c68a250cd2027a03ec5cb049e1f0412a407782b20c02017c07705ad000e2c6807d12ae01f400185bd0cd21dcc8ad87ac8007010c00192c300fa1dcc3db872d0f5a163401785bd146e028c14e915b014a3a0c43a40a3808601f42c6802f12ae293a03ec07d005e279203ec07d01460a7405283810b7a010c3b987ad0eca1e0c2c685cb00823f0c05c85fd0222012c0f1800707a62e7c29640a38b7a010c3b987ad0c5e28ec3a2407d805e161c0f1858d10ea1dcc3d6862f10c101de75689e68077173420a8ed7081d009e10c8041004d00be3b987af014a000c01d802f0b7a133c06b8103000e12dc063807700fa1474402846b0dcd01de05280c7096e16f406b807d0016010c25b922519924b8c7d086e7107e3dec74f8621015e0c24164402f89761dcc3d687830b1a02942e685bd022e0bbc01781e3209e0924299836d014610642288726805f000c052811705de00ec2de87730f5a18bc9a5802f018e02d2017c62f0ee61eb42de8077097602942e6807d00160a8407a846b005e0f849718fa10602084c7bd869901ee4eac2da41178b7a12ec05285cd0406035c05140c7842e4a4201dc0030ee61eb43c1858d014a173417b807f1a2616f40f1852b0a6614641b681f1179620f47b1803b1de9000e00180410ee61eb42c685bd1e4a031a051c7730f5a163405141038c5e4c5207bc6210c9a1f4207ac62f0ee61eb42de80d71a7501f631787730f5a01dc3d986bb0b1a1734012807d1a760f8409684150c4e10f498d8bec80ef0f7469d402f801617341f08cc9005e390c03b83d881af1dcc3d680a50a82208c00340cb8be23732063d3cb1379029646d85bd014a1dcc3d6862f0082412c4b240b78956001a052c0a50b9e236c2c687730f5a17143c1862f1e320794296851917da02d63f18006814b1dcc3d986bb0b1a3a4a051c62f0e8a3c948cf409b86de013a045d0651175022625f82f5054901d609f81ec80cf43a4003404b824208642658eb50b6a1f6c28e92e480571fcc12b90130f42)))) (q (q (q (ReplayFast.packedGroup 6 0x162014c06d0219000e014817d1f2a015409a80c70d5a000c0c082ed008206e4081808505ae073403840038142000a014c02900aa031c1348f95097e09c2038c0f10549016640c8669025901560be80590206064c3198059026a021c02a811709820a140b480ff0372118409e807122b6029432b82d680e30164319808700e103fe3198087022e01542608135025a19a48ad8725023e3b7c09c8df901fd05a6319805900aa130409a81b902d22a2c16b4169814a206209ec1a305ae04e45b58332825f023409e405982d2031c0968059008204d47ca818f02f604ba0c7c169018e00a202cc193008206040be8dbb0e5a19a409a805882f71cf40bd4169808206040c98b2b026a19b47ca87c30eaa1d14392817d02d2078c6f880ed1d4206e20b4c16906da2f2c21e8f95026a3fcc767416980063fcc7274159860210520a7c5c90602147460a85b70b9e082c169411f85ae3e5409a8103034601a2051c0e9063502160518084818f047c336819702fa07c4063413f83ca000a09ec2171e1504c60d88bf2823f04c408f8180826325440c040539ed2014c19a412b86fa392c1ce8359007504a650484c915a5048e6bf83ec822703c4180840e821b0cdc16b40fb98ce124463640d58dc60432050c0d516560b3c0968631026a03ec16b80a102f903ee33680850a3a18c408b813501f63fcc02b40d5822e0b3c06a40ff866605f40dc80ff00522caa07fc461026a01b47da40c782fa4564001407b864e01ac3004069825a0b5c48281b880970dd434a40418082047a021c64108ce3efc8d7404192a20bc402080e1097a3d3c8d18125024238dc07b82dd0b96012c021831504922e4476a90f11c6630b4327807705820c6a021c5cb1e9e0e5c93d40418082094409282f10432190c19582e700c20b7c29b86b48083468c09681110082000c03d81bf1c3e3b245ae81ec8083000c0218041025a19a4318917280830444096849707a6172c020804a8087044409680c7053a13140da90110ed61f54034864f0a3a010a063c2190b9601fc25f825321121ad411b80c68187049412883048117231448f913911f50216042801d000607b4045811706aa04b2045cad70b2a021407d81e9022e0a0c0d791f3067e0b6a042c08b03da03fc00181ed03be2b5c07d8fed0b2a1e0c3cd81e9022e47b4061808481ff173c3f585d10259030e7268ad701f63012045c0e11f2a021a044c8fd120501b603680891c9a075a044c06d0116044c49481d70cce140c06180ff029e0d0404440c38d0601b40eb83270116044c333870703d22074061411380da075c333850326b1030e85181d706fa063414c408b80da075c497806d03ae1acc165808b069e0bcc38381e917ed022e03681d705964c6404580c3051a0c340eb82cb03ae192407685970ede0af43ad40c386160c34036808b05f6075c32482cb04fe0c9c00288a301da1acc95182931ed6030c089851309821a4c91c851d01061d6a089c2fb03ae192400288a301da093c098813d022635fc15e82bb1d8a24ea089cc99224a230a045c06d03ae1acc1658a31125202261418c2880db03b435981b3097a0bd494f811305961acc25e81b300da144c076929f01c209cc205930705ea1f340b4808b26a62f041f683d70112000a045c48925d90226044810b17ca149c5ee4089976a149c5de408580d6065a036c0ed036612f417a81690d664a7c04280c3231e0d4c0e2806d013a063c832804105620a9c12f82e1063a048a042c0ed036612f417a8169253e03840c786b301160a8c020830f00160224042408b811603840d986b305ea0d4414980ed097a05a40c7871d04e604a4137826b253e30945e0831d04c604ac31085b8825703b417a8169031e0d4438e831d04c6309416486290b7104a63268ec282270d4c09980c3048e2b3a080cc7717322f6a079c2f1024a0ba203ec571106a2b5a03dc1cf027e130c0ac405580aa0294081807b00f90296334866b066604b203ec0870202045a038c7251dbe045a02ac2d70206015404381a3014a060403e807101e6045a038c325022e0704334866b025a03c418383010b9204ac09480b7050a189c12a8f5d0b6209d410e932d10820094038841480fb040c16b81a3010e045c0cb8f910de61cac76f405585ae0c9404381170222044c3358285060e065c02a844100fa2d5c37b8b0e860f03c418083048227021c08b810305ae068c080c1352291029608182d70346021c08b81350cda412c33887250dea029493f812c814b19b416782d7034604d406a8197065a0a1444482d11f21021e0818135010e00a40c081010326412c39280a5068e19b409a830705f647341f640a5805209c40cb8103010e0604336810103264f643b184c1014a0b5c199811307aa06e21a3ca4505ad04061388087030204d4080904b0eee065c014906106663c2416b4101805207049c78087030219b409a87bd0ec60402138c087030219b40148103026a1ef43b1834704d203c40be811304e240421a3c087030204d41a3810320961c9416b8a4503250d1e0148087030219b40818135038212ec3558333003a064c0dc846523421304326830721222c8417d8a851321013e1d4804e86870eb4027433d875e013a19dc3ab009d0cde221804e86530e3402743278b1e013a18ec48f09d10c6e247846c8263123c098430f891e) (ReplayFast.packedGroup 6 0x75e88d8000839f000c75f41cd80063b520e2ce6b000107062038000837f425400041bb80063d8a0dccbab000106de00182f8836b120400041b38cc600020d7c65d0001067e3548000832f1abc00041958c8e00020c9c0031385063e00189c08303000c526417d800624ca0bdc003064505a6001829682ab000c0db4151800606ea0a4c0031399051e00189ca8283000c4e8413f8b22000209ec003052104de3308000826b000c4b341138cbe0002051c0010e662ffc618820518de1644051873320760934723816101f101de1358f3503f900f60019051007a437c03b40d58a3a049a051c003050e28f2021c251006b0bdc0ed816f026601e47fc402980064832003c029006a001c00183ed138606947d6877f0e5a49fc76f89af1c6e25b2003c3ed006a001c01480d512b6028c0cc84f50eee1dfc3b2872d0006271493f804281ab000c014803509d631ac24280d5138a131c27787770ef21d3c3ae811281ab31ac17e81348087000c1f684eb1362035449d81bb008504d61f68fad0efe1cb43bc875d0eee1d943a781131362035414388ad1275044e0008c3f0cc219042638e69108e0db41c483ca820b000c79040d5853a4b2408890470249010e0cf80ef1a1100d617d802912b6000c1f683391389001e1f680030052010c17d84eb12b603e40768689138a27d47d68d2b0eee094401a874f227a001a034c0032776270a021c00307da03e4076802900d2131469584ef13861dfc0d2872d24fe26bc14e82f1008627d2034c3ed01f204dc0768029006a01a405180d50006131c27787770efe1d3c3968ea113861fc40d28edf135e43444b640d581b60bf40d28fad1a961de408280d481b7000c4e240a38006256c6c981a5138901a60768029033204b201ac0f904a200a42758151006a036c034929324ca31ac0008c3f0cbe04cc2dd80a3000606940898bff18a6149c4e5412da40a13d2034c00300d1047e0018f6c80fb305c1008c6e80530b5c0148327022500a600080290d5e120446c807d023e12f4974850d03321304143812d0bfe2882096c2870b7a3c1a08fc001000601b407c84810d5e236403e80290d120a1c08f90a3144234542e892e51a65047e14386690b7a180408bd15b0f35044e0008117187d00a600183ed13864ebc08980f9126603bc0008029064e0b5469840298002000c357848111b227344e5807d0051044e00189cb0b7a000425e8c3f02260c9c08bcc6f0cc231aa089c00100061abc24088d90a1a273403e8e7080db01b449c41038b92044a080c6490001001e003830308663cea07fc00100060a8400f864903fa0b14933926281c30bdc12891e8818f06945f440b9800607a405d820f05222d2a057c00303d202ec10782911b4902a600189c1005e26b2051cb41224502560c4800100063b448a280050d5e06dc18e809506024cfa02cc3270b7e0162036c3ed0006270c14388ad0e4a27ec0f085bd0b0a4f2c334903d135e28044a89340809b00040528b9d0cc22ea2014c5bd1c45007631f8641141100360518124800702bc0008003009a279400e800d07da393416b802913e6476c73793be809b00040068149000202a4036800d210216440268a288153000400e806d001a393416b8441098e4bec5bb87770e9e3d1c46f8a2080db00040068e4d05ae110400e8a0125f6237c4fe404d8002003472682d70882007497d93a7144900a64f08000803b27d400189e7003a0dd4503401d8002003472682d70006279c2208667210200041e183c524a900560c68c8c801b00041658001001a03e4333848500da2e72006c00107da199c24280030d620bd407081b3097a02bc0268fc12216374c8498195001a006c95b8014801b10dc79c8f43222243e2001c0010282000c006800107da393416b8a0713f625040d38149144900360548003001a0e6c50389fb12ea289419385c10cd20a0c40c80291fad00360018a07144a007416b8337001a256c9e1849c81530554000400d940e250400689b68007000400183ed01f2393416b86670b7a02a405785850172067c0778b191a0a34841148e031caa0ef41e183c51a3a346c68f8d4712de1b0c4a78b7501e229bc35b8187141902e60008e6f1c9a0b5c49d8943218e05244a340af85960002054c001000624e4165800113ea0fb472682d71cde27f40548fe5140102a60a480008007085c0008667090a12ec0578005015202340018a00815f253c00040038cd216f4318934112da3b9c28c8002815300043338485000212ec03680050b924d6405780a914764d0472740a98b7a11d40fa87531bca48d2053c32718dd02961938bac80cb019448f8a331219028619d8c5c809f013c19e8343189d013e62c804f18c5021e0808087014203ec5ec40a1867a029a043cc6d067a315a00ac16f002a3ada042c125259101c600085710afe0b5c7358071141228a405489cc80e300042b885851cd6191c3328679144a272c9528a071fd21fc417d9017136d019648f8927098e2822024c9c300ca0122034c147037501660358ece80af084402340558c12159a020c0ab1d15000e33480568003000c096866902fa04d40dc80010206351c1f6400180aa0bd40be81b908c2000c0968f95026a396c3a8800100da1acc05c813f08e500067ca8003025a04d472d875d037219040be846105ae01a426380012426)) (q (ReplayFast.packedGroup 6 0xafa018c2fd04d1003669f8d1b199a3e046c34001800200c400687a10e121d6a006c03117c600045dd8223060a0034000803107da05cc620810100820f1461f80bd077a2efc2b8868f0c6243e461c8bf715e230ec79a81cb00660d64294841d1ede08849de8b85181a0fcc3d8825b04ca1e7a020d36d188900c60808347000203ec0a8868f03fa40ec00f8023053e0b0c09382f9063603ca00ec01f03fa0b9c1054001978200740188001066a010477c8efd00ce03fa000cc4104462f0400e803100920d7c1e28001188604a407a810901c20b4c10980b51b95012633b86791f0e022a018c00117820074620810505b609bc7b28185187e03d41588129019500065e0801d188201240008105068e087416d8f65030a29bc00f802101ea08443d080ff03fa366c93d8c0d042602ec2628ddc800303b400e800d011600040a9825d0062361c6c18d8d00ca083c1438f57035101960ac82f705ca094426282d68063088c182801d01da022c1af8c41078a30fc018823d1c3d00061828223003a03b40b2808b06be311c62083bd0ae6173c2e880310002019429f82d305be3c0c606408b8cee37da032cc411b1e420c86e4049809201942e7808b1a0a3cd438d80d901560b4c38481fd17bd022e620826f220a061415885e480cb019416d91051a4501966828d9106ca1c6a024c0310ba20b5c1f681a501b6476c0c9403185ae0ecc0d28140803b03e40a8801d0676341200ec30501f201942b98151114648e416b801d006236447f787a302a60c1c140403185ae01240188246801b088c620830506da0f0c1af86770cf200343b88291037a4304032c15126ca0d52006cc4104460f0c1af86790cee0db4182806521be0d7482f82fb011604540f6800d04ed022e3188151037a35fc2de90c101150196032834701ba0a84932875a81bb040411f40659882088c1e1835f0cf219dc33a83bf0202037414a906f00ca0d6c1758b2d01ed0bae1af8101070a00e4624830901f50a561b6830502a206f46bf82950c620d9a14acc41044604041e1869f06f60de407bca83047d019606e82eb1882088c1e1835f0cf219dc83781ed01ee087487c80650d9e0a5413540659882088c1df8c3f06da0c143188f71091a19a4032857325cd03de620822307860d7c33b867920de19d41df810109ce02c405b91b51e2a0c3c80b80f708450376080926501ba08fa175c22318820f0c1754367a1820192175c0ab02020b4c18482ea86b30d643ca4305940e0c146208a21020a054c51282d70ba20aec6c843059886289426382d6810f021c1824365815602b42f3435586aa3412042d2c9010a044483a4213827a07a49a382131b4500ae17b85cd00fe00aa162c5cd272909ae0f4876105aa368a111c4851881032e0658de884171e8473041818af227ba0acc34d098e084a097c5bd025d054e0208fda81f70b1415f829d0509039e07480e7024d028e0788158802f0aa400b403d807a028c2428c6a8143028462940a78552088a050c0a118dd028e61f803d014604dc05340a3807a2e9c051936f008e065c07c9111097a4a0428640a3832e4dbc02380a30d0214348888f388147065c20181950366011c2ab8c1717fe07fc618813d01f20bdc105407d8c5608b203bc19300af023404d8180807b00f45d38c17187e100c07c911117fe01f40ff81af186204f40ed90b1187e0b7c09f813700ad01c61ac8760807b2e9c0518c3f00ee0814135873317fe0aa40fc80f9222201c401e813f257a086c86f83ca807b30fc1568205037200f40a98251097e2f6419a80fb05be213201ecc3f055204fc01e83d1018f044c1954071a1ae4d1c3b080c704d1000e00180708093000c024421380064712000c21300010d8e0018da08237000c08d408b8006022a101c003040508560018214800b001400041a1834200021b0c003099d02d600180b486bf4b7400043598006298a083c10700010a6e14d800086ab000c4874231846200020c5c18b0001047608e8000828b0514000435380064aba0b3c1670001024604880008353000c0d44351800639ea1a7c00306c90d36001897e81ef000c07b434b800641421a4c00307490d1e00192968683000c998422f845e00020bcc00302f2000211dc23b00010cfe46c80008677000c3a543339052000204bc003012d083e001820e865b000c2fa4325800612ca189c0030625018e0018062852b000c14a432389e6000218ec54300010c565a68000861b232c00042358002000c11a430b800646fa17cc003232d0bd600191de85e7000c9dc42ed80060d22174c00327910b9e0018f1685c3000c4a642458006091216fc0030da90b7698e800085b7000c81742d580064f8a0c3c18700010b4e0018ed884ef000c13b42cfa2c20002165c00324050b06001930e857b4c6400042bb80064a92158c00326f90a8e0018d128533000c405429780064d2a149c00323cd0a460018c60851b000c768422b84560002142c00324b109fe759800084eb000c7714273800631ea138c003228909be00192de84d3000c51e42638006208212ec00325c909564b080008493000c7b04247800623da11bceaf000108a60018d9e843b000c92e4217a4c60002105d261000108169188000840347ec00041f5a3ba00020f8d1ad000107b6001919a83cb2a7400041e184ba00020efd0250001) (ReplayFast.packedGroup 6 0x1424283bf00ce019488890df2162013c992813d10c5006e000800502020ba40c38863055a006a032c001026e004c01f804300be019c115819f0202019400d82d30316218c0b292a90552013c0a1862706360e1400f8e2d080a4a52032c001055a0c7c03288630d0a12fc1738f1527b9019e002815101f2019a02fc001033e040415781910035010e0008013000a00fc09b805f05d2010c027888f0676017c0d082e7000a0ba409e8013033e076c17b82511e2a49940b7404385a60014174813d033e040431390df0106010c033c06721461614071406781162e5202fc001026e004c01f8005090a0efc0808863055a0aa402782010372075c0a190df04f2095c13082cd04fa017c14b80b100ce0544066912b155d019e17b81ec80bf000401f8013026e218c002804f21be189c02f822b03da2e9434185b680cb0004002819f055a218c09e82e9006a019201fc1e9002600140cf8485077e00fc1ae80670b9a1e8418d80f102ae028a033c013007e0d74648405b800a0ba40d082e702c900fe01f810100e900de0c989e5034a440c387813a802700dc0f48001026e016c01b813d00260f2c033886280bf054407c805e806f2544002803706760004037805b006e004c09b819f02023e0c0448233048a0f2c99588b48113000407c800502a2004c09b8b9505ae428c044809303361b8406d84c3020501be000805b006e004c09b806e8117001419d4089800a0b5c08790a30cda267c3bb8281067604ea037c00502a20f2c03380658676223a01bc0010026016c09b819f079600dc03388630656000400282e905a60bdc0cf81db0202094400d82a700ca067c0809111058e22d2033c001055a2dec0dc40658002001408082df05a60684173801b1ed2059415393dd03ca03a4171823a806f0004009805b026e0f2c0cf832b033e076c080868104a218247c193c71169004e000805b026e00140cf8179077200dc00980f900ca076c17b902d00ce100c4314067800203e41158101055a013c0eb801b01be097c13091e880cb000479a8037026e07ac431828f059d004e000803702f200140cf8013055a013c10081d70c4e0194115825f02ca03147ec84591c5a102c5d285b680cb000401b8013055a075c260804f055205e4002851500be433c19d8179000a2e5416b810f214619b4370405f809224a40318b94806f06840dd4013800205e409b80051152019419d8001026e218c0bc810100be080400981650316006c128809903d1004e0028101018a00dc22c82dd0025017e00082af00bd019608086270c56041c041805f976e0fb202dc0050909006e002819f0035013e00082ad056a06e2024c0f900920004185804f00b62ea409b8bac80b715c4029c237064d013e0a8833b172901261418221027a012485187070b0a09fc1704049844207a2019d1d905ad00860f48c00803b000407c829d036e0aa4155829f1dfe0544138821f003a172418a401d81f23bfc9b18ca512520d5a00cc001008e04dc02780a0801b10c4056809d0b922e32000c3ed009200cc00081c5001a04fc00e801921f200847b7401d806600040e2800d027e051418f8321003a0422024c03300020714006813f028a0c7c1908005043a29ba019cc410002071400683c5187e0f0c019805f00c2491c827834b06c237640478810806700cc485805307da012400081c5001a04fc0a2831f0632001433689b5050e06945aa81cd1679014e1f6804900020714006813f028a0bec1cd80050f8e069416b4049831e310400081c5001a0f1461f800500dd00ce00081c5001a04fc6208145063e0c8400283c50786040420881f1016200cc7b481e50b9216a4752808302a2048a019c001038a003462083c50786040a00dc05303ad006600081c5134a1a3a006c001000a088a000c01900ca03b400082bd188206d42cb80330036269400682df01161544623808908923ac461f401b97823d9408482d3009203b49f38c2917c62f44143813902f9003603280ed0002003405582d300b602cc00d82850eb5006e019806501da000462081b5016a3cc4033801a816b000415e8c41036a165c15f8551006601940768c471776022461b82cb017a0a2461440b385a603b413581e921f22fdc0d6870680b70404850400d8066310400081b5057a165c03280ed032e016c8a5800d011201145fb82530e0d022662081b506fa006c61c901b21f2022202dc033188200040da82bd0b2e0194076810104ee049c05a81fb0aa20ae4006805b039a1d6a006cc41036a0af42cb81fb209e07a479881d10442006c80d8a8521f20224006405b988e30dc5dd80b300be016c853808f053102ce03280ed000202c405980bd097a29b409890f904d502f603280cf02fe099c451810f0ba60bf4112819301de05f205ac89b057e09ec0bd4033988200040da82bd0b2e04042ab85490a9e0c5c06b808b03c23e0c73082d304ea00ca045c101062e035c05683510065006603280190001008600f810103a63d440d54019988206d415082bd0b2e1e8454b8019062e398410b82b704da06ec00d4019988206d454b82bd0b2e002c010801901da04040fd854b0aae081c00d80e500cf406c3ad4065800201945ce825501f1019609e804983d22fdc134828718510106046809b13d9000e0ed837c8003088c1f68001027e000c62240338106))) (q (q (ReplayFast.packedGroup 6 0x3c7c02e8307132a410401c405da67a1314261820d133900ee0008009068e003436581e910c600240a88025001a0bc43418ba50ac64cba012c001003a044c0998001032a009401d82a902b6050c027c3cb003100ee28f801d001206542b58399090900960008009001a07a41a386cb10c600040fc85bb001205441148347001a1b2c0cc803b004a0e6c0f4801300820b5c83984c101ea131410780bb17e900ee000800d00760aa42dd800902a206540cc839b0082013c06a82d700821b240f4845f20820db46e8938d003d013e0c9802322f50106009804e8073004c01c403b803a00240068199007649942428001073603b42dd80130796029c22f8041009f19a405c40418e8a3ed4392819300460cc201dc1950a3a072a006c00902a2003414e803b029a3f0a01dc001003a00240638150801b000400e800902a2044c0ed800c8073064c51d803905b22a7a01cc013147601044fc400d80120e6c0cc800d007600e2020c39b12a500ee334895305ad00e6009839b05ae02fc4de400d802627cc48586690f7a38340544009800200740898195046e13f428180091c9600340958087030600e40f78f728073000400e8195046e13f428180091c96003409580870dd2044c0cc829d038e0bbc0ad822d0b760a3409081250636029c7c682fb0cd60e6c01c84630082410201cc66b0f8e064a006c01d032a08dc0048e4b0a0613f428e800d00ba021c0738039053a035c0ad822d0636030c14640398a3a0654073847b0a3a06b40d8804f1e262e942dc400d86fa3e14617800c801300040ca8237003a044c07e801903aa0df40048039035a06c4001805e807300040ca8237003a00649b780fd062201840ea803906fa050c2818271009224a401d90d3039a0932030cba7175a0d0c5d1405d80ba0184043405f9e26094c960405ba206036a027c1950a3a15a201fc4030525007600e81950366065c33c86770cea0ba482c8151068e00fc027829300fe00ac201816d0306113a027c03f032a06cc0cb8151003a19e417a83cf07a20e648a18c91216201e404b403f832a06cc0cb82f3003a0ba40a8802b06fa07dc10e807d000206540d9819705e60074174815100560df40fb80a7183100de0889035024900c62e0917a80470a1c0c9401d803a00040ca81b3032e0544131821d068e19d40e0802301fa14841e783cd05ea03241fd814306f63c4408f8a891f2e2e942114023804606540d98197043a0544131834707a20bd40648f11023e32840ca80310c56185c96491bb258100c600081e9027a029c4314023876a04f460c8b7b0bd9007608081b3032e08741798c6b18ea0d0c19e8c5f1e5a3152005c0370016012400bc9291751003e334812e8017003c000800b004600dc0f4813d035e004c080862b002e02bc00e8c4b05924a842a882530486329422d803112c90076000803703d204f400e4017800200dc0f4813d002e00761568c00802f0004011813f05e611240d680c9001600dc0f4813d035e004c0808c4b059207ec1208a6d19422ecc6528298801f000401b81e9027a005c600400b800206bc01b8023001612fc0ae82a480170004060832d03d204f40d7810102a2020400e834f02aa12ec005800f059206246a480170f0e49da011c037007e008c0d881e9027a15c40278249077604741ca834c809f04fc1be80190aae300201fc1e9027a04fc080828d1e3a00741be822d003100de000813f035e016c01f828d1e3a04041be8019006e09c4009804e80b7004c0ed815104e20114027c285189601b45d480438026228c08780ef05fa05f201fc001004606bc0f74023827e008a01bc29d0459008e1798021821a31aa00dc76104fd004e1f68023046a03240cc80130036001416b803715fe31ac319801f12164e3200dc03f00460014174801b0026067c0ed80208047008c01f801b00263bfc5e0805b1802000415781d70f423be201fc0010046004c0028151007e0abc223403f83ae06e401f85ab00be3be400281510046004c223403f83ae013c02f803f25de010a02fc00100360404150828b0591013e0dc800502a200fc011801b0202189c31482c91ef6017c18687a1009217842cf85a906061a141b1813d1252018c6818cff03fe33f2021c00502a2008c009868907da01b419d8d811a1635346ca80ef01a100fe00d8101053a0c6419181b9059216ac6df402381f208ac01f80050026008c16b80f901da07040cf804f097e0a940b08065044e010a032c5c906020f04051404f807e001400982d7038215c4027866d136e26b419989ae809f004c011899507da0e6c0cf833f038215c4101811b066606044b5404387da0e6c335931504061d44419811a807f03e416e819f0656444400980230806058c1a28101067e42c417b87d9037622d40234023802607049b79111033e008c023822f037d008e00981c101f23cd4002819f0aee11542e481db0392087c9958596803f11040c7401b8002004c0e082ad0372238479a80010202004c0e082ad037223840ba81d7003608ac12f81dd03b2008c00f800506360b3413e82610b6e1a0c0f6401b80020ab41598101002607040dc88e102ea075c28a800502a205c470281dd03b2070c011801f0636012416685b70b9604f4031892919ee34046818cf31a0e034c16882590231004e0008137002600fc021801b00be) (ReplayFast.packedGroup 6 0xb5c26282510061006e0c981df049e012c0c7401983260bdc06d8d4702f9002e1438140800f0a1c0a3400187da002c17d8001000e01b400d8e370085001e009800b000e0b5c17d8019003e064c02081a50039007e009800b000e0b5c00c8101003e050426391db0c82173c2e8814925aa14740f985670712211c3af875d0dfe1de40a384ef0b0a17c4104401f8026002c00382d700320bec0d2801d003e001c16b84610016040426391db0c820bf474c85cf0ba21de44dc875d242e11f200fc013137a19b416c8a24803b0a74042401985f6283406d89f505fa06944d88037053a4b22003c0070202014a003c101046e065c0008007032603bc0be801903b60df402b4019827a0182003c197020206cc11b801d00160bec00082fd003e0024284800700d6008c00c89ad050e076c09e80468047065c00d810f008a0a0200fc01d00160bf4080823705f6000407683d71782007c00d90d1021d007e9f3805c803b065c00080ed002605044518101097a08dc143801d0012011c01a813c803b004c0a08287064e28345148329186a0b7c1d1802280330bc400e400b8026000400582d70032228c03680ef005224ea00cc0130002002c00c801f05ae009c0c980db00534c2c0858fe8804f19a40d28fe912de1cec31989f4803f25ec50081410b8218cc05c80328033004c000800b05ae03b417b801902820a1c01c843d088227cc25f807f068200aa00cc00b05ae007c21e8019264a0ba4015401f92b60ce406d40198882007c34889e68017002c08082370031006e0248928803304f4193910900c1002e00080ed0036002c4fa80db01de040400c893a8037000407680130282228c0808019897a04c411b8327050e30d4626826d02d1002e00080ed0016040411b80690012006a005c641000203bc2e5825502fa013c4a582871d8e24c49b2918d0e4a4e6c28e85cf0e9e13242d88301126e04047348237013500060148019009e00640058669000200a471b802705f60e6c0f180251d7616f40a482ed0f8d0096510894b028d002e0098a25001613ac0098585000200a45148a0102820694143802d004a27cc1748151007e3462005c001003200a400982d7145228040cb8045005a27ca000c01300520064000800b040a0b5c0d28009050e00942c289fb144a1c0450340258052006417780131a1a361407c82df05a60c940f3803d264a01cc220803b13ca3a344f94001864e0094000801518b1000619385cd014a00040e480f88033004c0808019046e0b5c00581a5008218cc026805b1362283439287230cda0bf4746874f1c1a254c4a58471005e28243058615029d013675092cd0ead010650089af0fe227d2005c101046e0b5c0148013028200c40208c75032608dc16b800b01b6476c2e785d10292172c195851d05fe076c02a82508083064c38080da80630b5c0c9805f02f9006600980290032064c0a083270062010407c80a48083065c012805680630b5c19b803d025a34ac22a82c105e60cec12882c4803300c4193805100320ba45f74031834a0b5c00cc197050e0134028804122220b7c1be83131ca60062014c031027a0c9c0f48051004a064c0a382690051018609a8283008d00c60098101046e00c40c980db026a05042e0873080630b5c0d28031140225ec5068b271dbd00c614382d7034a00c442b89f4806319a43198e97006225ba02bc19318b2076c02b405f834e036a02ec13d00a30a1c023404f85de0a740cb802704323f0c17287a1225e4c22023c327023901061938c35014a04f40ed80f880770494128816a80370c9c00d4039834a0cbc7d640278b96009a014c08d1b6500969b78bac800308c4000402382ce000200ec0910001006e2838000802f06bc000400d826e0002005c11300010026000800d001204dc09f800b06fa3152006c001001204dc09f800d00160df40238557003a30cc09e8e3506960b7c539809e801700040058009026e03e402480170002002409b800b003612ec0d7800d0a1a173404a401b82a2002e0008009027e008c54b81af03b6189409b936f00363d94005401b827a0b5400d40238002002409b813f001a011c2a78e4b182900360008009027e00342b8813700220df408e801d000204dc62a401d850e01da006c00d004a0072006c023001216ec006854f0aae065409f8790804700040049021087a04dc2b88199004607a46d28f0704d1008e00680230002002409f81370052023471d854f03ca083c064842b0aca155c01d839d00720d3201dce4b0fc202da01cc4c91be900960008009035e076a006c0c9001204fc2ed90e3001a007607c8001001204dc09f80c90bb615940d790e31c7609cc00583ec801b00042e4851d00a200240d78195035a094c0ed8a74801300040ca8199003a044c004850902f2073c12483490306003412984bf0a3a0cac2e492c106a60c1c0af901b03d20ee41df80fd0a42105c16b812724de0f4c22f805c801b0074004850905e900260048151004a0944335800d097e26540cc8013073600ec16b803920e613142319041271a06a201dc0010012003401283470d9605440f4814d053a03ac9644025801200340a88195004a1a0c178803b02ee00040048347001a1b2c012801302a20bc40ae803b01fa0874415821b05ae117c3418521043e3d2c1e98041029607a40cc804f06da)) (q (ReplayFast.packedGroup 4 0x7a4143800105b201c413f400b800604f40f48007050e000400693411b49000e2de8007050e000c33480010ae218c43cf85bd000618c400385cf0ba2002c39e85bd000e0a1c00186690002005c00686311c5e0bec7bb89ad13720cfc02c400b8006173c2de8007050e19a400080170c62076c39e8e2f00360bec7bb89308007000c000800b0ae2001c31882870b7a07d414d860f0e7d000e0058001000604fc0038a2923861e2c3c1872d0f3608e42e78ec705f63ddc4af89bc8017000400b801314020dd44f9801d000604fc514851b0b7a002c2b8801b1dce251c0f182a2803b19ac33680f1049626f200dc5bd0002005c00685710c62001c7eb82d9087a06640d1801a8007000c046818d00da0b745004003802616f40008017001a15c400e800318a9007650080f911462c947854019827e0002003c013028e001c0a08669032600042de8019011a04fc0a481171fe100660a385bd0002001c0a08019027e05248e1879d1fe100660a385bd0002005c0068571000e165c00480190f3601ec300818f087a0cdc00dcf5b05ad006600085710f061d3c39f861308de064a003c1470282001c0a486690326000409f812e800f051c14181350b7a004c0a0866907da00640058283050e04d4000801705ca001c1f685350002387c2cb84c10036) (ReplayFast.packedGroup 3 0x600140008019144100060018005144200244fd8001002e0034003800b0a2e3d6c127890b002a45f2005c00700020034010400787da0004006800700060a1c0028a210012005c0238beb027a00440ce81db12810016003800b05ae001429a800307362894012841f05fa25d402789b6801700041cd84eb0006001c2b8800d002e004c15d8215144a19a42e891d50f4625d40ed89ec800700040058003001a004c057400b800215c40018007050e16f4005801d001e04fc33486310f3e006c2e884bd009225da00ec6690b7a001c1438001001a15c4318831d0037001c3348003027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28009 : (runProg 6 (evenMask 217) (s28009,get4 s28009 0) p28009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4087 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1955,(R (R (R Z6802 u4 4) u44 44) u68 68),Z1955,Z1955⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7845 u44 44),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4532 u114 114),Z294,Z294⟩,⟨(R u20 Z1193 20),(R Z5672 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2285,Z6911,Z2285,Z2285⟩,(R u126 Z3207 126)⟩,⟨⟨Z493,(R (R Z4840 u76 76) u107 107),Z493,Z493⟩,⟨(R Z1579 u27 27),(R (R Z6017 u4 4) u68 68),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2491,Z7070,Z2491,Z2491⟩,Z3515⟩,⟨⟨(R u7 Z723 7),Z5239,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u114 114),(R (R Z6719 u4 4) u68 68),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2677 56),(R Z7430 u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4260 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z6818 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),(R Z4627 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5715 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2330,(R Z6949 u28 28),Z2330,Z2330⟩,(R Z3259 u125 125)⟩,⟨⟨Z631,(R Z4888 u76 76),Z631,Z631⟩,⟨(R u91 Z1598 91),Z6150,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2548 121),(R Z7135 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨Z773,Z5290,Z773,Z773⟩,⟨(R Z1815 u107 107),(R (R Z6740 u4 4) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2748 117),Z7510,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4290 u26 26) u90 90) u114 114),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1113,(R Z5566 u114 114),Z1113,Z1113⟩,⟨(R u56 Z2044 56),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4741 u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1389 91),(R (R Z5806 u107 107) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,Z3372⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4946 u26 26) u90 90) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1644,Z6329,Z1644,Z1644⟩,⟨Z2633,(R Z7255 u28 28),Z2633,Z2633⟩,Z3670⟩,⟨⟨(R Z810 u76 76),(R (R Z5341 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1856,(R (R Z6758 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7646 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4400 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5630,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3117⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z5962 u4 4) u68 68),Z1490,Z1490⟩,⟨(R Z2449 u107 107),Z7019,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3427⟩,⟨⟨Z695,Z5037,Z695,Z695⟩,⟨(R u65 Z1698 65),Z6622,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7347,Z2657,Z2657⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R Z5361 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1905 117),(R (R Z6782 u4 4) u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2866 117),(R Z7760 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4192 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R (R Z5385 u26 26) u90 90) u107 107),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1963,(R (R Z6806 u4 4) u68 68),Z1963,Z1963⟩,(R u57 Z2939 57)⟩,⟨⟨Z298,(R (R Z4554 u106 106) u107 107),Z298,Z298⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5678 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6922 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3211⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4849 u76 76) u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1583,Z6046,Z1583,Z1583⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3524⟩,⟨⟨(R u71 Z740 71),Z5245,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R (R Z6725 u4 4) u68 68),Z1765,Z1765⟩,⟨(R u20 Z2682 20),(R Z7446 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4265 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5411 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),Z4668,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1369 91),(R Z5738 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2339,Z6959,Z2339,Z2339⟩,(R u126 Z3291 126)⟩,⟨⟨Z641,(R (R Z4921 u26 26) u90 90),Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6162,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z7154 u44 44),Z2579,Z2579⟩,Z3617⟩,⟨⟨Z780,(R (R Z5327 u26 26) u90 90),Z780,Z780⟩,⟨Z1819,(R (R (R Z6744 u4 4) u44 44) u68 68),Z1819,Z1819⟩,⟨(R u117 Z2757 117),Z7520,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,Z5591,Z1119,Z1119⟩,⟨Z2058,(R (R Z6849 u4 4) u68 68),Z2058,Z2058⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z369 71),(R Z4771 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1393 91),(R Z5823 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2413,(R Z6988 u44 44),Z2413,Z2413⟩,Z3380⟩,⟨⟨Z680,Z4979,Z680,Z680⟩,⟨Z1651,Z6358,Z1651,Z1651⟩,⟨Z2642,Z7298,Z2642,Z2642⟩,Z3677⟩,⟨⟨(R u1 Z823 1),(R (R Z5345 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u68 68),(R (R Z6762 u4 4) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7691 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3879⟩⟩,⟨⟨⟨Z269,Z4427,Z269,Z269⟩,⟨(R u71 Z1158 71),Z5652,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R (R Z5978 u4 4) u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2453 u107 107),Z7024,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3446⟩,⟨⟨Z701,(R (R Z5196 u26 26) u90 90),Z701,Z701⟩,⟨(R u65 Z1704 65),Z6666,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z7360 u28 28),Z2661,Z2661⟩,Z3738⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5365 u26 26) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R (R Z6788 u4 4) u68 68),Z1924,Z1924⟩,⟨(R u56 Z2879 56),(R Z7767 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4212,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5391 u26 26) u90 90) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1972,(R (R Z6810 u4 4) u68 68),Z1972,Z1972⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z309 7),(R Z4591 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5685,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,(R Z6928 u44 44),Z2310,Z2310⟩,(R Z3234 u64 64)⟩,⟨⟨Z599,(R (R Z4861 u76 76) u106 106),Z599,Z599⟩,⟨Z1588,Z6089,Z1588,Z1588⟩,⟨Z2503,Z7093,Z2503,Z2503⟩,Z3534⟩,⟨⟨(R u71 Z748 71),Z5251,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R (R Z6731 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2700,(R Z7452 u28 28),Z2700,Z2700⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z5527,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z6834 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z4691 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1374 91),(R Z5763 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2346 u125 125),Z6970,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3303 126)⟩,⟨⟨Z649,(R (R Z4938 u26 26) u90 90),Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6213,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z7165,Z2585,Z2585⟩,Z3633⟩,⟨⟨Z799,(R (R (R Z5331 u26 26) u90 90) u107 107),Z799,Z799⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z6748 u4 4) u68 68),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7530 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z194,(R (R Z4308 u26 26) u90 90),Z194,Z194⟩,⟨Z1125,(R (R Z5608 u106 106) u107 107),Z1125,Z1125⟩,⟨Z2071,(R (R Z6857 u4 4) u68 68),Z2071,Z2071⟩,Z3071⟩,⟨⟨(R u1 Z392 1),(R (R Z4775 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5842 u114 114),Z1461,Z1461⟩,⟨Z2429,(R Z6996 u28 28),Z2429,Z2429⟩,Z3386⟩,⟨⟨Z684,(R Z4993 u107 107),Z684,Z684⟩,⟨Z1656,Z6398,Z1656,Z1656⟩,⟨Z2646,Z7320,Z2646,Z2646⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z5351 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u68 68),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 Z2830 56),(R Z7723 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3883⟩⟩,⟨⟨⟨Z286,(R Z4447 u114 114),Z286,Z286⟩,⟨(R u71 Z1167 71),(R Z5657 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6877 u4 4) u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z461 u26 26),(R Z4826 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u126 Z1536 126),(R (R (R Z5991 u4 4) u28 28) u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7036,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3455⟩,⟨⟨(R u7 Z707 7),(R (R Z5200 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z6699 u44 44),Z1724,Z1724⟩,⟨Z2666,Z7383,Z2666,Z2666⟩,Z3756⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5371 u26 26) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1936,(R (R Z6793 u4 4) u68 68),Z1936,Z1936⟩,⟨(R u56 Z2888 56),Z7809,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,(R (R (R Z6814 u4 4) u44 44) u68 68),Z1976,Z1976⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z320 71),(R Z4614 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5693 u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),(R Z6936 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3254⟩,⟨⟨Z625,(R (R Z4875 u76 76) u107 107),Z625,Z625⟩,⟨(R u91 Z1592 91),(R Z6131 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2507,Z7126,Z2507,Z2507⟩,Z3596⟩,⟨⟨Z758,(R Z5269 u106 106),Z758,Z758⟩,⟨Z1794,(R (R Z6735 u4 4) u68 68),Z1794,Z1794⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7484 u44 44),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4283 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z5545 u106 106) u114 114),Z1106,Z1106⟩,⟨(R u71 Z2022 71),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),Z4732,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1378 91),(R (R Z5790 u107 107) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2384 126),Z6976,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3326⟩,⟨⟨Z653,(R (R (R Z4942 u26 26) u90 90) u106 106),Z653,Z653⟩,⟨Z1638,Z6286,Z1638,Z1638⟩,⟨Z2620,Z7173,Z2620,Z2620⟩,Z3653⟩,⟨⟨(R Z806 u76 76),(R (R Z5335 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1849,(R (R Z6753 u4 4) u68 68),Z1849,Z1849⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7627 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4379,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5617 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R (R Z6861 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R (R Z5954 u4 4) u68 68),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2437,Z7006,Z2437,Z2437⟩,Z3415⟩,⟨⟨Z689,(R Z5006 u114 114),Z689,Z689⟩,⟨(R u65 Z1689 65),(R (R Z6554 u28 28) u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z7336,Z2651,Z2651⟩,Z3716⟩,⟨⟨(R u65 Z849 65),(R (R Z5355 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R Z6774 u4 4) u68 68),Z1899,Z1899⟩,⟨(R u117 Z2862 117),(R Z7742 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4519 u107 107),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z5665 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z6891 u28 28),Z2207,Z2207⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4830 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R (R Z6006 u4 4) u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2482,(R Z7058 u28 28),Z2482,Z2482⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R (R Z5206 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R (R Z6715 u4 4) u68 68),Z1739,Z1739⟩,⟨(R u20 Z2670 20),Z7391,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3760⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1949 u46 46),(R (R Z6797 u4 4) u68 68),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7823 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4099 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1956,(R (R Z6803 u4 4) u68 68),Z1956,Z1956⟩,⟨(R u57 Z2936 57),(R Z7851 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,Z4547,Z295,Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5673 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6914,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z514 u27 27),(R (R Z4843 u76 76) u114 114),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1580 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2493,Z7071,Z2493,Z2493⟩,Z3517⟩,⟨⟨(R u71 Z733 71),Z5240,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z6720 u4 4) u68 68),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u56 Z2678 56),(R Z7434 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4262 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z6953,Z2332,Z2332⟩,(R Z3260 u125 125)⟩,⟨⟨Z632,(R (R Z4889 u76 76) u114 114),Z632,Z632⟩,⟨Z1603,(R Z6154 u44 44),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7136 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩,⟨⟨Z774,(R Z5292 u114 114),Z774,Z774⟩,⟨(R Z1816 u107 107),(R (R Z6741 u4 4) u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2749 117),(R Z7512 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3831⟩⟩,⟨⟨⟨Z88,(R (R (R Z4291 u26 26) u90 90) u114 114),Z88,Z88⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨(R u56 Z2047 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4742 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1390 91),(R Z5816 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2402,Z6981,Z2402,Z2402⟩,Z3373⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4947 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1646,Z6331,Z1646,Z1646⟩,⟨Z2634,(R Z7288 u44 44),Z2634,Z2634⟩,Z3671⟩,⟨⟨Z811,(R (R (R Z5342 u26 26) u90 90) u106 106),Z811,Z811⟩,⟨Z1858,(R (R Z6759 u4 4) u68 68),Z1858,Z1858⟩,⟨(R u62 Z2789 62),(R Z7647 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩⟩,⟨⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5633,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z6867 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3118⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R (R Z5966 u4 4) u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2450 u107 107),Z7020,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3434⟩,⟨⟨Z696,Z5056,Z696,Z696⟩,⟨(R u65 Z1700 65),Z6633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7348,Z2658,Z2658⟩,Z3733⟩,⟨⟨Z864,(R (R Z5362 u26 26) u90 90),Z864,Z864⟩,⟨(R u117 Z1911 117),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2868,(R Z7761 u28 28),Z2868,Z2868⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1023,Z1023⟩,⟨Z1966,(R (R Z6807 u4 4) u68 68),Z1966,Z1966⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4555 u106 106) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1210,Z5680,Z1210,Z1210⟩,⟨(R (R Z2293 u76 76) u107 107),Z6923,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3231⟩,⟨⟨Z547,(R (R Z4853 u76 76) u114 114),Z547,Z547⟩,⟨(R u91 Z1584 91),Z6054,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2499,(R Z7078 u44 44),Z2499,Z2499⟩,Z3528⟩,⟨⟨(R u71 Z742 71),Z5246,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R (R Z6726 u4 4) u68 68),Z1770,Z1770⟩,⟨(R u56 Z2683 56),(R Z7447 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4266 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z6830 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),Z4671,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1370 91),(R Z5741 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2342 u125 125),Z6964,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 Z3293 126)⟩,⟨⟨Z644,Z4924,Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6163,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z7155,Z2581,Z2581⟩,Z3618⟩,⟨⟨Z787,(R (R Z5328 u26 26) u90 90),Z787,Z787⟩,⟨Z1821,(R (R Z6745 u4 4) u68 68),Z1821,Z1821⟩,⟨(R u117 Z2758 117),(R Z7523 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4296 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5592 u114 114),Z1121,Z1121⟩,⟨Z2061,(R (R (R Z6852 u4 4) u44 44) u68 68),Z2061,Z2061⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z370 71),(R Z4772 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1427 91),(R Z5826 u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z6990,Z2415,Z2415⟩,Z3382⟩,⟨⟨Z681,(R Z4982 u107 107),Z681,Z681⟩,⟨Z1652,Z6359,Z1652,Z1652⟩,⟨Z2643,Z7302,Z2643,Z2643⟩,Z3689⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1867 u68 68),(R (R Z6764 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7692 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3880⟩⟩,⟨⟨⟨Z270,(R Z4435 u107 107),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5653 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z436,(R (R (R Z4794 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨(R Z1499 u125 125),(R (R Z5982 u4 4) u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z7025,Z2454,Z2454⟩,Z3447⟩,⟨⟨Z702,(R (R Z5197 u26 26) u90 90),Z702,Z702⟩,⟨Z1706,(R Z6675 u44 44),Z1706,Z1706⟩,⟨Z2663,Z7365,Z2663,Z2663⟩,Z3739⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5366 u26 26) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1925,(R (R (R Z6789 u4 4) u44 44) u68 68),Z1925,Z1925⟩,⟨(R u56 Z2881 56),(R Z7792 u44 44),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4227,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R Z5392 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,(R (R Z6811 u4 4) u68 68),Z1973,Z1973⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),(R Z4595 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5687 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),Z6929,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3235 u64 64)⟩,⟨⟨Z609,(R (R (R Z4862 u76 76) u106 106) u114 114),Z609,Z609⟩,⟨Z1589,Z6110,Z1589,Z1589⟩,⟨Z2504,(R Z7118 u28 28),Z2504,Z2504⟩,Z3589⟩,⟨⟨(R u71 Z749 71),(R Z5252 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z6732 u4 4) u68 68),Z1788,Z1788⟩,⟨(R (R Z2713 u114 114) u120 120),Z7456,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5530,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R (R Z6835 u4 4) u44 44) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z334,(R Z4692 u114 114),Z334,Z334⟩,⟨(R u91 Z1375 91),(R (R Z5774 u106 106) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨Z650,(R (R Z4939 u26 26) u90 90),Z650,Z650⟩,⟨Z1634,Z6245,Z1634,Z1634⟩,⟨Z2586,Z7166,Z2586,Z2586⟩,Z3644⟩,⟨⟨Z800,(R (R Z5332 u26 26) u90 90),Z800,Z800⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z6749 u4 4) u68 68),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7544,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4310 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5609 u106 106),Z1126,Z1126⟩,⟨Z2074,(R (R Z6858 u4 4) u68 68),Z2074,Z2074⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4777 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),Z5846,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2430,(R Z7000 u28 28),Z2430,Z2430⟩,Z3388⟩,⟨⟨Z685,Z4995,Z685,Z685⟩,⟨Z1658,Z6450,Z1658,Z1658⟩,⟨Z2647,Z7326,Z2647,Z2647⟩,Z3712⟩,⟨⟨(R u65 Z843 65),(R (R Z5352 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z6771 u4 4) u68 68),Z1871,Z1871⟩,⟨(R u56 Z2833 56),(R Z7728 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3884⟩⟩,⟨⟨⟨Z287,(R Z4448 u114 114),Z287,Z287⟩,⟨(R u71 Z1169 71),Z5658,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),(R (R (R Z6878 u4 4) u44 44) u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3200 126)⟩,⟨⟨Z462,(R Z4827 u76 76),Z462,Z462⟩,⟨(R u126 Z1541 126),(R (R Z5994 u4 4) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7038,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R (R Z5201 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6702,Z1726,Z1726⟩,⟨(R u56 Z2667 56),(R Z7384 u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3757⟩,⟨⟨Z917,(R (R Z5372 u26 26) u90 90),Z917,Z917⟩,⟨Z1937,(R (R Z6794 u4 4) u68 68),Z1937,Z1937⟩,⟨(R u56 Z2890 56),Z7810,(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5398 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),(R (R Z6815 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z321 71),(R Z4618 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5696 u114 114),Z1235,Z1235⟩,⟨Z2322,Z6940,Z2322,Z2322⟩,Z3255⟩,⟨⟨Z626,(R Z4876 u76 76),Z626,Z626⟩,⟨Z1594,Z6134,Z1594,Z1594⟩,⟨(R u57 Z2509 57),(R Z7129 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨Z762,(R Z5275 u106 106),Z762,Z762⟩,⟨Z1797,(R (R Z6737 u4 4) u68 68),Z1797,Z1797⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7491 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4284 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R Z5550 u106 106),Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z342 7),(R Z4734 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1379 91),(R Z5794 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2388 126),Z6977,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3335⟩,⟨⟨Z654,(R (R (R Z4943 u26 26) u90 90) u107 107),Z654,Z654⟩,⟨Z1640,Z6307,Z1640,Z1640⟩,⟨Z2623,Z7179,Z2623,Z2623⟩,Z3656⟩,⟨⟨(R Z807 u76 76),(R (R Z5338 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1850,(R (R (R Z6754 u4 4) u28 28) u68 68),Z1850,Z1850⟩,⟨Z2772,(R Z7633 u28 28),Z2772,Z2772⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5623 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R (R Z6863 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3114⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R (R Z5957 u4 4) u68 68),Z1475,Z1475⟩,⟨Z2441,Z7010,Z2441,Z2441⟩,Z3422⟩,⟨⟨Z690,(R (R Z5023 u107 107) u114 114),Z690,Z690⟩,⟨(R u65 Z1692 65),(R Z6562 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z7337,Z2652,Z2652⟩,Z3718⟩,⟨⟨(R u65 Z851 65),(R (R Z5356 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),(R (R Z6777 u4 4) u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),(R Z7743 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z291,Z4523,Z291,Z291⟩,⟨(R u71 Z1175 71),(R (R Z5666 u106 106) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2209,(R Z6897 u44 44),Z2209,Z2209⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4833 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R Z6010 u4 4) u68 68),Z1553,Z1553⟩,⟨Z2485,(R Z7064 u44 44),Z2485,Z2485⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5207 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,(R (R Z6716 u4 4) u68 68),Z1751,Z1751⟩,⟨(R u56 Z2671 56),(R Z7393 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3762⟩,⟨⟨(R u91 Z961 91),(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1951,(R (R Z6799 u4 4) u68 68),Z1951,Z1951⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7828 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4190 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1957,(R (R Z6804 u4 4) u68 68),Z1957,Z1957⟩,(R u57 Z2937 57)⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u56 Z1197 56),(R (R Z5674 u107 107) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6916,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z519 u27 27),(R Z4844 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1581,(R (R Z6022 u4 4) u68 68),Z1581,Z1581⟩,⟨Z2495,(R Z7072 u28 28),Z2495,Z2495⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R Z5241 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7442,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4263 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z6822 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),Z4647,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5732 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R Z6955 u44 44),Z2334,Z2334⟩,(R Z3261 u125 125)⟩,⟨⟨Z635,(R (R Z4892 u76 76) u114 114),Z635,Z635⟩,⟨Z1606,(R Z6155 u44 44),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7141 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩,⟨⟨Z777,Z5296,Z777,Z777⟩,⟨(R Z1817 u107 107),(R (R Z6742 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2752 117),(R Z7518 u44 44),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R Z5588 u106 106),Z1115,Z1115⟩,⟨Z2052,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2052,Z2052⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z364 71),(R Z4746 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1391 91),(R Z5817 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,(R Z6982 u28 28),Z2404,Z2404⟩,Z3375⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4950 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1649,Z6343,Z1649,Z1649⟩,⟨Z2635,Z7295,Z2635,Z2635⟩,Z3672⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1861,(R (R (R Z6760 u4 4) u44 44) u68 68),Z1861,Z1861⟩,⟨(R u62 Z2790 62),(R Z7649 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨Z267,Z4416,Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5638 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R Z6868 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3119⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R (R Z5970 u4 4) u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2451,Z7021,Z2451,Z2451⟩,Z3439⟩,⟨⟨Z699,(R (R Z5194 u26 26) u90 90),Z699,Z699⟩,⟨(R u65 Z1701 65),(R Z6639 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7356 u28 28),Z2659,Z2659⟩,Z3735⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u117 Z1914 117),(R (R Z6785 u4 4) u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2869,(R (R Z7764 u28 28) u44 44),Z2869,Z2869⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1044,Z1044⟩,⟨Z1969,(R (R (R Z6808 u4 4) u28 28) u68 68),Z1969,Z1969⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z307 7),(R Z4559 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1222,(R Z5681 u114 114),Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u106 106),Z6926,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4854 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1585 91),Z6058,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2501,Z7080,Z2501,Z2501⟩,Z3530⟩,⟨⟨(R u71 Z745 71),Z5247,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R (R (R Z6727 u4 4) u44 44) u68 68),Z1773,Z1773⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7450 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4271 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,Z5521,Z1099,Z1099⟩,⟨(R u71 Z2012 71),(R (R Z6832 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z331 71),(R Z4686 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),Z5745,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2344 u125 125),Z6965,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3294 126)⟩,⟨⟨Z646,Z4930,Z646,Z646⟩,⟨(R (R Z1630 u30 30) u64 64),Z6166,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2582,(R Z7159 u44 44),Z2582,Z2582⟩,Z3619⟩,⟨⟨Z788,(R (R Z5329 u26 26) u90 90),Z788,Z788⟩,⟨Z1824,(R (R Z6746 u4 4) u68 68),Z1824,Z1824⟩,⟨(R u117 Z2761 117),(R Z7524 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R Z5602 u114 114),Z1123,Z1123⟩,⟨Z2067,(R (R Z6854 u4 4) u68 68),Z2067,Z2067⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R Z386 u68 68),(R Z4773 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5827 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2426,(R Z6993 u28 28),Z2426,Z2426⟩,Z3384⟩,⟨⟨Z682,Z4986,Z682,Z682⟩,⟨Z1654,Z6366,Z1654,Z1654⟩,⟨Z2644,(R Z7303 u44 44),Z2644,Z2644⟩,Z3707⟩,⟨⟨(R u1 Z827 1),(R (R Z5347 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1868 u68 68),(R (R Z6766 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u126 Z2818 126),(R Z7694 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3881⟩⟩,⟨⟨⟨Z284,Z4439,Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z5654 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6875 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z440,(R (R (R Z4797 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨(R u126 Z1530 126),(R (R Z5986 u4 4) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,Z7026,Z2463,Z2463⟩,Z3451⟩,⟨⟨Z703,(R (R (R Z5198 u26 26) u90 90) u106 106),Z703,Z703⟩,⟨Z1712,(R Z6694 u44 44),Z1712,Z1712⟩,⟨Z2664,Z7375,Z2664,Z2664⟩,Z3752⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5367 u26 26) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1928,(R (R Z6790 u4 4) u68 68),Z1928,Z1928⟩,⟨(R u56 Z2884 56),(R Z7799 u44 44),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4231 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R (R Z5395 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1974,(R (R Z6812 u4 4) u68 68),Z1974,Z1974⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4598 u107 107) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),Z5688,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2318 u46 46),Z6931,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3245⟩,⟨⟨Z620,(R (R Z4868 u76 76) u107 107),Z620,Z620⟩,⟨(R u91 Z1590 91),Z6114,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2505,Z7123,Z2505,Z2505⟩,Z3591⟩,⟨⟨(R u71 Z751 71),(R Z5262 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R (R Z6733 u4 4) u68 68),Z1791,Z1791⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7457 u44 44),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,(R Z5536 u114 114),Z1104,Z1104⟩,⟨(R u71 Z2019 71),(R (R Z6837 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1376 91),(R (R Z5777 u106 106) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2377 126),Z6973,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z3315 u120 120)⟩,⟨⟨Z651,(R (R Z4940 u26 26) u90 90),Z651,Z651⟩,⟨Z1635,Z6269,Z1635,Z1635⟩,⟨Z2613,(R Z7167 u44 44),Z2613,Z2613⟩,Z3645⟩,⟨⟨Z804,(R (R Z5333 u26 26) u90 90),Z804,Z804⟩,⟨Z1845,(R (R Z6750 u4 4) u68 68),Z1845,Z1845⟩,⟨(R (R u117 Z2769 117) u125 125),Z7559,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4311 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z5612 u106 106),Z1127,Z1127⟩,⟨(R Z2077 u120 120),(R (R (R Z6859 u4 4) u44 44) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u1 Z401 1),(R (R Z4778 u76 76) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1470 u30 30),Z5852,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,Z7002,Z2431,Z2431⟩,Z3390⟩,⟨⟨Z686,(R Z4996 u114 114),Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z6495 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z7332,Z2648,Z2648⟩,Z3713⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R Z6772 u4 4) u68 68),Z1893,Z1893⟩,⟨(R u56 Z2834 56),(R Z7729 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3885⟩⟩,⟨⟨⟨Z288,Z4452,Z288,Z288⟩,⟨(R u71 Z1171 71),Z5661,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z6879 u4 4) u44 44) u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4828 u76 76) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5998 u4 4) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7046,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R Z6713 u4 4) u68 68),Z1729,Z1729⟩,⟨Z2668,Z7386,Z2668,Z2668⟩,Z3758⟩,⟨⟨(R Z943 u27 27),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z6795 u4 4) u68 68),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2894 56),(R Z7812 u44 44),(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4258 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5401 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),(R (R Z6816 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z322 71),(R Z4619 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5700,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2325,Z6941,Z2325,Z2325⟩,Z3257⟩,⟨⟨Z628,(R Z4882 u76 76),Z628,Z628⟩,⟨Z1595,Z6145,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7130 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3610⟩,⟨⟨Z770,(R Z5284 u107 107),Z770,Z770⟩,⟨(R Z1813 u107 107),(R (R (R Z6738 u4 4) u28 28) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7502 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4286 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z5553 u107 107) u114 114),Z1108,Z1108⟩,⟨Z2030,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2030,Z2030⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1384 91),(R (R Z5796 u107 107) u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2390 126),(R Z6978 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3337⟩,⟨⟨Z657,(R (R Z4944 u26 26) u90 90),Z657,Z657⟩,⟨Z1641,(R Z6311 u28 28),Z1641,Z1641⟩,⟨Z2629,Z7193,Z2629,Z2629⟩,Z3663⟩,⟨⟨Z808,(R (R Z5339 u26 26) u90 90),Z808,Z808⟩,⟨Z1852,(R (R Z6756 u4 4) u68 68),Z1852,Z1852⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7639 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4391,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5626 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),(R (R Z6864 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3115⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R (R Z5958 u4 4) u68 68),Z1485,Z1485⟩,⟨Z2443,Z7013,Z2443,Z2443⟩,Z3424⟩,⟨⟨Z692,(R Z5027 u107 107),Z692,Z692⟩,⟨(R u65 Z1694 65),(R Z6587 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7338,Z2655,Z2655⟩,Z3719⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R (R Z6779 u4 4) u68 68),Z1902,Z1902⟩,⟨(R u117 Z2864 117),(R Z7751 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z292,Z4527,Z292,Z292⟩,⟨Z1177,(R Z5667 u106 106),Z1177,Z1177⟩,⟨(R Z2210 u44 44),Z6905,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4838 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1557,(R (R (R Z6014 u4 4) u44 44) u68 68),Z1557,Z1557⟩,⟨Z2487,Z7068,Z2487,Z2487⟩,Z3506⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z6717 u4 4) u68 68),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u56 Z2672 56),Z7408,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3763⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5377 u26 26) u90 90) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1952,(R (R Z6800 u4 4) u68 68),Z1952,Z1952⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7843 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4191 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1962,(R (R Z6805 u4 4) u68 68),Z1962,Z1962⟩,(R u57 Z2938 57)⟩,⟨⟨Z297,Z4551,Z297,Z297⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5675 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6920,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u91 Z531 91),(R Z4848 u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1582,(R (R Z6026 u4 4) u68 68),Z1582,Z1582⟩,⟨Z2497,Z7073,Z2497,Z2497⟩,Z3522⟩,⟨⟨(R u71 Z739 71),Z5242,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z6724 u4 4) u68 68),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u20 Z2681 20),(R Z7445 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R (R Z4264 u26 26) u90 90),Z35,Z35⟩,⟨Z1082,(R (R Z5410 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R (R Z6825 u4 4) u44 44) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),(R Z4651 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1368 91),Z5736,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2336,Z6957,Z2336,Z2336⟩,(R Z3263 u125 125)⟩,⟨⟨Z638,(R Z4897 u76 76),Z638,Z638⟩,⟨Z1614,Z6158,Z1614,Z1614⟩,⟨Z2576,Z7153,Z2576,Z2576⟩,Z3616⟩,⟨⟨Z779,(R Z5301 u114 114),Z779,Z779⟩,⟨Z1818,(R (R Z6743 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u117 Z2755 117),Z7519,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4294 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5589 u107 107),Z1118,Z1118⟩,⟨Z2057,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2057,Z2057⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1392 91),Z5821,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,Z6986,Z2407,Z2407⟩,Z3378⟩,⟨⟨Z679,(R (R Z4951 u26 26) u90 90),Z679,Z679⟩,⟨Z1650,Z6354,Z1650,Z1650⟩,⟨Z2640,(R Z7297 u28 28),Z2640,Z2640⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R (R Z5344 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1865,(R (R Z6761 u4 4) u68 68),Z1865,Z1865⟩,⟨(R u62 Z2792 62),(R Z7683 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩⟩,⟨⟨⟨Z268,Z4419,Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5642 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R (R Z6869 u4 4) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3120⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R (R Z5974 u4 4) u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2452 u107 107),(R Z7023 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3445⟩,⟨⟨Z700,(R (R Z5195 u26 26) u90 90),Z700,Z700⟩,⟨(R u65 Z1703 65),Z6653,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7357 u28 28),Z2660,Z2660⟩,Z3737⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5364 u26 26) u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R (R Z6786 u4 4) u68 68),Z1919,Z1919⟩,⟨(R Z2876 u120 120),(R Z7766 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u53 53),(R (R Z5390 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1971,(R (R Z6809 u4 4) u68 68),Z1971,Z1971⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z308 7),(R Z4584 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),Z5682,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6927,Z2295,Z2295⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4858 u76 76),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u91 Z1586 91),Z6059,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2502,(R Z7085 u28 28),Z2502,Z2502⟩,Z3531⟩,⟨⟨(R u71 Z746 71),(R Z5249 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R (R Z6729 u4 4) u68 68),Z1779,Z1779⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7451 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R Z5523 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2013 71),(R (R Z6833 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z332 71),(R Z4688 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),Z5752,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2345 u125 125),Z6969,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3302 126)⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z6209,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2584,(R Z7163 u44 44),Z2584,Z2584⟩,Z3620⟩,⟨⟨Z798,(R (R (R Z5330 u26 26) u90 90) u106 106),Z798,Z798⟩,⟨Z1830,(R (R Z6747 u4 4) u68 68),Z1830,Z1830⟩,⟨(R u117 Z2764 117),(R Z7529 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,Z5607,Z1124,Z1124⟩,⟨Z2069,(R (R Z6856 u4 4) u68 68),Z2069,Z2069⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4774 u76 76) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5837,Z1447,Z1447⟩,⟨Z2427,(R Z6995 u28 28),Z2427,Z2427⟩,Z3385⟩,⟨⟨Z683,(R Z4992 u106 106),Z683,Z683⟩,⟨Z1655,Z6390,Z1655,Z1655⟩,⟨Z2645,Z7314,Z2645,Z2645⟩,Z3708⟩,⟨⟨(R u1 Z828 1),(R (R Z5350 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1869 u68 68),(R (R Z6767 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2825,(R Z7695 u28 28),Z2825,Z2825⟩,Z3882⟩⟩,⟨⟨⟨Z285,Z4443,Z285,Z285⟩,⟨(R u71 Z1165 71),Z5655,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6876 u4 4) u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u62 Z3181 62)⟩,⟨⟨Z453,(R (R (R Z4798 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨(R u126 Z1535 126),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7032 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3454⟩,⟨⟨Z704,(R (R (R Z5199 u26 26) u90 90) u107 107),Z704,Z704⟩,⟨Z1723,(R Z6695 u44 44),Z1723,Z1723⟩,⟨Z2665,Z7377,Z2665,Z2665⟩,Z3753⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5368 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1931,(R (R Z6791 u4 4) u68 68),Z1931,Z1931⟩,⟨(R u56 Z2885 56),(R Z7808 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4232 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5396 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,(R (R Z6813 u4 4) u68 68),Z1975,Z1975⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4599 u107 107) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5691,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),Z6934,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3246⟩,⟨⟨Z621,(R (R Z4869 u76 76) u107 107),Z621,Z621⟩,⟨(R u91 Z1591 91),(R Z6130 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2506,(R Z7124 u44 44),Z2506,Z2506⟩,Z3595⟩,⟨⟨Z754,Z5266,Z754,Z754⟩,⟨Z1792,(R (R Z6734 u4 4) u68 68),Z1792,Z1792⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7470 u44 44),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5541,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),Z4708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1377 91),(R Z5788 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2382 126),Z6975,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3319⟩,⟨⟨Z652,(R (R Z4941 u26 26) u90 90),Z652,Z652⟩,⟨Z1637,Z6273,Z1637,Z1637⟩,⟨Z2619,(R Z7168 u44 44),Z2619,Z2619⟩,Z3651⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5334 u26 26) u90 90) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1846,(R (R Z6751 u4 4) u68 68),Z1846,Z1846⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7562 u44 44),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4312 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z5616 u106 106),Z1128,Z1128⟩,⟨(R Z2079 u120 120),(R (R Z6860 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z4782 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1471 u30 30),(R Z5855 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2435,Z7003,Z2435,Z2435⟩,Z3413⟩,⟨⟨Z687,Z4997,Z687,Z687⟩,⟨(R u1 Z1672 1),Z6515,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z7334,Z2649,Z2649⟩,Z3715⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),(R (R Z6773 u4 4) u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),(R Z7735 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3886⟩⟩,⟨⟨⟨Z289,Z4464,Z289,Z289⟩,⟨(R u71 Z1172 71),(R Z5664 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R (R Z6881 u4 4) u68 68),Z2204,Z2204⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4829 u76 76) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1546 126),(R (R Z6002 u4 4) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,Z7053,Z2481,Z2481⟩,Z3470⟩,⟨⟨(R u7 Z714 7),(R (R Z5203 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R (R Z6714 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2669,Z7390,Z2669,Z2669⟩,Z3759⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1948 u46 46),(R (R (R Z6796 u4 4) u28 28) u68 68),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2897 56),(R Z7813 u44 44),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4259 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5402 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R (R Z6817 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5711 u106 106) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2328,(R Z6942 u44 44),Z2328,Z2328⟩,(R Z3258 u125 125)⟩,⟨⟨Z629,(R Z4884 u76 76),Z629,Z629⟩,⟨(R u91 Z1597 91),Z6146,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2547 121),(R Z7132 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨Z771,(R Z5286 u114 114),Z771,Z771⟩,⟨Z1814,(R (R Z6739 u4 4) u68 68),Z1814,Z1814⟩,⟨(R u117 Z2746 117),(R Z7508 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4288 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5560 u114 114),Z1112,Z1112⟩,⟨(R u56 Z2042 56),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z344 7),(R Z4740 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1388 91),(R Z5800 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u126 Z2394 126),Z6979,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3341⟩,⟨⟨Z663,(R (R Z4945 u26 26) u90 90),Z663,Z663⟩,⟨Z1643,Z6325,Z1643,Z1643⟩,⟨Z2632,(R Z7249 u28 28),Z2632,Z2632⟩,Z3666⟩,⟨⟨(R Z809 u76 76),(R (R Z5340 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1855,(R (R Z6757 u4 4) u68 68),Z1855,Z1855⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7641,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5627,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R (R Z6865 u4 4) u44 44) u68 68),Z2083,Z2083⟩,Z3116⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R (R Z5959 u4 4) u68 68),Z1487,Z1487⟩,⟨(R Z2448 u107 107),Z7016,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3425⟩,⟨⟨Z693,Z5034,Z693,Z693⟩,⟨(R u65 Z1695 65),(R Z6615 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z7342,Z2656,Z2656⟩,Z3721⟩,⟨⟨(R u65 Z854 65),(R (R Z5358 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),(R (R Z6780 u4 4) u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2865 117),(R Z7754 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z293,(R Z4531 u114 114),Z293,Z293⟩,⟨Z1182,(R Z5670 u106 106),Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z6908,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4839 u76 76) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1574 u27 27),(R (R (R Z6015 u4 4) u44 44) u68 68),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2489,Z7069,Z2489,Z2489⟩,Z3512⟩,⟨⟨(R u7 Z722 7),(R Z5238 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u106 106),(R (R Z6718 u4 4) u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7424 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3764⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1954,(R (R Z6801 u4 4) u68 68),Z1954,Z1954⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7844 u44 44),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28009 ok28009)
