import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s33892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1116978477548535836) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 9150593986731289870426) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 909828290133966874) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490004101) (lf 102258474024971) (lf 13490004101) (lf 13490004101)) (node (lf 88858040197222780681601030) (lf 123151745466408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 7231979435594699227144) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 127555698196516) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1116994970222805003) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 8265006136212335362102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (node (lf 3424531) (lf 114361558761520) (lf 3424531) (lf 3424531))) (node (node (lf 101165808386184) (lf 123152013983755) (lf 101165808386184) (lf 101165808386184)) (node (lf 101717107957911) (lf 8486403099391829803072) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054863) (lf 1071971070456479764) (lf 6376054863) (lf 6376054863)) (node (lf 3162431) (lf 999903577189843006) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 900814488306286632) (lf 12953329821) (lf 12953329821)) (node (lf 7121298999747529801888) (lf 6493920521460625080328) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129757540335786) (lf 7305649331493499338784) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 81000833945388945089052676) (lf 126450682626055) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 7379517379178834346028) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249731208) (lf 999873890375893000) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140754200477880) (lf 936842192121839654) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 105559827677195) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 100062269718582) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 909828289194442764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375389) (lf 8781541988576371720240) (lf 3375389) (lf 3375389))) (node (node (lf 8043618171440365453450) (lf 864776894657396764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076626847213796245654) (lf 9150566950839874437184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 7305658333195195957270) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 127557309087814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 85770966990876) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 6272631650169745866760) (lf 14161600707) (lf 14161600707)) (node (lf 7449927759) (lf 1044939577892519968) (lf 7449927759) (lf 7449927759))) (node (node (lf 253963) (lf 1035922479140667403) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 8486367059599694495788) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 936830095748923404) (lf 6375989323) (lf 6375989323)) (node (lf 17248821441) (lf 1071957877524906022) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312403) (lf 1117002667811340360) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 864793389747929146) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 114358605250572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 114362364133444) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 1117002666804428872) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 7305766419586253045782) (lf 6778806339) (lf 6778806339)) (lf 3227993))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 105559827677224) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 936842190108573704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 765702102512386084) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 1008900881242652716) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 7305604284502109274124) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211529) (lf 7305703380186586021930) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 123151745466379) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 102261292974138) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 936838892378947604) (lf 6241869901) (lf 6241869901)) (node (lf 3375413) (lf 15570763864) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 9150422815860589019164) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 123152013983820) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407277777123) (lf 6051252716781923729434) (lf 131407277777123) (lf 131407277777123)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 35736342749213) (lf 1116978477548617756) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028256) (lf 1117015860944076896) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080093896) (lf 855768597501820954) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 106507) (lf 109960223064104) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 1008926169741606952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 8191210127429340741640) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 891802892078989348) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 105558217064459) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 900819986804178998) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 828755799320117260) (lf 14094467220) (lf 14094467220)) (node (lf 3277077) (lf 1071957878195994672) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 1008911876090331200) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 936833394954944534) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 936857587298123844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 1008900880973791272) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 6051207670890045292552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 893005) (lf 828753601639006240) (lf 893005) (lf 893005))) (node (node (lf 95118293082253) (lf 819749693805658123) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 8486322023603420708908) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 5534689831825006821388) (lf 13893198019) (lf 13893198019)) (node (lf 25502253148) (lf 936845490656772134) (lf 25502253148) (lf 25502253148))) (node (node (lf 10403111059) (lf 1116998268757737483) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 981884781036519478) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 7305766414088694906892) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 127557308907568) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 981870486713860124) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 1116998268758032448) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401323098144) (lf 7305703369191469744150) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3457353) (lf 1044957172628963398) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 819740903148535836) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 102259682132008) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7305649318299359805448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407076245678) (lf 114359947427872) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 864791188308672523) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 8043681230626878980140) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 1044939578295173158) (lf 3195139) (lf 3195139))) (node (node (lf 10537312389) (lf 119852807847947) (lf 10537312389) (lf 10537312389)) (node (lf 105564995960976) (lf 900822185827434554) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765561280206010400794) (lf 1044957168736649228) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162411) (lf 114362498351174) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 819740899189112860) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844155546) (lf 1008916274405441608) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859779) (lf 8781505945485701529622) (lf 1859779) (lf 1859779)) (lf 3391835))) (node (node (node (lf 581639) (lf 85770967482396) (lf 581639) (lf 581639)) (node (lf 3020201989) (lf 109956934729768) (lf 3020201989) (lf 3020201989)) (node (lf 113812943986883) (lf 7305703361494888349704) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859763) (lf 7305703376888051138596) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 900822189115768890) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 9150620983040286703660) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912791167120) (lf 8191048000041778364428) (lf 114912791167120) (lf 114912791167120)) (node (lf 3326217) (lf 855785095679164458) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 126450683002891) (lf 10805764233) (lf 10805764233)) (node (lf 169328146415636) (lf 9150566947541339553850) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241755165) (lf 936845489448812564) (lf 6241755165) (lf 6241755165)) (node (lf 3506485) (lf 130857454469230) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 8043645193033766928412) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 1117019159478976588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777095) (lf 6493992588950267789338) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 10625612834976808796176) (lf 9150566931048665137180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 5534653800828964536328) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906463915) (lf 1044943975536443418) (lf 15906463915) (lf 15906463915))) (node (node (lf 1155211) (lf 9060401192) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 123152013983784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 936857583271591944) (lf 128107132035269) (lf 128107132035269)) (node (lf 206716307161176) (lf 114360215863332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7674638256168252833928) (lf 981890277923356679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 8486403093894271664182) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 765688908372852748) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 8191210149419573297200) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 136347495727115) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617327796375) (lf 981890277923536960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708908190) (lf 8191075027137100775446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506497) (lf 999913479639646276) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 837769590141796392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 936831194992132104) (lf 5033730115) (lf 5033730115)) (node (lf 7315497005) (lf 855785095008075808) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 94563100622859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994520702000933650442) (lf 8043618180232095678508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 6124985642184786214924) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181802684) (lf 855785095410728998) (lf 17181802684) (lf 17181802684))) (node (node (lf 14161240211) (lf 109956934729739) (lf 14161240211) (lf 14161240211)) (node (lf 4362477615) (lf 1035927976699265078) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956297302) (lf 8191210129628363997196) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3244321) (lf 1071953475720118320) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1008916274136842312) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 8191147084731138834454) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342667) (lf 122059750096984) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 864776899422322716) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 102261292744744) (lf 15235113123) (lf 15235113123)) (node (lf 11953832472922519257092) (lf 1044925282630533128) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 24696963120) (lf 6494001601647080685604) (lf 24696963120) (lf 24696963120))) (node (node (lf 1187975) (lf 100064618528822) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 981879282807177260) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 936831195260567564) (lf 16040730831) (lf 16040730831)) (node (lf 3285391) (lf 936859784308146214) (lf 3285391) (lf 3285391))) (node (node (lf 10256777031044682629126) (lf 126452897726540) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 483379) (lf 9150485882748046737466) (lf 483379) (lf 483379)) (node (lf 122610245001371) (lf 828747003763834900) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 1071965575314260038) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 819740900799725596) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107373) (lf 1117002666804543560) (lf 12685107373) (lf 12685107373)) (node (lf 1603336999258325028) (lf 1044943975268007958) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539291))) (node (node (node (lf 1630343) (lf 1116978477548142599) (lf 1630343) (lf 1630343)) (node (lf 94569074278532) (lf 1035937872303685672) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 8781442887394336833544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991351) (lf 8191147092427720228900) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 102260353220619) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577741) (lf 8264979114614571089974) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 999900283755282474) (lf 3326221) (lf 3326221))) (node (node (lf 12416458901) (lf 1008926172627337306) (lf 12416458901) (lf 12416458901)) (node (lf 20669825044) (lf 1035930175722520634) (lf 20669825044) (lf 20669825044)) (node (lf 53332690001999) (lf 7305766418486741418004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424567) (lf 8191237178713918963774) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 900805692481929244) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 123152013983830) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608413863) (lf 6272640667264605274138) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 9150620974244193681436) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 7453115184498247565320) (lf 106115557105825) (lf 106115557105825)) (node (lf 15235375275) (lf 127557308727322) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155085) (lf 123154362794024) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 136347495727144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 114358336815112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905775456441) (lf 999889283538681892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 1008911878707740736) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 100062269636662) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 792710506137124876) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195163) (lf 936857585955946544) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 1117019160754192486) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 1116998268757917760) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690051161) (lf 936838892513165334) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195205) (lf 127556502880324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 102263641554955) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 100061329932328) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8191047997842755108872) (lf 13624713411) (lf 13624713411)) (node (lf 7449927759) (lf 999900283084193824) (lf 7449927759) (lf 7449927759))) (node (node (lf 253969) (lf 1008900883591462956) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 864785692227010604) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 7010429357724455305228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 210014640521278) (lf 114361558679590) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1946329093) (lf 109960223293512) (lf 1946329093) (lf 1946329093)) (node (lf 4362477609) (lf 864793388137316410) (lf 4362477609) (lf 4362477609)) (node (lf 1794139) (lf 1044943974596919308) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875818004) (lf 8043555121041219354652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1414164371814629402) (lf 981894675970048072) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564843680) (lf 891813891356016662) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490125) (lf 130857453863000) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 85770967285788) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969251) (lf 105558217064488) (lf 55528088969251) (lf 55528088969251)) (node (lf 109964384813188) (lf 936839991085285384) (lf 109964384813188) (lf 109964384813188)) (node (lf 974899) (lf 747687704002871332) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786243596) (lf 1035922479141011500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 6125012663782550487052) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 1071971071664439334) (lf 3482023) (lf 3482023))) (node (node (lf 10671546515) (lf 136348770959436) (lf 10671546515) (lf 10671546515)) (node (lf 3959840803) (lf 1035930175722324026) (lf 3959840803) (lf 3959840803)) (node (lf 122060489179290) (lf 7010483405318030360596) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 122059750834270) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 837755297698627612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1008926169741606988) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 999913476552638486) (lf 56631493189671) (lf 56631493189671)) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 94560953106443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544076420) (lf 6711509032) (lf 11544076420) (lf 11544076420)) (node (lf 1646665) (lf 101164197281800) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 891813892295540772) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 102263641899066) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 7379562420672666271798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 6493992581253686394892) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 855785096081817648) (lf 3260687) (lf 3260687))) (node (node (lf 87970997764232) (lf 1117012563415990362) (lf 87970997764232) (lf 87970997764232)) (node (lf 11437512784544503578662) (lf 900825484362317888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 936859783100186644) (lf 6376087639) (lf 6376087639)) (node (lf 3440955) (lf 1044943977952362558) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 981870486714155036) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 136347495727190) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9076870068535266394278) (lf 7453250302382673575962) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 981870486714236956) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1035947767908565082) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 114361558581274) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490069641) (lf 102263909990440) (lf 13490069641) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 6711590952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061188665412) (lf 7305766411889671651336) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7986667575) (lf 1071957877390688292) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 900825487650652224) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 864791190724673590) (lf 1433647) (lf 1433647)) (node (lf 14161584277) (lf 7453232280287582666764) (lf 14161584277) (lf 14161584277)) (node (lf 3178773) (lf 101166881636400) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1035951068658057312) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 9150485886046581620800) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 999880487445659668) (lf 6376054815) (lf 6376054815)) (node (lf 3244351) (lf 127556100227134) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 94563100622888) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545776) (lf 7010429355525432049672) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857051963562) (lf 7453223284083444187168) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333091880732508196) (lf 819749695282135084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1663051) (lf 127552476348424) (lf 1663051) (lf 1663051)) (node (lf 136905708339384) (lf 828759099599880230) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 1035927976699150390) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038389123694614) (lf 114361558466572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3391773) (lf 936859784979234864) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539877081226) (lf 900805692213231644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651826838) (lf 1008911876358930496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 936839992024809494) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260743) (lf 999907975236354118) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 85764591550475) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 1116992771199516712) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 6493992579054663139336) (lf 15235342531) (lf 15235342531)) (node (lf 7449927727) (lf 936856485370560544) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 1116987273641295883) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 9150449846254446313516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 666609716570521612) (lf 7449731147) (lf 7449731147)) (node (lf 141303889002688) (lf 936853187238281254) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312389) (lf 1117002668079775816) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 8486367067296275890234) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 999913475881549836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326247) (lf 999906881764573252) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397517) (lf 6863008536317934354460) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 8265123239698251857992) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 855766398478565398) (lf 1892579) (lf 1892579)) (lf 3277145))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 73735) (lf 73735)) (node (lf 2751766533) (lf 1035933474257109032) (lf 2751766533) (lf 2751766533)) (node (lf 98531217785703672605851654) (lf 828759097586614280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 828759099465662500) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 9150593961442522431532) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085524113) (lf 7453178237092054122508) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 7453277332776530870314) (lf 3227913) (lf 3227913))) (node (node (lf 10805764245) (lf 9060515926) (lf 10805764245) (lf 10805764245)) (node (lf 12550824099) (lf 1116994970223034426) (lf 12550824099) (lf 12550824099)) (node (lf 6241869853) (lf 6494001592850987663380) (lf 6241869853) (lf 6241869853)) (node (lf 3391797) (lf 130854232637528) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 7379562406379015110684) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 1117015860944044108) (lf 4362592311) (lf 4362592311)) (node (lf 128108608643271) (lf 828750302701420570) (lf 128108608643271) (lf 128108608643271)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 53328528777233) (lf 8265123215508996046876) (lf 53328528777233) (lf 53328528777233)) (node (lf 1441187619047604256) (lf 9150621011627589025888) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16644907208) (lf 936856484967907354) (lf 16644907208) (lf 16644907208))) (node (node (lf 221195) (lf 109955994943499) (lf 221195) (lf 221195)) (node (lf 100617059360931) (lf 119853479051304) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035271) (lf 1044939576281907208) (lf 128107132035271) (lf 128107132035271)) (node (lf 2039929) (lf 8191246171619522560036) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 105562176667712) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8043681236124437119030) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 7010528436916257636364) (lf 14094467220) (lf 14094467220)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 126452897726564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 105559827775552) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 6051252714582900473878) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408193) (lf 1044943978355015748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 94564711235624) (lf 12953329809) (lf 12953329809)) (node (lf 9445602263833815416992) (lf 6124994647185017716744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 892973) (lf 936839992695898144) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 837764092583575563) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 9150404810258172526636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (node (lf 2105581) (lf 792724799788285990) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 109960223096904) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 9150566945342316298294) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 7453340366678639755276) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 1071971072335527984) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521691) (lf 1008892084880736284) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622839) (lf 9150620994035402981440) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490641) (lf 7453277321781414592534) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162443) (lf 1071984267951456326) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 819740897712504843) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 102260353220648) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 936838891573641224) (lf 1613893) (lf 1613893)) (node (lf 7449976881) (lf 127557308776480) (lf 7449976881) (lf 7449976881))) (node (node (lf 647215) (lf 900819990092513334) (lf 647215) (lf 647215)) (node (lf 59926672416811) (lf 8265042159511796252716) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 6272568601973985820684) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 936856485773213734) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 123151745384459) (lf 1237015) (lf 1237015)) (node (lf 105564995944592) (lf 8043681238323460374586) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287405265141786) (lf 8781650055176219508748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 108863999901766) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186381) (lf 819740899860201500) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 8486511190180933402696) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859747) (lf 936856484699471894) (lf 1859747) (lf 1859747)) (lf 3440987))) (node (node (node (lf 1122439) (lf 85768618082315) (lf 1122439) (lf 1122439)) (node (lf 6778363941) (lf 981894675969933352) (lf 6778363941) (lf 6778363941)) (node (lf 127007083520195) (lf 936845488643506184) (lf 127007083520195) (lf 127007083520195)) (node (lf 1728691) (lf 7453277329477995986980) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 900822184887795723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 7379535399074901999670) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 1044919785340747788) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178765) (lf 909828291207708714) (lf 3178765) (lf 3178765))) (node (node (lf 12416458903) (lf 136348502523990) (lf 12416458903) (lf 12416458903)) (node (lf 20669939748) (lf 1008908577824047162) (lf 20669939748) (lf 20669939748)) (node (lf 1826911) (lf 1044931880505704468) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7305793463174249873470) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 119853479051350) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777063) (lf 7453223280784909303834) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 10625756950164884652048) (lf 1008892085149630492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 6051162634893771505672) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040878283) (lf 936859783502839834) (lf 16040878283) (lf 16040878283))) (node (node (lf 1269899) (lf 5771689995) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 8191246156226359771144) (lf 114912455598217) (lf 114912455598217)) (node (lf 25233924184) (lf 999913477492162596) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 981890280943468608) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 9150485880549023481910) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 8191120057635816423436) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 1044939578966261808) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 136348770959460) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 1008911876090413120) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269275294) (lf 6125057705276382412822) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522881) (lf 127557309071428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 864791188308672552) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 8191029983444245594120) (lf 5033746499) (lf 5033746499)) (node (lf 1941677) (lf 891813892027105312) (lf 1941677) (lf 1941677))) (node (node (lf 774704907479523466) (lf 94563771711499) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816082665643) (lf 8264979109117012951084) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688525) (lf 6272559594774731063308) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449862207) (lf 882806693175001126) (lf 7449862207) (lf 7449862207))) (node (node (lf 7748434236364146507923) (lf 981894678989979720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 1116992771199893558) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248486510664) (lf 7453376395475658784780) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521685) (lf 7379472334386467536924) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576115739) (lf 109957874286664) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589668560) (lf 1044931880639922198) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375437) (lf 15570960472) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 1035930175722176552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 6494001586253917896712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 24696946736) (lf 828753601907441700) (lf 24696946736) (lf 24696946736))) (node (node (lf 1302673) (lf 100061329932299) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292772) (lf 94564711497772) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 8191029985643268849676) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 114360350081062) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 126450682920971) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 417827) (lf 981886979388571706) (lf 417827) (lf 417827)) (node (lf 120410684874907) (lf 7010456383720266088468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 114362766786634) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 9150404801462079504412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685107357) (lf 6711590988) (lf 12685107357) (lf 12685107357)) (node (lf 13134568224772871192612) (lf 8781541974282720559126) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162463))) (node (node (node (lf 1122313) (lf 1116978478555529244) (lf 1122313) (lf 1122313)) (node (lf 11544076450) (lf 1117002666804314152) (lf 11544076450) (lf 11544076450)) (node (lf 1035937878814244998) (lf 855785093397463048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121147495) (lf 1044931881579446308) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 981886982408585274) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 837769592960401462) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 7453205258689818394636) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 127555698245674) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 119853479051275) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 1116994970223149114) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 936856484565254164) (lf 6510338135) (lf 6510338135)) (node (lf 3522871) (lf 936857586895470654) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 8265042150715703230492) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 1035951066443415638) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941383) (lf 828753601236353050) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 819749693805658152) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 936825697433911304) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857723248842) (lf 999883785980543002) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 42333143932933) (lf 123151745089547) (lf 42333143932933) (lf 42333143932933)) (node (lf 26940786663461) (lf 1117019159478976552) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 999913475613114376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303956185273) (lf 127554355396644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1035927976699068470) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 1044931879968833548) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 891809489148756016) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 774704900767809564) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 8265123235300205346880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051105) (lf 1044925283570057238) (lf 53332690051105) (lf 53332690051105)) (node (lf 3342661) (lf 936859786455629894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 105562176487435) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 981884780365135912) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 6125039683181291503624) (lf 14161584323) (lf 14161584323)) (node (lf 7449927727) (lf 936853186835628064) (lf 7449927727) (lf 7449927727))) (node (node (lf 385041) (lf 1008900880973791243) (lf 385041) (lf 385041)) (node (lf 12550774955) (lf 8043645201829859950636) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601103884) (lf 7231790286609372577804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 210014103650366) (lf 101166210547750) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1243008891726479364) (lf 109957874253835) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362477585) (lf 864793388808405050) (lf 4362477585) (lf 4362477585)) (node (lf 52233044189259) (lf 8781541968785162420236) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559))) (node (node (lf 10478164982626875817996) (lf 8264916049926136627228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1414164371814563866) (lf 1008916274136924232) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589553824) (lf 114361558548502) (lf 140752589553824) (lf 140752589553824)) (node (lf 3359063) (lf 1071984269562069086) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 85767007469579) (lf 11074183301) (lf 11074183301)) (node (lf 3020202019) (lf 105558888153128) (lf 3020202019) (lf 3020202019)) (node (lf 1630279) (lf 747672310840082440) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 1044926384021225508) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1008906378532012043) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8265123224305089069100) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 6272586616372495335436) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 999890383050309670) (lf 3547567) (lf 3547567))) (node (node (lf 12282159251) (lf 119855827861590) (lf 12282159251) (lf 12282159251)) (node (lf 3959840787) (lf 1116994970222952506) (lf 3959840787) (lf 3959840787)) (node (lf 120410617757850) (lf 936836693355659284) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506477) (lf 15570960568) (lf 3506477) (lf 3506477))) (node (node (lf 846764701413179532) (lf 8043618171436002656284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564735) (lf 119853479051340) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 999881586957287446) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 126450682921000) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 999900281473581064) (lf 48933166964805) (lf 48933166964805)) (node (lf 974935) (lf 114361558663204) (lf 974935) (lf 974935))) (node (node (lf 10035244966473436856328) (lf 102261292744715) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8707655931444491223180) (lf 864791189114060854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 7305649320498383061004) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 882806693846089776) (lf 3293455) (lf 3293455))) (node (node (lf 101165808402580) (lf 1117012562409111563) (lf 101165808402580) (lf 101165808402580)) (node (lf 11437512784544503578646) (lf 8043681241621995257920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938719) (lf 114359142121492) (lf 52232909938719) (lf 52232909938719)) (node (lf 3473723) (lf 909831584239665214) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 1008892084881031196) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 1117019159478976598) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8781695141208057757862) (lf 936842191316533274) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 85768618557468) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 1117012562409193562) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644907238) (lf 999900282681540634) (lf 16644907238) (lf 16644907238))) (node (node (lf 900799099506311300) (lf 105562176487464) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120682653817520134) (lf 126450683002920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 936853185225015304) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712130791) (lf 936853187104063524) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 900825487919087680) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 8486367065097252634678) (lf 3288719403) (lf 3288719403)) (node (lf 1720516) (lf 936839991353720844) (lf 1720516) (lf 1720516)) (node (lf 3195157) (lf 999900284157935664) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 1035951066443415563) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 105558888251456) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 6272586621870053474326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 1044957172092092478) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 94563771711528) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545760) (lf 936830095480487944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 936838893184253984) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 136348502523944) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1333091880732508168) (lf 819749695953223724) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12175202411205714526218) (lf 1071931485487562760) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140754200363192) (lf 7231916401692590342182) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1116992771199778870) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 999900281742016524) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 114361021169712) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 85767007567900) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 9150593972437638709312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348640) (lf 7010555464011580047382) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293511) (lf 127556637098054) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 774704906874748956) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 864793387331960872) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 828752500516749320) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 8191246169420499304480) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 837769590141796363) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 900814488574951468) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 855775194571587622) (lf 3162371) (lf 3162371))) (node (node (lf 1286293) (lf 9060401228) (lf 1286293) (lf 1286293)) (node (lf 105564995961004) (lf 9150449853951027707962) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955625000986) (lf 1071971069919608844) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3408169) (lf 1071964475802632260) (lf 3408169) (lf 3408169))) (node (node (lf 103914654638235) (lf 7084369465202851627036) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221098) (lf 981894676641169480) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007363) (lf 8191210135125922136086) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 188423) (lf 1008892084880637963) (lf 188423) (lf 188423)) (node (lf 6778331173) (lf 1116998268757737512) (lf 6778331173) (lf 6778331173)) (node (lf 98531217821735768226848774) (lf 7010555456314998652936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 7010555471708161441828) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 1116992771199516683) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1035922479141126188) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329751240) (lf 936833394283855884) (lf 123159329751240) (lf 123159329751240)) (node (lf 3260681) (lf 792726998811541546) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 6711590923) (lf 10134659209) (lf 10134659209)) (node (lf 12550824083) (lf 8265123232001670463546) (lf 12550824083) (lf 12550824083)) (node (lf 6510321741) (lf 828753600833699860) (lf 6510321741) (lf 6510321741)) (node (lf 3424565) (lf 127558248497246) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 864776895462899740) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 126450683117644) (lf 4228341815) (lf 4228341815)) (node (lf 128108608643239) (lf 7010483408616565243930) (lf 128108608643239) (lf 128108608643239)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 981870487385358364) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926222913568) (lf 1117019159478976612) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040960227) (lf 936857584479551514) (lf 16040960227) (lf 16040960227))) (node (node (lf 352267) (lf 109960491499560) (lf 352267) (lf 352267)) (node (lf 127005338427555) (lf 1035947767908483112) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614601) (lf 936856483759947784) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307161176) (lf 1044943976207532068) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027071633) (lf 105558888153099) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8265042165009354391606) (lf 3154468903) (lf 3154468903)) (node (lf 1605780) (lf 7305676342096147333132) (lf 1605780) (lf 1605780)) (node (lf 3211543) (lf 7453340386469849055280) (lf 3211543) (lf 3211543))) (node (node (lf 102815008792731) (lf 126450683117579) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669463) (lf 1035933474257207360) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 828750302432985110) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 936859786321412164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 1035922479140667432) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 6493929528659879837704) (lf 1597507) (lf 1597507)) (node (lf 7315693645) (lf 828759099197227040) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 7084387488397454164012) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 5903624713299868942348) (lf 14698504387) (lf 14698504387)) (node (lf 2105533) (lf 1044931881713664038) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 109956934729735) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1008906378800791606) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 936853185493450764) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178785) (lf 999895880608448560) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 85768618180636) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 109956934762568) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 936845489583030294) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 114362766000202) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 837755301658050588) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 981886979388424232) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 738665111585325064) (lf 55530505150531) (lf 55530505150531)) (node (lf 24696963180) (lf 1071971071261786144) (lf 24696963180) (lf 24696963180))) (node (node (lf 81605370723245044590002182) (lf 100064618446902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 900814490185564204) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 7010438364923710062604) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 936857585284857894) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 9060515916) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 8265042167208377647162) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 936831195797438484) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 999907981276201030) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 8043600157037493141532) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 9150593976835685220424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603340847750594628) (lf 936857584211116054) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3473755))) (node (node (node (lf 1237127) (lf 1035913685262712860) (lf 1237127) (lf 1237127)) (node (lf 6778298373) (lf 1008916274136809512) (lf 6778298373) (lf 6778298373)) (node (lf 127007486189767) (lf 792708307113869320) (lf 127007486189767) (lf 127007486189767)) (node (lf 135255098540210) (lf 936845490522554404) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 102259682131979) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 837769591349788726) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322158224) (lf 8781343810401557757964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 114361558712362) (lf 3195149) (lf 3195149))) (node (node (lf 12416376969) (lf 136347495612427) (lf 12416376969) (lf 12416376969)) (node (lf 20669939732) (lf 8486511182484352008250) (lf 20669939732) (lf 20669939732)) (node (lf 53332690034775) (lf 855785094202769428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 936856487383826494) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 864776897073512476) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 1035947767908483158) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805324288199) (lf 936838892781600794) (lf 135805324288199) (lf 135805324288199)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 9150593952646429409308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744825) (lf 6272523563778688778248) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040878251) (lf 114359544774682) (lf 16040878251) (lf 16040878251))) (node (node (lf 1400971) (lf 119855827861544) (lf 1400971) (lf 1400971)) (node (lf 1035927981061849222) (lf 1117015860944044072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1044943974328483848) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956300009) (lf 127557308809252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1543675923) (lf 981890277923356683) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 981884780365316150) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 8781415867995595816972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 105559827857472) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177917086) (lf 6493992586751244533782) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 1071971073677705284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 900819985864507432) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 7010456377123196321800) (lf 6644359235) (lf 6644359235)) (node (lf 1957999) (lf 909828290536620064) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 981879285827190828) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468587) (lf 9150422824656682041388) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 6493920523659648335884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 210014640652382) (lf 891813892429758502) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220629) (lf 981894675969933323) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 9150620988537844842550) (lf 3288703017) (lf 3288703017)) (node (lf 12691900407449987498056) (lf 936857583540027404) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178789) (lf 909831590682116158) (lf 3178789) (lf 3178789))) (node (node (lf 51129505521677) (lf 774704902915325980) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576050203) (lf 1035937872303718472) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709957996704) (lf 8781442895090918227990) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391821) (lf 130855843250264) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 900805696441352220) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1116994970222805032) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 828753600028393480) (lf 13490495683) (lf 13490495683)) (node (lf 974947) (lf 7305658340891777351716) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 981884780365135879) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292748) (lf 1116987273641558060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 8781325796003048243212) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 999913477626380326) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044239291965446) (lf 136348502523980) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417811) (lf 1008908577555447866) (lf 417811) (lf 417811)) (node (lf 122060489244874) (lf 936833394820726804) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 999910180299456586) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413228692) (lf 7084387479601361141788) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559213) (lf 126450683002956) (lf 12953559213) (lf 12953559213)) (node (lf 1603340847750348836) (lf 936859783234404374) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 1116978477548142603) (lf 40134926016521) (lf 40134926016521)) (node (lf 94569074278532) (lf 119852807847976) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 891813890416492552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121147479) (lf 8781442902787499622436) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 981886979388424203) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 8486340043499488362550) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 8781370831999322030092) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 7453340383171314171946) (lf 3211535) (lf 3211535))) (node (node (lf 12416458889) (lf 1035947767908483083) (lf 12416458889) (lf 12416458889)) (node (lf 30239992635415) (lf 9150620990736868098106) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338127) (lf 936857584076898324) (lf 6510338127) (lf 6510338127)) (node (lf 3359035) (lf 891817185730150462) (lf 3359035) (lf 3359035))) (node (node (lf 10805829783) (lf 900805694092541980) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1117015860944044118) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143297191) (lf 828755800259641370) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 837764092583575592) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695665) (lf 6051198663690790535176) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857723248810) (lf 6125057710773940551712) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 42334217805837) (lf 9060515880) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 6863008545114027376684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 127557308579848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140754200477928) (lf 1044957170347261988) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3422740499) (lf 105559827677191) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 1116992771199696950) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 855785093665898508) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 8191246178216592326704) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 819740897712603164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 981890278594658368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 6494001593950499291158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 114362497564742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 109960223064075) (lf 2483101701) (lf 2483101701)) (node (lf 6644097059) (lf 1008906378532012072) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 7305631303900850290696) (lf 15235326147) (lf 15235326147)) (node (lf 909391) (lf 855771896036704288) (lf 909391) (lf 909391))) (node (node (lf 647185) (lf 94567060504620) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 8265006130714777223212) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 999900283486847014) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 109960491728968) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 8043645209526441345082) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52233044189211) (lf 8191264172823892541452) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227943) (lf 1071961177267748926) (lf 3227943) (lf 3227943))) (node (node (lf 10478164980977407000588) (lf 774704904525938716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414162721943142426) (lf 109957874368584) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 101165136805910) (lf 1859683) (lf 1859683)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 85770967367708) (lf 13221666949) (lf 13221666949)) (node (lf 6778298403) (lf 981890277923356712) (lf 6778298403) (lf 6778298403)) (node (lf 47833655337027) (lf 1044926382142177288) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 7305676355290286866468) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 100064618643510) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 981879283478380588) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 828747003226963980) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 1071947978161979430) (lf 3383707) (lf 3383707))) (node (node (lf 12282224791) (lf 119852807929867) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 981886979388653626) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 6125057704176870785044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522861) (lf 130855843856494) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1035947767908483148) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219142) (lf 127553415872534) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 100059182333963) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 56628540153895) (lf 136347495530536) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 127555697967112) (lf 40136939708425) (lf 40136939708425)) (node (lf 974903) (lf 101166076330020) (lf 974903) (lf 974903))) (node (node (lf 9731940489) (lf 1035930177937129530) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 864791189785149494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 738667310608580620) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 891813893100847152) (lf 3326223) (lf 3326223))) (node (node (lf 101165137297544) (lf 1117012563684425818) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015777091763) (lf 8265042170506912530496) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087631) (lf 999913476418420756) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 114361960693822) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 85768618475548) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 1008926170010091610) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076843046387410583718) (lf 855785094605422618) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 1035913683047989276) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 9150621008329054142554) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638249672) (lf 7231979445490303877146) (lf 15638249672) (lf 15638249672))) (node (node (lf 1138699) (lf 105557411561483) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 136347495612456) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147973) (lf 855758701897170952) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712130743) (lf 936857585150640164) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 105562176585792) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 900819986133090358) (lf 3288719399) (lf 3288719399)) (node (lf 1720468) (lf 8191102043237306908684) (lf 1720468) (lf 1720468)) (node (lf 3227925) (lf 127555698294832) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505339063) (lf 981890277923455040) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 7010456384819777716246) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 1071984267414585406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 981879282806915112) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595480224) (lf 5903633718300100444168) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893029) (lf 8191093047033168429088) (lf 893029) (lf 893029))) (node (node (lf 95117487743109) (lf 136347495235595) (lf 95117487743109) (lf 95117487743109)) (node (lf 1333091880732491784) (lf 819749696892747820) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12175256455500754599946) (lf 1071984263790706696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893021) (lf 7305703377987562766374) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 127555697999884) (lf 66526963769431) (lf 66526963769431)) (node (lf 3473693) (lf 999913478297468976) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 85767678656540) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 1035933474257403968) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457315872) (lf 7231916392896497319958) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 1071965570348023878) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 774704900767711243) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 900822184887795752) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 7231862342004387381256) (lf 15235375299) (lf 15235375299)) (node (lf 16040911023) (lf 1044943975939096608) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 864791193073483830) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 900814489246040108) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1044916486805815308) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 8191210143922015158310) (lf 3187075) (lf 3187075))) (node (node (lf 1220741) (lf 5771984907) (lf 1220741) (lf 1220741)) (node (lf 97318457409680) (lf 900822185156345914) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955624935450) (lf 999876089399148556) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3457321) (lf 909835988728627270) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 7379517370382741323804) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221082) (lf 9150566955237920948296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 1044939577221431318) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 319495) (lf 85768618082311) (lf 319495) (lf 319495)) (node (lf 55528088969221) (lf 109956263641128) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217821735768159698950) (lf 7231916385199915925512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 7231916400593078714404) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 864793387331960843) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 1116987273641754668) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 693631314334793740) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293449) (lf 1044931881982099498) (lf 3293449) (lf 3293449))) (node (node (lf 12416376981) (lf 126452897726550) (lf 12416376981) (lf 12416376981)) (node (lf 837769598262853778) (lf 981886980059775034) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 936839991890591764) (lf 6510321693) (lf 6510321693)) (node (lf 3473717) (lf 1071978769453793374) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 864776896133988380) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 136347495727180) (lf 4228341791) (lf 4228341791)) (node (lf 135805726957799) (lf 936836693758312474) (lf 135805726957799) (lf 135805726957799)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 8486484144393913319452) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 5460866824533992112136) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040960203) (lf 8191246166121964421146) (lf 16040960203) (lf 16040960203))) (node (node (lf 614411) (lf 9060319272) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 1117012562409111592) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 1044942874816839688) (lf 128106595147913) (lf 128106595147913)) (node (lf 25233924214) (lf 909817290588504100) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 105562445103168) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 900819987743703094) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 7453250294686092181516) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227927) (lf 855780692129726512) (lf 3227927) (lf 3227927))) (node (node (lf 120407194837147) (lf 136348502524004) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 1116998268757835840) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 7010483406417541988374) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473729) (lf 114362363347012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 1116987273641295912) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 7010438362724686807048) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 936845490254118944) (lf 7315693613) (lf 7315693613))) (node (node (lf 702640716170477700) (lf 900814492534374444) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994520702001000833034) (lf 7379535393577343860780) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 981897982089117834) (lf 6051198665889813790732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941693) (lf 8781442903887011250214) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 109960223178824) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622121) (lf 9150593966940080570422) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977352) (lf 855760900920426508) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3211553) (lf 127555160703024) (lf 3211553) (lf 3211553))) (node (node (lf 51129237069845) (lf 1035913683047612444) (lf 51129237069845) (lf 51129237069845)) (node (lf 136352328261814) (lf 981894675969966152) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490593) (lf 792716003695263766) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244363) (lf 999910174259609674) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 837755296490422283) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 1008908577555300392) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 8191093033839028895752) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317522370608) (lf 999887084515426336) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1187979) (lf 100060658843659) (lf 1187979) (lf 1187979)) (node (lf 59926403964965) (lf 9150485875051465343020) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 7453160222693544607756) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 8191246172719034187814) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 6711509003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 450611) (lf 900822186766958650) (lf 450611) (lf 450611)) (node (lf 122610245066907) (lf 8191029990041315360788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 127556637884486) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 8264961085922410414108) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559227) (lf 1035937872303915080) (lf 12953559227) (lf 12953559227)) (node (lf 1603340847750594596) (lf 8191246163922941165590) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 109957874253864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927851487757353094) (lf 1044931879700398088) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023543) (lf 792723700276658212) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 102263641784378) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 837769592020877366) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329702032) (lf 828750301761896460) (lf 123159329702032) (lf 123159329702032)) (node (lf 3293453) (lf 101166478983210) (lf 3293453) (lf 3293453))) (node (node (lf 10805747849) (lf 1008926169741606923) (lf 10805747849) (lf 10805747849)) (node (lf 169328146415636) (lf 9150593969139103825978) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510338139) (lf 114361558532116) (lf 6510338139) (lf 6510338139)) (node (lf 3408183) (lf 882809986475393086) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 1117012562409111638) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805324288167) (lf 738675007189975066) (lf 135805324288167) (lf 135805324288167)) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1116978477548732444) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 6493884492663606050824) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040681643) (lf 999913476821073946) (lf 16040681643) (lf 16040681643))) (node (node (lf 1663115) (lf 119852807553035) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652230) (lf 126450683117608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 936859782294880264) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303956299961) (lf 1071971071530221604) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1812111379) (lf 981890281211904064) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1008906378532192310) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 7305703363693911605260) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 882802289893998640) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 1117019159478976523) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 1035933474257289280) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 7305649325995941199894) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 999906875724726340) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 85770966892555) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 100060658843688) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 936833394015420424) (lf 13356277955) (lf 13356277955)) (node (lf 909415) (lf 114361558630432) (lf 909415) (lf 909415))) (node (node (lf 139275) (lf 981879282806915083) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 7379562415175108132908) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285601153036) (lf 828743704692031500) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 210014640652350) (lf 909828290939273254) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1946329107) (lf 1008916276754251848) (lf 1946329107) (lf 1946329107)) (node (lf 4362477613) (lf 7379562422871689527354) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956297288) (lf 8191246158425383026700) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195173) (lf 114361961480254) (lf 3195173) (lf 3195173))) (node (node (lf 51129237020685) (lf 774704903586414620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414164371814629418) (lf 1117002666804346952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140752589668512) (lf 855785094336987158) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457357) (lf 127558248693854) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 900805692213133323) (lf 11074117765) (lf 11074117765)) (node (lf 2751766563) (lf 900825483422728232) (lf 2751766563) (lf 2751766563)) (node (lf 13490495621) (lf 7305658325498614562824) (lf 13490495621) (lf 13490495621)) (node (lf 974931) (lf 936839992964333604) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 981884780365135883) (lf 1695889) (lf 1695889)) (node (lf 11068532857727317475340) (lf 94564711579692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 5903651734897633214476) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 127557308825638) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 136347495530507) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 102261292892218) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 828750302298767380) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 13960151128) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413228684) (lf 7379535384781250838556) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 136347495612492) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 114359276339222) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 94567060045864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11074289796) (lf 123151745384488) (lf 11074289796) (lf 11074289796)) (node (lf 1035941177349128326) (lf 114361558433800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 855785095276511268) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 1008908580172857402) (lf 3288473609) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 9150422830154240180278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 6272631652368769122316) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 8191210146121038413866) (lf 3244303) (lf 3244303))) (node (node (lf 828750302433935496) (lf 1117012562409111559) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307581975) (lf 900825483691229248) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338079) (lf 8191246162823429537812) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 8191246185913173721150) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 9150485866255372320796) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 126450683117654) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870068535266394310) (lf 7010528444612839030810) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 864785690750451752) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 6124985639985762959368) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857723052202) (lf 6493992592248802672672) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 80999653353768227677749252) (lf 9328951336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 7084369473998944649260) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 1071971069651173384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1153058410315186360) (lf 828755801064947750) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 82814444134824463330082835) (lf 105562176782400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 1008906378532274230) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 891813890684928012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 1044943977012838448) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 837755296490520604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925142) (lf 8486484164185122619456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555800609) (lf 828753600967917590) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211591) (lf 999913479773864006) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 9060401163) (lf 4630585349) (lf 4630585349)) (node (lf 3422904355) (lf 100062269456424) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 936836692550352904) (lf 13624729795) (lf 13624729795)) (node (lf 909359) (lf 8191210140623480274976) (lf 909359) (lf 909359))) (node (node (lf 90119) (lf 94564711235595) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 864785693166534700) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (node (lf 17249018049) (lf 127555698212902) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220755) (lf 1035937874518523976) (lf 1220755) (lf 1220755)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 8781559983183671934988) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875768844) (lf 8486276978811053899804) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105016045559979) (lf 1035937872303800392) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 999900282413105174) (lf 6913040483) (lf 6913040483)) (lf 3178841))) (node (node (node (lf 13221798021) (lf 85767678558219) (lf 13221798021) (lf 13221798021)) (node (lf 3020234789) (lf 1008911876090232872) (lf 3020234789) (lf 3020234789)) (node (lf 56630687899719) (lf 6494019600652427411464) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 936842191987621924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 100062269456395) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 7010456379322219577356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178761) (lf 1044957170481479718) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 123154362794070) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 1008908577555529786) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 6493992585651732906004) (lf 6510321755) (lf 6510321755)) (node (lf 3309873) (lf 122058139484248) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 837755299309240348) (lf 2214846491) (lf 2214846491)) (node (lf 4362592315) (lf 1117012562409111628) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012121219110) (lf 1071939182068957206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490145))) (node (node (node (lf 9740205152083120300038) (lf 102263641554984) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540203047) (lf 119852807929896) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1071957875511640072) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798679) (lf 999900283352629284) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1116994971229945914) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 8043645207327418089526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 6272640659568023879692) (lf 14698569923) (lf 14698569923)) (node (lf 3457297) (lf 909828291610361904) (lf 3457297) (lf 3457297))) (node (node (lf 101165808402568) (lf 123154362826848) (lf 101165808402568) (lf 101165808402568)) (node (lf 101717107957927) (lf 900825485301841984) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087583) (lf 127557308678164) (lf 6376087583) (lf 6376087583)) (node (lf 3522875) (lf 999913479236993086) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 1035913683047907356) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 8486511200076538052698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266164902) (lf 891813891624452122) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p33892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6c075514783d2022c8a3514b81ae03a41a35149899e16523a0c3770e81451e08d914586ee439a8a1c0390145450606b8348a27f1b8c3a6513d819a1bdc371807a8dfb1bf4066513b858a0d1a89cc0d301ca0d1a366c0630d9944de37980cc84f309e4141513587be28c2899c063053a00f403b509981ea0a7c183874180c6431c3eb87410502003c0029098a18f018c3738713218d42e685c8286a13b033484e8214a147005406690a30d911d463eb8750a263090c17e47a78f0e1e9a39cc73901990b9602b82e5225f090c13846f58dea0332896c101068544ae8758210a15f090485751298236053a155c3b50555449e2af84f30ada1512844c06f211144960fe9123863a0ff2890c0e52221447e04682aaa23b43fc15187471021446e199840ca233042c20d910ca22f0f7c203511585f20bfc080910ca22720b43bbc81f0eed1c2e38588170e0604ea3a7c7f50e9d44460698348a21f042c1a4446f80e2133421b846e8ddf1d443eb86eea21b0c6c1a4510b845e16ea884c80d0f19441e02f850aa20b0c6c14851038d1e4406354880b103e20723a3c7ff0e8d422618d9088a1ff19c434750fd905a1f2640f87c8a0c70ce42034775a0c61dd2406c80f10191bee37d80cca1f70d441b65067a0ce1dd287cc67b0ae61ae287bc35106d543d60fe8400a1e70d5c1f283b8905320ac4149076a1e30d441dc87751056202434750ef89a203aa369c0fd0da543961a890e4a1db019c37c873f019a1904144474b855a0334851874a8e93205c3a4473d900e1cf2875c7310dc7201c37150e984461642873c065019a42ec0ab50e586d6415c1dc50e390561dd2870c36b21bf41d434746ed90321bb27f5c65f0d523fac40150dda1021ae236ec6dd10521ae286dcfd30fc5433604680670472433415690d98e76435e40c874aa17342e439e50b780ce433239cc6f3102e1baa369c091009a02b2363c7390e821b1c36986df0f4a42da86ac6f701991b3606686f30dee1b1c36686df0f4242de85b807aa1a7033423186f721a3201c3d050cf8e821f5c3d250cd84720a0a865c4330a3a119a864c11b0da1431e03b8003029d43160289010a187025c860c4cb01d542fe85d80cc8da31b4406650bd900e1c3a85dc70f2173201c37b46d18da21be23afc6d30ebd42de0038462a16b205c38550b380ca00f407a90b180ee4236066908d0dbd42be193806f07060a42856c7f50e3942ae1328bf08e23125428246d18da21c440a75095a12a1ce2854c1e7029d429e40b87388e33206438c50a589aa16523cec8170f39428e40c86f4a1431cb4109509f8e72205c396509da11a1cb284dc7110fea1cfa84cc14f00ee425e3859095902e1b7a849c8190e094246369874084f31d0406686d30df509ce139801d04f1068e04981a2a11f08e414041a38252068a846c8170de5422e037832721130904148508780de0c9c12082928ffb193c36cc6d90ff93f567ea868ca10b01c421b84729ff7014c7fd50838d6e420641486dd1037206c354507f8126068a7ebc4d90b290fee3388fd687f30fec07283f8a07b039c1fe47738a5640f236dc6db0ee5415e82b8774a0fb092c126866ca0f7180c34e436984aa0da283cc13502f141de33886b8a09f413c3ba507590161d8e40f87628daf203436b878d080d41ce1968406a0e30434118506f8cfe117c28f506d89f2141a82ec6a90b4a417440e506b8d0e1afc1d486a0a0d3407c01a50678dba1e22832c67d0d71418e36e8789081141863c4876d90561db282fc0e90b25417640f87daa0b7087c0a281d48ecb1d9420486d70f194166414905790561d8282ac36d20431aa48108764a0a70d3c13e8378900b201432f427580b609d2828c7cf0fc21df23e3c82b0f8d413e4158808a09b08a42dd504b8dae1dc41bd47bb90561eea824c725208f203c3b2504586460b0a821c6bd0d39410635a864d207f20a441587f6a07b1a3481dc5a109df203440787dc89cb139406b84eea07319f41f183789ffb10fc7fe50378d7a1a9281ac3d107951e0640b8780a0670f54358503180e211ba817c7a3205b1fd4388502b88e2178e2f185ed0cd940a606e80e30069409e31390258baa408e35487e72043203c410501f848a091c336501d80e2134c237501b80e21a7434284769aef13740754d4f9b06353c28a8d76a03307e42c650178d0a1a8a80ac56f0b491f4e40b87d2a027034406f8230a02301ac24b8084a01f16b4806c4cf09d9402e1a4900981ca08c2803c60b0c0e1a14336500580d6041c042500380d6125404250018216106c1a44fff863e19227fec09709a612ba2d8c5b10d613fde36086b08b1f025c21c8ff68b17163c073858a9fe713347f94ffb80d6042424980849ff307e42d684cf0b213fde26584ae9feb1334246846e9fe712342764ff18d52101c40e881f0f153fbe1ec86b09fdb0f5c3584feb9056206a7f4c24905853f9e34785cf1fcb202c3f2c81f0fc93f8e1698fe18d521d643ff88229fbf19ac33181fb03fa0e7a7eec55f0a893f6e27084e301d53f6633886010c6a3f5e34786b71fab20247e9c82b10513f4635e8fcf87561a827e6c131033d3f2e33386630bfa17dc19482908d2319dc3484fc989f613f401a4fc78c563f1619b86529f87092419082989f83157c2b684f30a853efe314856509693ef619b862b05a5) (ReplayFast.packedGroup 6 0x164057521f80b609da8eac10d23a94876231915f00f5486e0fc810d13a94866032851d103240bc0ab5217808201940789215101e42d437552158362027a909c309080a0fa2908c5c30c35483e07984b1008a028a906c0f30962011439c520b807e11f42319209a2be01e2903c04d015d48160fd81290339480e2a78fcca403035c2e19192a3ff041c801c053200547f60f68377029d47ee09181f303820672377c30d04721bba8fcc34723ef03a427451f5821e0d1a8c3c5cb230d163629c858ca3e7133c2c951f18a7216528f7c4f90ab5110e22184410cd947b684d814ea3d70c7420891de883f175c2394419a3d6107c20c86b0a3d7073c2d8834923d303a427551e7899a11c28f2c2f10161478e3f887cb0a85478611a9133212a0a028efc10f069147762438470a3b701b410080ea882f105c35851d187fa0ffc1e991d0a3b3157c36a51d7863e0d1a8b8c06d22e147562d68230a3a70ffc8e8c35d0795473e18e8348a39b0fbc07551cb863a08148b351c9840a35da8e3c649238b170c31051c3885e11828e0c63305fd46fe0908160a3170804036918a8e5f1bb439751bd89ba464a8ddc4d908ed35de1958d76a373136423a51b78b8617f28dac4372367136481851b186a20eda808c109202146be01c8076a35b133481851ab86d646a63b1878b080d469e2f48476a34b407c13b51a382a2468684d8288a33f054481686cea33b1334273519b8ab6165217ac0d501a60ff2179c2f505e61ac220ac4150d61466621b9030a32f00cc22c51958a3a055a850c7ab2141464e1958648a19b4334109517d840a16328b5c43708ed45a611c90a70e920a04158837322ab0ec41fb5147a27e0ab28a1c63305f10bee3c986a885ef0bec35782f6a26f189c38050f186560ff2866d0cd0e611c163828078a1db040c05850cf8c660bf2377c09f0dde0ab2866c7070275432e354843d8f26102221dc43d087619b285cc077212e42a2859c32b07fd4266401902b8fbe16821d1c7b910050e6e1cd86650745402e86784628e73022439c427980ce09e2415c0672171209e33b90f0904b0c54876482380e240aa363c0690d8d20860f090b285570234155481f811e455240ec313228d206626090ca902f042c805480f83c245f2403c07122d5201603891688fff078484c47f58112450a3f9c30d219901ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e830f022c0c3428180ce0a02051c08901450ab604682ac8313022c0c4418b8116062a231c06908c5027e044809e894b023c252446180d21182233c06908cd11960348464850b019c142428980ce0a22141c06705050a1e033828682af01940ab415180ca05420a9c06502a505560328154829f01940a740a181120282052c08901490ac604682b0894f023c25342af811a0aba3f8c80f1009047e407811e8fcf203c3f84771901e1dc23f0c80f0fcd1c0640f87008f6b207c3da4755903e1d52391c81f0e451b2e40386ca8f83201c3e04707900e1c1a3d5c817226d1b1640b86c48f2b205c3d547938f2a1e4a3bfc7950efd1dae3ca876a8ebb1e543ae472b8f2a1caa3efc7e10fbd1f3e3f087ce8f731f843dc47298fc21ca207dc7ff01f51fbe3ff87f28f6f1ffc3db47a98ffe1ea23f4c7ff0fd1197e415865e8f8b20ac3f747878f0e1f123cdc7870f351f0e3fa87c28e671fd439946c990321b223ccc8190f311cde40c87368d53209c3544803904a1aa2380c81d0d511bfe41186a88dab2084354465f9006197a08fc701023d03ee37f80fa802b1b5400a46cf8d9e0052365c6cb00291b2636480148d8b1b1400a512b81ea018c8955191876a07a418783e8a11f019c84750a982360194854518983be46228abc4cd22ad44160379104a31f1a1483d5045812a41127fac0711fe93fce0848ff2a31b043480744af812e12ba05ac091016902c604880b0852301bc148429980de0a6214ac06f05290a4e0378292852f01bc14b42c3812a0b0a7f4c0951fd111c6038847082c301b40b040af812202ba056c091015902ce04880b2810b01ac0424fcd81263f320cfc093033d0676049819c8343024c0d0447380e211ca23ac07108e9407621f901ca00b014480250c5821243127e1c06f1f85462e19590ee8e0b1b8440c8705027544ae8958076a313022c08b81a7030d461e2e48034a30b1d9c3acc7ff0eb1460e18480f9080a0cf28c0c0d50c911c3e3a688070e1e44a60f4806706ee44a223bc07108ed1f5e0fc85948e9f42f43c1471d8e9e1c723c2c10d09d110a63eb8784884310a435684208f631e1c3d84717902e1c5a8bfc08901e60b44021809ea2fb04540a7517b85fe45e60808348a2ef043c1d38348a2eb024c0ff9166a2e7048c01a517183ea03aa8b7c0d301ae16528b6c06b00a2021237cc4d90c01033637c80cca2d7123c0425169821e13340755167821e275626780ea8e731ce405149c393860f8c4ea5165863e0d22384c7f50e11458e2028210a2c30234873515f8f3a1b7a8aec80122b71e543c9840ca2b31c643cf515780de122c2f88474a2ab10cc25350b9a1720332847c30d211d454e08790baa2a31e7c3d6c8190f5942ee04a831901d51bce03180cd0de6205c36f807b000a09e23d0c0cd2176054237bc0cd0de61bdc40b88070dbe1e8403c800708c1453e080914d80de)) (q (ReplayFast.packedGroup 6 0x242c1ba83ab07fe23441f18dc486eb242c9cb8ec707562244468829f053a0ddc1ba91aa9d8f038406f806f075a0eac48583ff11a20f8c76353979f764e5a9cdc06d00e2038c06884ed1f6237647cf847f0a2a24ba9cbc06d00e201bc7af8f591e9a36fc75e8515272e1a14343939992ce234413e8890a72f3d7c0388f4d00da36fc28a80e10d421afc48591df11220ce47824fbb81c6037c2c94fa980da01ac619837719113b7e76f8fa90bb63eea9cacf4d0bb63d9a4cbc9970fb14e4e038806f0d0a46da9c8c6370d694e3e1f19065271b101c9c5c79310694e2614d8c6ea70f06540ea538581c203441a45383879e109a45ec25f04ca22f29c0c29f053a398a9bfc29f1df94df607180d109d9484e0f19212a6f70c1c13c46c78d8e0a0a9bcc3d1078d4dde217847b08c14dd611a9373862a0a0a9b8d02908e14dbe26d8470a6db170c311536b8be24b7a9b4c439095d4d9e18580f321a94d962a7907ea6c741f4148536187a61ac29afc54103154d760f3811b02ad4d6e223866ca6b30344067843900ba00d29abc5511ff94d561868288a6a704b40b0535183da055a9a7c0fd01094d361ec81d703b6048c83f5239879e48e29a5c06d00d608bc0bc534980de0a4c01580eaa68f202c3f285cca68b19cc346533f8c5a4cfa819c6c120654d0e28684fb08b14d0632d836ea67f113c2e6533d83ee4a8a99dc7f90ca54ce635781d703aa4cde02a80b0a66b18c404e93338dfe1edc25d5331a08e1f84936836c8a87157c2b78542a65f15941d18fbea65b0f8c204532b80b202d28e2c097012a4712994c423264f0cb4327532598aa3acc23e8eb4a6471f843fd532184fa3afa34fc6bf0d3d4c7e3dd8520a63b09842ea531b812e024c2ac5319a3ae10aa851c43321454c5e7e986b69aaf18d435b4d519aae35440d48cb6a62b19dc881531386da4c463b588150d194c3e04880951aa60bda986c7e90ecd4c2e40593098ec64c1e1a7836ca60b0244049814503b14be61eb809101264be2870c34f21c14c0e1f283faa603097c97fd02121ed4bf68e3861ea5f7202c3b190f6a5f308a40eb52f792fa4bd604b809323dd4bce06c802902c117862f0866ca5e315ac83252ef8dfe1b6432652e98dfe1fa42e64d5985fa036c06783489aa7006401582768ffb1ff437f4cf19aa64ba46ac81ad19e1412e825882e9aa7354c6f24e3d86a24152697ce091c7a06a469752ed84421092975c0910126088c0eb4d539aa606c466f52e9834e06a465c52e78642092414952e5a12e053a971c31b25bd4b8602c80b084a3093c128866ca5bf090414952dda1da0f6405752db8b264b6606984eaa2a312fc219846722a2129a96bc10f09d5477621b91dca5ab130c21985db08cd4b4e08d87a0a5a3023c26087aaa59f03dc73652cd80aa4b2e08082df01614b260fe83c303394b1e33c86b6a58b042c0fb80eaa587106c1a252c189b611d295fc319068d4af626684e8a577090c16152b98c4e25d2414c82910114ade19b8ff0a56b193c959c6d9102148269048460a56343f42a252af895e188a956c7870dd14aae08680ff19814aa618e83f6a54f1f7c40152a5809204ea951c095064603aa382c4810e094a8608a811b19554a7e097907e8f4301943d0529d859208e488f529b80be09da94cc05f00694a5e11b82cd223d4a562e286890cd94a4e1828237058e0ab2948c0e901ae0a4c00e8084a51f07ec0948160a4ff134c93f50bf83c242fc0aa527d83fa0f0c19183f6a4c30f0c822525987b60aa41e2434b820202c21a2c34b01aa0d1291ed0470f1948e61f5835d078926164c2842a932f3f4c35a498d845e49f24c2d1cb0b7525d62df85ce92d3177c3e287e292a71f7c41948c18d7e1ac2437c123033912de91c88c10f7221bc0478089096e254a460d239100621be460926110dd23064b488c10c4a4a344ba923d100525a64608625251a25d404780890f721f3c4b4850512a6112c2b084b89183263492c89970c4e4a3c4c286bd251a25d491e86b10dfe1d64460528f811e022c94689750abe151c3e3898d0c4e206a946c14520d94a2e19183fea51313e4282528789ba1922942c10309d54a0e35f9281875a1a8293fc43f08e149f62dd85b70856472c212527b87b249e631986b0a4ef1bfc93ac6d90ca549ce1a7876b06d549c610385b6a4df202c87f526d8cb617324b4c08b011e13c427c896912e9152e2bc854aa4b349644a9526b89f2142a934c3df0775496692c92670ac241b44ba5267a1fe2034932c6290da9498e1a783e306f549660a2886f24b249862b4895292d3152c2bc8968a4bf1de482390faa4bb0aec81a525b8ad6155a92cd23924af19c4881525581160234917525384521092928c7291005493e2258504a49b06542ab45478ade151a925c629096d49260a4850aa45b159c916524789f21552922c195248713e42ab5241a212102210cc227043203aa492c1450a0d2306044808d07ae0f6449288c1247f0cdc16a523d8ac2254a91dc3d10d6148e63148952a46f0aec30e523590360d4487183bca4670f3c358523185760f12917c3510779489e0478089096d1c969138724a45b022c044922b841a06ea914d1270f96489e406868ca1eb0c8c1e190f48f4b019c3d290d1212243540058282a44b023c26187aaa447024407f80ea8e5f0844397809ea443) (ReplayFast.packedGroup 6 0x173aa1bd06d129150d628286630d4150ce33d86b4a8631414a17c6630d3950b6130862f12e950ae18d8296a41300bc00d82768def1bdc000800d241150a61bf8294a84f090414a54258c4e1732a11c0cb08c9508632992b30d25507e07b86c6a83b19ac1d05097a12e01e2a0dd1bf0301506608180b2a75b0b1c8c146c7a75a1b1a8bec4dd22f94d5611c9354a82f043c08585b4a82b041c1a4483f993a20fc7d05413a646193a9b2c13126c935de03580fd1aed50460268497269d503e11a83130501481e07e9206a81b0b6c897540b83fe21baa04c66d0876501e2e380349fab19c47ea540588020ffc1e783caa6df17a49b753d78262154c83f4e559caa0a7c9eb540389aa15442c85401a802097c13289bca803266c13589aca7ff0aec17c53fd8c6e1adc41787710fce0de432d85de92d316fc95c863712d14fee18d8292815b016405653f98c5a17329a3c6730b7e4d1c3474feb869e3faa9fbc4eb09354dce2ed9372a7bb06c49ee53f5853e0c1c85853f38dbe01da9f8c1c3015d3f567ea86b4a79708d49e553ef8e760a0a953d2a70b514fb62a8819ea7d7078407c87a08e5f06c4078872ea05f40bc23353e98f1a4f9e40690fea7cb01b40be53e183de14740a8423da7c208f29f1d06d0b1d4f8623c8027002e11629eec2d1013d08f69ee823ca7bf0cdc20653dd826a14329edc1ed2741073e0e786b0a7b3045409d53d7853a39a29eac08d04721b22383c7070e354f46225926aa79f01b40bc53c18cc6141a9ddc3770ffd4e1616880a2a6fb1e7c20ec7ad0949105e20e84169f3308d414045dd8c6e177264ac63707c64b1a41dc76b06e1169e33a868c847b169c035823d192a3e649be938519324eec2b5806b0a224f3c4af817110754eee038806b19214e16038806d27764f049e88dcd1e32144c9c253d180e23e729e7c1710b694eee037806d08fe3b4c6eb93bb1e494f26347907506d94efe07b829f060e1eac3d086df000601da9ddc51d270b0a7c448423d847a32549bec07126fa35d423f8d7aa6fb01ac612483b8b3a30fa11ec479107608f47ccc071279e3d2423f8f569077169c41d841d27093e2e7c584811f493b3e23e847f1f3120ee2b581710b6e20ec9c2483f88fe3eca41dc47926fa01ac2088ecf107e4eec1d6860b10754eee0358c98a73f14744af483f898a01bc036806108fe39247698dd71efa03d428e883f27753b3e23c937d00e23e841d6860a907711fc64e45ab847209e22d3d3bf0b4e20ec2d58ecea3c318bc1358371216f4c342ea45ab8b56325423f93d11ead3b3e9df85a7107616ac0388c9527a23d22763c30d216d1d0614e91e08b57038403886c10e823b3c9cf85ab1d8d4e7e03893851e313b3e36080e108fe3b3c2d593851e493b3e9cf8fb08e8311e407180d100de1d0423f8ecf279213a47d853c98d82038406f806d0b5e16ac7248dd70ffe0dcc1bb83ff1ef93b3e76d85ab1da51d06038806f0e823b3c2d593c08e830c1c14f93c901ee4f540f68740a7ab1af49e988a4a79301c40368dcf0b56373241dc5a7277e01c40358c95192201ac64c93cf00d64f24037806d004a31646188515243e312c9e886c10d7a16bc9c28c3f18d60a6c45280f900c219c487f88091fa61ad435c84c7080a20ec9dd53d3905243fa9e8c1710b754f3e0358c76992b11e411e4c8f992a11ec64753cd8d120eba9e5c29b26f5437e86f9306a79311e407180d100d613a464d53c7832a0d741e35311a62243ea9cdc29d1cf5169e23c80e301be169c2c9939a8b4f038c06f806b0b4e164c65053c58cb20db22d3c5a706ea261c294895ea78301c40378ecca77f11e49df80e301be41b42ca53bf9afa08f607180d109d108ee11e823b0cbd4ee61038178a7131e8c868902d21aa00240a845a78b2e0dd49dc85a700d6038c068847909da326262ed38918b94e5e439820d124d169e23c93c108fe4efc349880b10261d8c3ef85a70b42159c9cb825506e14f0e2df85cca7430c4c3a0539781ea038c07080d100de01b42768dd71da63a440f0803d053a08d403b912b0dbe100c853939700de3b4c0368dd7060e1ffc141837327414efe9e0847f277e11e41ba80e301a201bc01284ed1da6487c748829d11494f061ba93b908f2038c068807109da3e729dfc47901c603449df84ed1afd17fe3b183708bf717fc33085faa77f11e41ba860aa77b19c435a53bb86ee0c4c85f53b98a5614944b5507787be41da9dbc3d307f94b4e0f392d2a76b202c9d9c76306d54ec613290f6a75f09ac31785d4a75b004c002921ca70f0f4c9c3531d8c5e4c729d5c55f21b91a7e34383a90d3d46ae1a791aaa7530ce42064d938a2a364a905c42f2415395672a82a11d4d4e9e19c88c6a74b0a6c14e8c6ca7474ae4986836aa743037c038806d1bae3e741bb85db1efa42cc7da539786923c927d4c3db07490dd67dd9397075a3ea40378edb00da376c7d8837519264e5c07080df07564e8443d837707fe3e029d0c29f273f477c7964fa980da3ea46ec80e301a213aa9cec8d9130609f444c4fa9a72e0eb4037807106ea14547678f9f19264e5c07080df07563ea443d837707fe3dda7d4c06f00e23b3c070829f1d8f477c78e4c9380e201b40358ca1186614546494375a72e038406f8ec706ea0eb41d583ff1f5223421bad397075a01b49cb80e101be))) (q (q (ReplayFast.packedGroup 6 0x3f1cae4d5bb080d571e9918652ab8b48f41b651ef832a47baae1d4d504be29baae0c34f274556fe2218476ab7b0ca49b155bb8db21e3a914c675245156e607384e6ab6f0ce455b55b5866e0cd452e55b3866a193aad8d0930f3d1ff619b87fcab5f1f1c2a255ad8ae64e42ad5c339144d568e02c81d8a5170f2c94583c68f8b1f143fb4abdab462af419c8a28ab470cdcad155a986664e3aad3c2410bf956960f29516ab470cd452f55a18e0220b435a559f8e0220b435d5345aada4acc9a2559d869e4152acdc1d503b203fc05842d3866a0b4a9fec67d27f956661a7867706f1565e19984068043024c010958eab2b56241e25593828a416e82d92e103b1564626a8592ab1f0f1c1e480952b11563604980950791562e7bf859d1c7556261b183650069561e10f81db01fa05e2ac2c3130e81560e2b285a0ab0315942af8b14aaff159484c50c980ca4322abec6bf231d55ee7aa8f4309623492abcc225084d53d60a294f4aaef18dc820556589e21974ab255758ae62e42a1dc3eb287555ce12f836aa86715e4a1955718af24ef2ab7d2b521fd55b631b864caad717f42fc956989b640c2ab3c13526255596a4f850aaac72c9c2b08b16aac3407c138547fa8fe1d5aaafc25f29a95576380955b8f161032aacc26b2049555e35f9232aaab117c2ee555384d6554633890ff1fce202c32d93b2aa9f0514286554d90061ee425a545b8ace516aa55c56f2955552e2b2855f17b555261f190f8aa8f09ac1328a28aa8b55142b0855f17c55516600856517bd550e8239340aa830514285553f96560f8c5d0553d8d12171c336553b980a157c604553984d60994517553789e62feaa9ac5790ade2fd2a94c6670cc654a2a99c265145954c675c829f18ed54bea978b890ac22e6aa97c55f0aca2e1aa96cbe10ac22ff2a95c26b144d27ae4f4855f13d554a61478600a213083488455278cd20f12a92c1350379548e27c850520da10e4a90c05d08b1547e09a9306aa3b40742fd4bf18a522fc2a8dc25f152154661ae83f307892856a8c8a010aca2852a8cc5690ace2f8aa8bc0f927955446a8885650ace27f2a8ac13520d9544e2b2856713c926ae2b489aaaa232f842b48a12aa1f1a24a04550d841a4cb2a85c4f92a13017c02d850aaa0f0f8c7f8550586663fc2a81c35d0d0e19b2a80d04729a950ee1d3943a8daf1b5c347503ba0761a4aa7fc35d079953f61f191aaa9f718bc38054f984ca46aaa7bc26b04ca287aa7ac22103b553ce1488600a9df1daca7754f18af22fc2a77c65906d553b610694c4a3a7067c8e983c8a9d732f428e8cc4a9d3007488254e78ae61ad2a72c5bf0ce63f9aa71c34f0d02197a839c3db20e553869868370a9bf0d7434483a0a76b154c3364691a76a1a42a6ec62f2041536e339868ea9b308bc2db54d784d653561a7836aa6b711149ad483b90761aa2a69c1830aad49ce93986a8a9a30f3c1ae83eb078d533e3318556a99b08f446554cb80ae02baa64c20d21950dbe986836ea98f132c2d954c587c6521a205c72b0f2608341e89035078a060c1ed922b0816026419682fca987040c05754c187b6101aa5fc26512e952f63169346a9770d7494a443d887a20d28e9c19f23a552e61ae83f5078952de81185cea76b0d3c9da54b58d0a1802a59d0fb06da0d3c57954b1830a27d2a3dd47b0d1952be33d857921b952b607383fe8ee715b43b95173812e1414283843922e552ae2b98beaa9530f5446054a7906a355a4a0c23d1281240e11e8902a94b0c8ca51c1fd07f952860848084a93f04d41b6549d869e0dbaa4dc3db0d71526635e86b0a92f0cb420654958cfa0f8c35b5493842e03aaa48d0572361413e1ef90ff209e46c283ad0fb20ea43faa47d39127cf4f9c417548d873e522e0fd8129033d522608684eca90f1d9498353c58e021b544059047278a1a3aa42c5bf0c4e4ba29c8c6792721520e95c864f0536177aa40c6850bed51fe8238370a8fb1d841b5547b8bfe202aa3cc3db27a5442620691090d1d51de00f8276a8eb506c0bf5473a5722db2a38c34106010bee17d840aa45f48bc82b90f6905320a4346546f87be2dcaa36c6010bf2180c818546b81c200d2a34c6030bf14c2e9858690a8cf1dac98352c78c6e4b1a85fc065217d51961d3839aa8c70f7c87254618c4e1aa2a2fc33924ed517618c834890ab08f442a545b841a06e2a2cc1f3046144068808692a54f083495353358ad24cd29eec0f927b9177633c85dca6cf02249b3543981ea084a96dc4cf25b548660f79218a7ff189ca1c4d77812235da9eac63327fd4e1602193849f17019c9ea4ecf9d9e3e2a9afc1eb26bd515e11185b6a8ab043c95e52c5863a4b1290ac0412429152e279854a8a8f157c2a352278c52489a155c30f0555514e25f881e903301a440c50158abe4052a14c24b2851503602f940ca80707fca0153ed83fe4fb2a28c31f2001513e1f19064a89b081485952dd82064b728eac1f923a9479608191e4901f01944074807820e201a3fac0ef0fe94d960ff9364a69f01349a7520383fe480a7f4c3211fd1512e2af8565129151262ed86c6a88f1374a22c32501d5510e09a850aa87b1894a1e92270f6e189437f544184d60b5aa1fc24105213f867f082d4a87b253ca1e8633116150f6312808d011209ac7f082d6a8770d741ce543984ca) (ReplayFast.packedGroup 6 0x4e7e2b983a8a733176c7ea531f90520ddc98f85a6a4eb19bc35c86b506ee176c471868913293eee1d485730ade256a45ec3a924ea0dd434386851f761afc2b9866312ce22449cc856f12b6155c4c3863312c622f44b4539d8ae624ba959c0e301a201c403584eb093d49d645283a901c6037c0688017004a164c918898f04ee13ac1328e92a46315cc4b54dd3828a06724c3c0df004648cc35883d70339260e2b988d092ff18b4af7495f8006054245ac0e3004e23cc45a82bb255d24de959868e923301bc03686690cc20e8247bc76306a2559432f48d998aa176c63a48998c6e374a1d4c89912fe099431383a92aa2261a45cc3d124610ea611e8937075201c40368017004a0dd4301897f04ee09946cd939f1d190ea61d480e301c219221d4c9191172261c4bf823d126e23644c186790c6e1f9c96383db07524e741328968875301bc03683a907351f9e2df8627105a20bc41887e50fce1b64a4148d980e201bc30185fa9173246446c89830ce61a3c4048fd310161d8c31b92c707b6257c45c90f704ca25fa45cc8b911ee0f3c91bcf0b0576549a4afc3350c5655ba46cc06f00e225fc313867121fe20247e9876d0b86257c300868911b249d44084f0b8c6648da46cc8d901c2037c038806b066a22e4319861d0576100447b835707ca0de435c837b053e1474641491981c2034448c834906725aac03780710bf608f449b8603130e43fc4048fd31e16170c46c86890c015aae48c833901a203841a489832d56261c339868f10221b6431b8650ad570ce4038806d06ea18dc790939f1b693c2e1b9891901c2037c038806d12be0ffc1f1944f1e1614746d256a98bea592a4b4c67912d14f7602093dc9aef08146bb53d587a24f529c2c0f32709515e35e9456a8ab122ca2a521581e24852913c565244d3f463438fd08da30194368498d8d82263220cc103083145a61869168a71301949c4500b8bb6402c9b956a783c259aa39fc73f0dca01dc0028282ad4b16844a986b8ad470d0419f80eaad43158436a569f821a43ba920d2410d1d5716ae29660ad3b08342b385a2ad3715bc8325471815251c2651cecf19455a667af851d1e955a5e0ad83a0ad2b198c332813280430f4c049809501b2036c8e88020ad2703f4058546b81b651aab48c7190dc1580e3389602ad1f0f5c11481daad1b08141fe568b8d1217f2b44c4f909fa41fab43c1f320fd5a161b0907ead073ac414e8c72ad0300d40c8958e9f533ea436b50998ae64262b3fc145044616dc0e993650a0d49c62b59271081159f61a89674acbf097cb2f567bacf62d942b08b54acf7157c2b28b52acf30aa48d85677812602541e5566d8d5a076a772c3df2b2d398604b966c8b231644a018d19840a0f1a688cd111dca34641668e6e9a23398416382d11a21398667e82c91cc12a761f183df153959d61ef83b8ac3347cc2ac419383265862b39c319063e1872b38c319058556e606995b8acdf07f483f566d887200d2b35c11502a159a622284ae8ecb1d941b5566798f23c0c14f8ebaac0719ecb015665864e0a4ab31c1c3038e0602931c67d24c54b4e28e92d2acc30f7c204565fab2e48f487b565d9e723d7c3598f62831f063c2ab565b8bb62a6ab2cc6892ca219b2b27c3df15d52d8e5b7857316c558e601d8078a70318c416c5135ac9e44d45194c45ac7231149c08e52acaf097c87b5655825a19b2b23d6471eb159461af9650ac3f01bc070961eaca701648765645840605fab1cd6452c7159461b08034ac9f0f8c1f28a44ac9b08f4444564b86520a4a9dfc067277d59261ef86b922260eeab23cf5d0d663cdab22c2a10536315263ecc7d1e0e590e14f8ebea0df13cc2bc906eac833f2401a81410a0d58fe0ed81d9042e41fab1ec66b07392bbe1ef83e315dd58ee1ef83b6ac733a8c9c08c62ac6f0d9c21d46f780d21bdab1ac203073558ce3b8882e824b0494093866c964b19c45925493843e524ab18c1f707f958be1d5839cac5b0d441a78af0ac5723dc2b988eea5f74bec87f5059a0b25252b14c339271d589e21c962589ae12bab11c3df258d58862b094aeac3f01b406f83fd0735587605481d6a69b086407580a92699586e19c8888ac3314042ab56178bfe1fe2b0ac62924ed584e1ef83faa7cf18a488153bda7ce4ef28e6c3ed239958460c683c8ac1f18cc819560d87b202a41a082fcac1719d44975609a16e0daab03c1950ab558163318504ac0719e45fd560181aa034c1ff55ff844616eaafec31d07fd57ee1f18406ab5f56bc40d4b258cf619f459255f9a7161ada83dc6850d7a41ea958c67b0af213cc95886b4abef0f8c84092c6abeb113c98e46dd8ad61b72af9c44b093957be1a795ef0a0d57c61a69054abdf04d482a54078b8a501aaf6c195078d57ae09a95ea905319c4414531fa63e20222e9c7e1208e0dc41b581350cb6174c28555eb88961432914c52724511fc61a7867d0fe157a63aa878aa62f4c5c3fb55e78cf613cc2bc92b10d7157961f18b26abc729dc2b08a88aa570994a95550184d65402af0c18303a9577e94195dd8cc62492aedc6571fb9576619c864eabaf1c04aeac78b27bd174e22585d2932f265c2d15059a0b25352ae9c66b12495746225954eaaeb15bcaba547f84d651fc16b55cf84be2a5a7f0c3371fc15736add8652a2bb457432955cb866e)) (q (ReplayFast.packedGroup 6 0x8f4038806f00da3e8c76d8ddb1b063f544149399098e119408a81ed0f4640b40a84375830e19c41d4802700da01ac293906d1f76256c0bc855f040e1a3c27785a4830f0ea4013806d00d6061c2b9837502f241b410389790abe25544c7862d20b9061e013896b06ea05de8368fba814b18a49974027804e02947dd837502ee061c4b54571a61220b20c3c18711a20fa6338813521bd061e037806d030e4f4c1ed83a506ba23bc1ef83a71215061e037806d28f20e6a0bbc0a51f760dd407180df0b2605dc4bc80e301be164c0c384f30752157c33d8375026a05141f488e3069e4c1c82a87610c4a3f4c3e3865f0d6a3f042de827f8c6a09fa0c3c07100da061c6df43e986ea038c06f8593075205c41d393970b52393a0c3cf5f0a2a3d320bbcc930cf60ea409a80df00e201bc03680230a4e3e8c76d8ddb0a364c7c0bb81a5033e386c8548713212220a4a3d829d281d05de33d83a90a4e01bc76d806d1bb601c47d1851b263e04d406f8023028a067c70d81e7023642a438687192622061a052c0e301be164c2b880a506ea13e42aa84a32512009c1d481770e120dd422583a90ace25544c7862d2a9905de33d84f90aae060c09a80df00e201bc03680230a4e3e8c76d8ddb0a364c7c0bb81a50e4a06741d8931310520d5418981ed23fa1d3c1f4417780de13e42ab80df00da008c492819d10920d74a3283a4814b0dd427c83a9004e25ac422867109f2155c0c1813500de01b42b3817712160834a2d94c5014a1c84468834d1fa6526c1d2417782ee2344af78629128915c627c80e301be164c2ab8183075204d401385730ed215c40d2884d12d619c4392890b106e4c4a392c72528b521361d4857300da01ac941884d202623441d5817e8ae313e42b9855509464a24225857106a20db43b387b71f7e2512426c57309f2242ca62820d108b249442e4769875215cc27c80e301be164c2ab8183026a16642ce8769121605dc468892510ba4c1c82481b8906f0ea42b9806f069e0d44468943b2c551da62ce85990ae613e42ab8183014a0d442b8894512c6516c3169250814b57141b685710ed21ca4a2d40278cc624940139013075202941ba806d00d605fc34c823d25664e72052c0a5004e0ea441b85271216009caee90130752029441b852700da01ac42e8179041a4fdc09a94c512ce1a244684837804e198c1d48837124a4e5a41bc027014a577480985a992d60ea407180df00e201b491885931b2214547224271a7165982052c027014a16a407180df0b260dd41d482710cc601c4037806d1f463b6c6ed927510661f7cb4e8709924a21ca2d4c027014a09c41d480e101be4e7c4b5868707fe260c1f18f390d323e0a138c3a9124e16a41ba40a5804e029413883a90b5315cc48540a584e23eec1d482710cc615ac2ab8183014a08341d4856b0cde1a3440587770ae6198c38494830ae1029633182710ad6155c1d4866f0d1a202c3918777106e009c05285a88e13198c1ef857190ba493447740a5875219bc34688150f26103419c80a50ae22242052c3a90d1a20543c9840d06760ce49ef85650ace1a9c204830903e2202c3b1823d00e201bc0368061019a1bf437a86fb205a1e9c3769091014a1c24989947b069e0d54a078573268a4d442328da08e1301840f887ab0dbe1bec84880cd205a1c24037806d00d621140018005008e00eca6a86d1050230aa422c1f100e201bc036806b00f621146138c3d18760ddc08a9194908b0ea42b380df01a201b4035823103864f6460845a98cde0ea434688130fbe16a241bd22d106d0d0e2b2870084e30ea4013866f01c6037c34688091fa6231c344859304e24e4449142718cde1a3440987df2d3a1a244048fd30cc203840688017004a20a47ea83df0c6a374c1a18895109a2104785827110892256331924d11f90d0e07080d1002e009444a88f3116a3c2c138c33304be0d0c1388e709ba740ac34648c7875219bc34688130fbe231cb4e80270cc6374a290c11509ee14826e9c06d00d62494809884902f20d3cab348c7804e19bc331806d00d6231c1a78925202641e4989497f9e7a176c7994933832a22f61e983c690b3131c11a900a84ff128c30d402792fe21646e988bd01c6037c2c9866301a201c4037806d00d601840138023002e24cc23c8edb1bb632847d18925095e02bc0cf8faf1a8e386c0478433097e00e407781e700f21b7c3ce90b50f56118c13f90a892670ea4337823d0d1a24cc815c8130abe40aa4bfc8bd0752149c4a2885912b6157c9fb89670d1223441a793c1026a18a482a4859875222f433194cf29a6149c836814502ee25144b1885912fe2342a69d4cf01c6037c2c98dd3117a0ea4a69866f01be01b403580230d1a20a440987df2d5a067411096af828a05e2b56c663249a5aac42485670b415aae037806d1db60ddc6ed54d382ee533a47ed39111f951961ed882882ef037c036806b00460e9ca3283eb033a08840a28176a99f038c06f8593299d5196037806d28c921662b3856510b120e60c29126906f20dc92a924d10714fde11e892f01c60344038806b128a4fdc22594bd12c5520e1a883b89ba715ac7dd94830cc6037c011906d1ba6155aa41c3a9273e3eec2b588bd0cde198c926885d0ace520c4c1834f2a2a4c1c98987690b3a1ca4a6981b8a90701bc03683eb28c9) (q (ReplayFast.packedGroup 6 0x40c2ba8c4c52ea233129bbd3771ff632eabb2c41b196d5d8e0ba8cb6aec30e2465b54e9a9d20212bafcfc12ebb0e0c65b45ab811a16aabadc12925915d66046808f196632fc26592a2a7e70a1c41590a700024fcababd0c5198d5d5614d829f198e32bc60790c519815d4e2ed84c721a21cf4231801326e55d4625f8cbf1982025c392574f996e5d360b6974b981e5d2623f8cc2ae8f05ac65681df251e32aaba2c16d196d5d0e2ed842f098e119a822d25f29050efe1df83d9208917862f385e0ae83121c9b7573f87b202a40ed573dab2e48f4ab9546f8a0e24944374d519f1e11f464c45c18b8235425a1d46f17512ab65568b0307ca2d02556c3e307be2bca54fcb4307c60f7c57a4a9d953a2a7c1f28aac96032c041f28b3eae7703d4108572d87a25cb2b9ccd7909623302b54c4db2d5217d40198476ae6f078428a8154ae6b04543685713811a5c4ab99c4db08ed5cc63d093892e5f0044230572da06a07f41e2572b843a16d2b94c21d0b6d5c9e12a93d4ae4b170ca5a572387be0f8c578564f87c6593ab90d4f714c15c7e31882d6ae3b0eac1cd571b80a60212b8cc3df1fe140564a99014ae2f0244049947aa65b4cb4a2757158122025435586ad05fd5c4e18786d0acef0f3cb3b52f78ac24bda8e2c63323895c468288548a6db025c04a936cae1f199433485f6a56f18ac95b570d813a12eaa64c567299157161a895c499e30f8c678570b86924c3a851c4bf21455c261ae967698830254049835d2069304e620970918260b1c60b570985920b3462152a78ace4a9ab83c3e521b95c160d48212ae07037406c8592ae0302540499159879e0f2262fc81922b24d7a620cc1518820b4462f56ff86920bdab7ec03300620d9ab7dc5690e0149d62ad92750aa95be61e882df063a0f2c0fe80eaadef1a9cb5f49dd93ba2d942b389da93bb158c2af89dcadeb1a9c2cc904093d727ac2b3856317355bce2b2856913b95bc615d83d127aa5bbe17f8101015d57e61ef95f92cc15bb62b38700add70b7c36952b989ae464a7f2cfe525714ece3f293b30cb6174280cc5512031551e316955082a704540a94285846a0a7414250e18cee4382a8dd5472a362b82b74c265136142ae8558a80adcf196c1b556e58f3a1efab71c6351e155b863139550adbf457c38256dd845216dab6dc2bb24715b6611a96d7860e0a0ab6ac1ed2cd55b4e313862917a55b4633b9240ad9f040c07e849e86eb01241ba43a58d120e92b66c6332d97170c30e56c984ca4beab63c32726c55b160928034ad87156ca058554ad830adc81a5197803a465a05ac05501695afe1329550ab8f571c2ea56bd89ba13549084d1983fe3462a87d6512a1d3176b5e8c5d18a15af6b5e829f053a39cab5ece5b05423ab2b5dc0f701f230fa74bce87098e3a5a717c0f51c5d5ae6019802b004a00741e99594ad6f090490f50cd822a07848665693809a5a4ab58c2e1068957be02e8504a76b0f941ab83b699df4ed41e545c1ad6257bc677444d85a203cc00980070e761bb439b809f270a09bc2b486270b82113497456b58c6e19e482056b3812a0c94b4f56b1836233bab56c1b1034e3362b1ec6632c792d0e5a183e5160951262639448ad57106c8b255db8ade3f4c3e395db0d694cb69c5932cad3b16cc08685b6a36f46dc3245637a35a007c042562b898e10bc23d900a99df33bc0d38cdcabdf06b46f14937926e194aaeec26504be2a9aab0c0512ac1562e3159276a7b300f49ec5567807a01e2aa9c29705260e2c83e554d805a1162a69c039013d533e267916f09d1531e08d8150a937407c90f547b87ae075aa32c251058550ee12485eb0525507e29c819ea7ef179433653ef86ee05529ecc2a100ed4e7ea91855aa73b476c0bf53998a2a14ba994d32922054e5e242846ea71b10cc25f8462a6a300e403c53458c564cbe3138acca65319dc33a8b08a63f034c07384e8a6271b040c085b702f2141c1d3931184064d4a8fec01b23f94ace1ab83b8a4eb07fc0ce5231811a022c66d4d91861a36428fec03108b1468601980312c6d46567fd85baa27b0dbc9d750c1846a0a0a83cceb506ee3cca825c05104ed41261ec902b8c665262809c6bd0b753f56ac58f7c9f83092419082909f7f041c8864fbb89a610fc23b4faf891a0212722c7a508c6376e006801304f1374e96383392719368618f91411ffd36467c593ee9b070ca414b4c938b0e531c2aa47d58b0a062438c87d4987b18acaa94c3b8c6e25d44ad87e507b61fe49944c2796d60f945964c119f9214121f8c21b07e210824eac3db04f60e724c1c7ef106125e6256855492cf1dac87b495ba58e436c95c48fd874e088421048f38ad2495a477c05f1cc1231e2ed8f4e916b0c1ca0f48958cfa412c832489183e6024c08690c08d9f10c402586ce909b018c89e4849a0fa0a52422c5f123b920dea1484772b7e00cc1c582948ed307bc289966a8e9f13149bb4725821201ac10289d48e13025419080ea8e0b12fc21984608b53045c0ef81888a3704a49f644ef80761c121d4c1ef23290dd6217847b08a108ee13285d4830f09949d141778b863c2a013c02701c6037c2c983a900e201bc03681870ce20dd434988091fa605dc2b990f91f463b6c6ed8d4f2d560c4c28d9399022a07b40a7823b234105de0c38375004e038c06f859302ee) (ReplayFast.packedGroup 6 0x175c1258cbc85b701d4658837703ba0b6c8948155195607fc662851319850b6e03a8cb106ee077407380e50e2640b4848913b053a0a7c6578cb5196e47d480082db195a32cc07a808d04724d5441285d71ffe332289dc07519620ddc0ee80e52742503c84780f7195e32cc65a90b985b647d2522c5c30c2e17e2392c6df00fd0e4630b8cbe849713047dd8cbe843703e407b8cad2ec6303a0afc0f727b101d610d8075181e5d848bb407582be086c0fa8cad01ea07ec6558201197201d406980e500ee1b7c37387490ebe092c1488fc1046609046598caf275a0aac89d8cb484975d8410d415f8436039406f80d9007a00fc6578cbb04820a4c14886890722057c94c421b80ea32a41258cc90e4a2914ab3821a948b32a403a81dd01ca303c10d80f5198642e40aa902d0dca01fc03b847f007a331c65e936b195d092ebdb8725277209041248cb3049601d40698cad03e607dc65583cd197232dc1da96ab196632bc65a82f7058e287210dccad03ee32e40fc8cc504365edc167c6b31991086e65681f7197207cc655807501ce039406f80d9049609041248caf19660f341da821d2926086c527899f148a159c0df872b0e521aa43c882cf143a525c17b50b9981e01d40728cc30a2614546628cbd03fe07e4b548cab195a331c66480f526d6559c85c803d195d1c968bb976302f60dfc1c5872508865d7a392d76302f6330c654917706e632b403a8cbd0a2a5cdc38a87a70e4a3314262859d26ee5cac5404725997a45dc1c5837f070601d48e0824925ce5edc2e18cc90e4a17da8e0c1ff195632e4bc58cb2a2ef01d407282911f82092cbb48cb3197a45dc6548cc30a2a470410281ff197232acbc5c3cd076a292a8e0c0751f820394148824b01a60074bb48cbd22ee32a40428cc30a2a5d8c6568cc50b3a2a04bd685b4a2ef32cc10081fb040632e465583cd198a330c1da8511149501d68bb8ca92e8a01d28bbd1c122ee01d2bbfc7150f4e1192bafd78f198d47060728291003a034cbc58074a2ef470466385eb0be2332465e8725898e0dccbb18cad01ca330424b872519725ec407c8cb722ee32d28e0c0d301ca0a4c00e978a80eb0394607807525be0a5c65782a12efe32d4654975f23be330203accc7181e018c0ee80d301ca175c2f585f10bde332465e84c700ea32a410081fb03ea32e46558cad062e022c07a920b0dea32ec86b91c105223f041198cb305560b1419a83471969470606f80d9051e5dfc1c8815f253232ba03accc70bd633242f88cbd098e303cbd98075198a08140fc91c0af67303c06980e50522090465782a1196a0d24bafcc0f196e0a8465a841b082247068e08cac80eb32f428e8cc90bae07741b981550e2a1e9cbd9846700ea003400886d1062e0c44baf8cb8af6f0394bc88292af6b110428557b38a3a1192ab3c3731f8232cc188808d01ca0a441208caf003a0a5c069978b2acd5eb624b8cc6aacf303c4108cc7098e17c465e51c1998e303c07a8cb903ba039403191c106e650fc7e08297195e32cc2f885eb197a3324263815d0dc65d24ab351c1998e303c07a8cb901ce5eb465782a1196a32dc8e08cc92f6232f42f88836a383034c07285eb23ae0d2497383d523815ec60ee8317098e5ebc28e8cc503fe32ac950808b0da15ebe9c490bf011a003465984670bae4b9abd6ccc7181e03d4072824126d64b7c65e85d70bd63324263920b253632eabd5c37305215ea62a692aeaf4f08040b0575faebe32cabd2c24104ed1c9619381092ec632b40f0978d1ff602143928cbb003a331421782930a3a175c817d02f02a95e8e66083211966023418d8cb50652332403283030f561cb407480e50d6633142c985970b5a32b4bd0c40504295e7e0f6806506ee468c86a90e70e7a003c14451a38012002c8d1535d86060c6c18e8cb1197208e41bb828921364d72860c29d21815e7617b82c705422882bcdc4050f561cb437d842906e60e24909919119520ec465586d12e76044cbc3579983c2078cbcbcca9072632e2b2ac39302c204acb2a5095a12a01eabcac10f19815e4e65f8fbb19795dae28e976aaf2317ac66353ef9fb63302141c0110026054484d82829feb3fec65d8109010a45b47fa8caf197a0a6cba18cb7196a1e8c8f5902d27de32e27fac01f1fea3302bc7c48f0be24a44238578d8032033cbc5ccc7010a125c660578980d6041c07550a986e60e4c8548ca8af0f06940ce578583c60c243d5415d811a0c3c86a40cb819605740b58cb6a2a70c1c1868cb522a632ca065c1691982032c65c838f072e5e0c65e84c72ea20cac664578388863fd20aec181070a32e466080cb995a05740368cc30196033c06a810f021232d46078181080a0e241d383ab19620a7c5328a5b0a4e14a452f8fdb14ad032e0ae806d06e6330cba28c0f03020e241c683811962032c65e8443235a5e062458cc6819702f406584bd08fe12fc2638cbf1992025c0758325063e32cc65a8239053e0a0484a807eaeff0a74bbeccb7071232c294cc43b25315dee03793d900ee32bc01b8241007e00d421d8cbaaef307b465b9777871232a2bbac39319615dce3248cc8aee3035406b8648a8770c0c1828307061632cc658943b19915dbe2888cc2aedb092412083d123815dae0b08ca8aed35dac00e976901095dae06b97672ed3123c66357678066))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac8a98031004600a405c81eb03be07a46628cad19724724bb192c5064e33246078cb519620a7c2f68cbd103f5d24a2445ed998e178c23b40078052008c03a881f01d64d7c4158cbd2d523324014802300ea00c400384c9198a33048d693ef25b5001e0948cab03be20ac65e8007197e17b42eb8fba8bdb4efc65891530052008c03a881f01d603b44158cbd000e32fcb55812d025600c42d58cb30c3219b466385ed08ed20aeb548cc92d5600a40118075103e03ac07693bf196204a465591530bb6131c7224007ad6232f4b548cc90986128cb558029004601d440f80eb01da001c65c93bf196204a4655812d22a6044c01884770bae20ac8cd8cc4ad635aa466493bf1962176cb558029004601d440f80eb01da4efc65881291956454c25f8e459c8a077c9afd2ab19593916ba78e449057019c04581eb105603341b990ad08020ec49af56ab8052008c03a881f01d6001c65c93bf19625d5465a8cb7070a1044b0056a9903e331c096812b0bc219225f6c385196d207e40f800719724efc6588129195604b49ec8cc11992133426784cb197a33142ae8cbf0bb61504b5496ab181e03dc07a8cb5195a330c28891c117d95aae6558cc1099632fc2678cc50a8213346649763195a03e465a96ab1f7e17eab55ccb11982133465e85db15195aa6baa8cb52c5747ac65b481f800e32e440f8cb7070a5d1a40fc81f0996330240fc12919564efc6588cbf097a022c8a980670dfa1ec440f8541198a53a62678cc0903f12f4018801b094e10cc2188cbd197611642438cc6800f4efc6588067025232ac045915303d2001c9ec94e9097a136c26e84d70dfa32f46628cbf0f62150440f54e9800e04b409594e92acf17846635529a1ae0ac2a74c649000d525eb998cbca7b3008c014807501da03ac161c4d11981001e011802900ea332400380ed01d6330426793d8800f3324161800727b31acc66253ad997a331c9d68cc0800f3f6c01891bb197a32dc9df8cb10bb6019c0948cab0116454c0f490d50dc643440b6974d000e303a7edc4c709865e4a161ccc9277e32c403381290062008c014807527b2198416184bd0992131c6628cc1197a164c7ed91ac8587332465581e907b6022c8a980310036008c01780cd215a1ccc3598cc5292e1354b5e86230d5e18ccac782c2a92f07a40898023005201d407585950b2614e42cb822d031632b41ef8214a7b304b409585c30cd94efebb093bea2a74f6466491532f22454c181802f0525503e90886332d620fac16153d9a2a60c0c0178291062e32e4bae9152a77f00bc14853b98b2a33128a9c0231962330418a8cc900ea13448a953ad891646b29d0c605198d4dde1af95292a7947d603280672eea32a2895c4c70986330465e8cbf012e2012001c1e10226000c95097872255447e0b58cac9f171b7c3ce86e108f247ac2458491197232f465d8313085e42e465982391f16044c88f831f1992131c2ed8462a23f42e465991eb19721b9439986df0e9201d48ef91f52002100c1628cad223e0aac0f183b119565e1c10850b9863242e2899c5d722653fd66588235197a4dcc3a1873d0f4e3fd49bb976f19893fd626383150bb6019cba18467197600340298ff5198a4dde84b8cc09feb5d8c65681e521aa03b40424fbf892e043c03a806b2f1a43bc6648085003e47fc65d90c5195e3efc65882351fea46b465e4ff5aec632b484b8cc503ca4ddcba28ca90a3a3fd29bbd62b19853efe08784971f7e53a41d38cb6a1df0c7c87752d185365d5c6575119885e131c23d85d708c61e9c374803f258632b488c8cb123825d5465a5119807e10bc263847b0bae118c3d386e9223232d407b8078a23311ec01f92c3223232b2961c0f500f1470631a8cb720024b0c18c96cca2ef32cc119913b86220ab2899c5db22534b9c65850979986331c08484cf212e32f4bb18cad00d601d48628caf225232d48ff978d197603ac8a691cb085e11ec18f8cb1197233240f188592e8a32a428a8ff4a2533fec8628109099e425c65e806b00ea32ec217847b226632fc04b80eb196e50ecbb18cad01f20cb4657816d1952078428a913b098e33241948325196232cc17b829b225144ee9c48460a267425c65e8cbb08f650ecbb18cad01f2023c25f8cb702da32a40f085152e6144a61638a20a12f46cc00f8cc720223302412d09126a901d603a8cc0800f01e400384628f0f175cbb9446f8e2a1e1c297407580ea331a16dd745181d01d603a8c0f092e4c7a125c4c5212e32f203ac0751962019c0ee8cc7049632e40fb820103fa08146568ca919564a8466280f501160b6c4128cbd212e32dc8f5846f196a32ec183829f007e42c284bc4c90982332489d8cbe904b092c65c81fd1956022c0fb8cad01ea0814662820119524a8403a8cb103ba0394262851d27c24efc969902d196a0c343728cb3226642e465742db88f212442458cbb197a00fc84b93e08497331c03a8cb103ba039418982db195207ec10181f519563314656808b01ea092c65a912922ee1cb4412517780ea32c403381dd25a21eac65f84c9098a332465e848b227710fc9b751298806477a125c2db195207d465680f50406331403a8cb103ba0a7c202824b104b08542ce8cc284970b6c65481f5195a03d40fd8cab0116080c662807519620c4c03381dd0e5a1ccc3d5873f098a) (ReplayFast.packedGroup 6 0xc8c65a8cb32eaa3b1c66087430f4e4b54ba18cbf0b1e32ea0abc0e90dee0b3c658800d198a1bcc65e80071952044c05c821b198232d438f831f0632055c6648cb30e26176c41247198dee0b3c65880071952454c089832b064a32e465981ed06ee45822f6c6f7059e32c40068cc5025a32ac0038ca922a6044c2a88cbf011e17b438c8cc9065632e40f691448e3304b4655800d198a154465f85390dee0b3c65886f3197a176c8a845ed81d21bdc0068cc5000e32a408980b90436330465a871f02ae1c343d685ec8def1bcc65e80071fb632a237ad21b19810b3e0068cc5059e0c84659808d22a60c6c65a821b000e32a40328327197207b437e87b10bda03a403a85948bdb04b465586f3197a14e42a89453197d178e26a90188b57135420dc551095d0b3e0068cc5025e1bcc65e80071952008c01480751982486c2678cad01d607840848c0f1fb60034662812d19561bcc65e80071952454c08987a10dee023c23e8cbf197615442c7412f804600a403a80ed29d203aa006c02f0b5632c416783272f5616ac65882cf064e001c65481ef0de632f428e812d195604c40979153022600bc1d487150f4e106c873808d011e00346598cbf08ce175c14c8619072a19b220dc02f08350b3e2d58cb1005e32e42f182cf043632d418d841b8836175c14942cf99721bcc65e8113000e32a42f181ef0a3a454c87382c3059d178e2d58cb10bc632d410d8373000e32a40f7802f2f460a422d5c007195216ac1bb8719197116ae2d58cb50de632f437a8cc90bb617b40038ca903de14748a981130836468c87347198b5632d43798cbd0dea33242ed85ed00ea0dcc4158cb68bdb1bcc65e80071952044c18c831d196632e41bb85ed07511bd62d58cb5000e32a40f786f3197a14748a98113063e4f6437a45ab800e32a40f786f3197a14748a98113043616ac66486f585861e822d5c21b000e32a40f786f3197a14748a985db2eaa062a161c08d011e0e44659418b8f4a376c233412d8de632f40038ca922a6022c8628cb5043604b46628133898a4b4a096c823197200a48628cb5025a008c03a82c301d616ac66481331962001c0c186f3197a32a4018801b031612fcba88cbf2556303c65687ff06e6426a0c5c823197200a48628cb5025a008c03a821b058603ac0038ca903ce022c032915302261bd438c8ff506e610041d88c5f03153fd604580071952079c8628cb504363fd2411d0c5196a04cc658800719520ddc41150c58b563324011802900ea0c7c161979501d50b0e2d582c31991426e30b84012b125012411c12d043604cc65888232135317e29c916e9047001c6548023005201d425e80eb198204249558c0f277632b2096c21b0b5633240998cb1000e32a40f386f3197a454c089807501d20cac1928cb919660ddc1da812d2136062c2628539277116ae0998cb1000e32a40f3808b0de632f48a985db098e317c88f8cb50436208c8628c0f06ee16ac65c511f98be1bcc65e81331962176c0038ca9063232cc9ae8fdb8a2a330a62fc6f3197a04cc65885db000e32a40898023005201d47ed911f01da086c20d80eb198232d41bb84cf099632e465b8cc5197e10448aa8c5ea23f1bcc65e84c7026632c40038ca903ce022c03291530df6424488f8cb52eaa208c9b98c0f000a42c288fc007195204cc65890c5196e0ddc65c8fdb00ea20aa7edc6f3197a131c0998cb10bb6001c65481e70116454c08983730da2106e3798cbd000e32a40898023005201d407680eb1982133c2658cc5243232fa099c02f083604cc10d93fb196904ce0c1841b026600bc16d909a82671bcc65e8007004600a40178075097a131c2628cc9198a0ca414c80eb06c204cc280916e883700bc20d83272eba0a4220dc00703065a540178cc71fb6086c6608cb5220a0c6c7df91df06c20e7c607841b01ea32b27edccb9198e17ac66485e51fb643163798cbd098e426e0038ca90116079c7fac11322a61b427edc6f3197a332426380071952079c045806522a6044c018802f06e6178c65a821b05223f0437a80e919661c641da818b1c8b14e4957482b88220ffa2d5c31d064632d4659821b053e16aa38fc0071952008c01480752396043c65c914d06ee32c2379c6f3099a330238dd78119811bce0188cc12f0240c22f6d09b26a9178e18d802f2f550b6e1b98294825b1c7c21487510e361cf411c837705560a041999190800f00c42f18cc9025a525c00385e319920c7c65a832919620b6c0948cab065632e41928cb3076a08e410d9153196e05b4607974d00fe1b7c3a482b085b70a7c16d412d8bc63324096812b2acd178e2f68007025232ac045812d0256454c3798cb5063620ac7229745181e331c7ed85e319793f6e6588067098e1bd407a91c11959391641580070de632d418d8cb100ce04a465585ed0116454c7ed86f52e8a32dc60780f5223d20ae0948cab000e1bcc65a831d19720c6465983b5063632c411c91532a511bce3798cb1005e04ac0968cc7196e0e2414a85ef27ed1bcebaa86f29047086c2ed93cb195e5d5c66046f380621bcc26393ac8de709ec10d800701d204b409580310de6303c6638cc1218a125c65788231fe91bce2f68067025232ac045915321aa001c07480310de632f4ba797528de711dc81885d708f21bca2f6c00701d203540948cab025a)) (q (ReplayFast.packedGroup 6 0x7b4817438b898e402c42c8239195e42e465942c384965d2a0aed10d196104b60ae873d26a900de7e0908905fd000e0748037068e12f4074824b181e018c0038075058a0b0c357834905c20bb46598caf011a08dc14e8cb1196e40042088cad03b632e407a81e300060c3c37d91050ea25db4155812c858703a41614037997a00dc66042c38692105c65b4037872212f407480e301ba331c03a80c922ce132c6648347198a32fc16291df006e32c41cc8caf21721fcc659403788660e2c233879f0f46435c81683b506e600dc161815519510ed68828fc122ed0e2e003807507150e6621982c526ea08d442c873b08f2435c305913b29520b846594391872232c4663839922ca33242ed8cbd28aa33021ccc3911962175c663839923ae33242ed8cbd0e36181a158d2c305610e661c88cb1067e33042eb8cc700ea032466485db197a1334402848b005a11c21c8c5d7063650ac66091df20d64e821c5ccb70a3a5ddcbb54285850a00f484a437fa0fa0a4a125c24b198d0b6e18590d48497092c66042cf891e17c494884748497092c7df8cb48497092c24b81092c6d092ea1d821b0192332424b974519525d8c6569097198a13240f08cbd2022147400e8053271232ecba1842f1962119c2eb82db2f5d04b60ce8caa806f07bc0f89796800732dc0018cb506360c3c046979901ea0dcc0378075071232a46608037217e5c4c950809322ea2014a754037821e0c6c03a84bd225645340968cc880070c3c154808d2f3203d41b9806f00c6001c03a832d00060a8465b8cc7195e5e6c12084bd059e00dc03c824b1976017c1bf4037897a01bc0038037007e32ec1bfce61108a32fc25f8cbc859f101436f82cf0f020ec4909424b88f211f41258cbd198a17c48dc42cf800e01d436f86e50f021ccc8c8973b2f0e32aa001d79906e632d410d800700ea5d7465c840507220b3c65b838907160dfc654977b00064b921c8ccb91966024c65594ff076a220a167d79906e6086c00383b106ba484c3c184290dc6431cbbd83991951055e2638cc30616086c23f8157196602341678cb12eaa5122167ccc308fe42bca138cb9071232a428a81ed2e61055e185821b02ae4b9cbaa8cb0850f00f4185821b289201ec65886df00de1d2414342cb9966078c0ae428780ea0c2c949944919661c24658415788fe512489440c98836330c66385e9197a175c1658109181e0b3c65a84d1196e0e442098cb1053e0c1c656821b0c6a179403f873f116a1b7c37387330192055c853875f0de633141438403080a0dcca268cb888370b2c2689180882703542f586488597134466380750836330c6638cb7059e32d420985ed181e0c1c0338391195a086c268863500ea179403f86e50dce1ccc3af85ef092232ec01f82cb0dea32e49e780eb0dee024c0ef8caa8def134403a80eb2eb204b485846f38de60cf237ac1e323061014379c62b0de50b2e10d863506560c9465c8cb303c6460c20282cb0de708542cf92ee8bdf086c268807509da2234b26859701d60cac65c81e32f4117b680884972006007c661816d19764dbc6548cbd08f61454534441389a201d42098cb1053e4b44607439189a201d4bb1810d181e0e4414f841b9962104e19485eb26910e46661810d043613441c885ed19661b7c3a4841319620ca420d45edaec6303c268807f0bcb120423f8cbb197a17a48ee441380ea429c847816b19520ddc65c832b082645a21c8d763181e04342688075012a0c94b59917100e208f46548cbd1986145403f915f0e0a0e4220dc07500de17ac38492df19664a4c65743bf886e5d02167ccc709a2043c16784e90bd632c47df8c0f0bae11e42488cbb007e32dca2891eb195a32e407a92c306261b7c7c590a7218232ba167c4d11ffd0b0e1c986b319710ac6bb28cac84931d2403a8327049232cc1588cbd0be24dac6579293196a0a4c01588051981092619384c30c6a128c12482c3196a3f04a0792e68587092404a8327011e001c196821b05864b7c7e1839323ea32a43d581e719564b2493083bf0c660c02161c32700de1e7404780750bae17c42f285ef197a01a43d59655195220640f085ed19890ac619383db086601a43ca879d0e92130c0479453094a1584158821b25261eac65792df2116175c1c984671952079caf342b189861e5421984a528a614e41ed879d196a0ac42eb84670af219ec3148653207e1ae2158c327216a1d24003807528560a4c11982b1076241fc8548caa831710cc261879d08c6176c65885d700d21e543a4808f000e01d40c58cb328a614e41618cb506360a4c11982b107620ed483f8caa85871d2403a821b25261eacbc28caf03da07c40f48cad25be32a46628cab01d243a4a45418b8866130c3ce913308c5055e2628cbd0916092a097c10f21dd04b6003802b003200b404b8cbf198e12fc65e85e909164dc2006c14b02f1001e01886f3197a04b46558007097a131425f8cc5083632fa003c12d1956001c65491530226008c0148075001a331437b8157025e332416184dd01d633049559175195a4fac65a412f801a33140ab812d1956008c0978cb522ea3302097c6f3197a0b3c65885db001a33140ab812f0dee001c6549153004600a4baa818b03c217b637a8cac82af1bdc1678cb10de632f40038ca922a617b40ab87191992176cbcf8cb9063a) (q (ReplayFast.packedGroup 6 0x16ec654cffb02f1260e9a3844b29b6202c47b8808889b13442764043853608d4033804301121cec22686ed0d9245fc9c283550ad218a409b90548bcb0cd42f245dd8b7e4e444c185dc98bf188430d8325864a19224c3d3170c990ac631b82b08e9702343a5488d84ca265a411ca21130e1d8c3c5888d1542208c55b8bed867257ea411c823159a09941d68e809047261c3b387e90c0e208c9a282650baa2fb43ff4c0f8582094a5f6c44b158a15849448ac8932f0ce4a7e4987911a547c550488d911a41ac55b48b5a9c225d2446cfd1159605144d9856714420ce499792769107159c4d943a1873e0e84193837e90b30ce48ad484d84723642422c56b248520ae19c8f06904b41841bc48238c062b3240fc5652c29206613287ff8dfe1aa43f4876b0b9d1fde317826b0fca1d8c2e7d6e70b9d1eb62de86551aae18723d2c26514491e1eb5f8a468f07149c2d346bb8406164a2f0c3df21f110ae0ed81d307a65a22200c32b040a1e1c26e87ff08021e0c19582050f0e1e941eb83db09ba18d42b583eb26ca062c36091bd0d621a2431292010cda0df4215832d0c9e1fdc7e986ba8803081426e8593237a1e94360832b040a1e1c1eb80d1130e18cc98c832b040a1e1c3d684dd0b2a0814195854f032a17841be84008fff16540ca84008f5b46f4038806f040a0cac26e8595032a100434491b68f4b0cac102878709ba0ff40ca85948f2b0784109478783ae51ec9db4783840a0cac26e91c92546024ca3d91d08f030d44b0447438bd6360a0d0c19d034207fc2aa4443888640c2059c0ff01651d0636092328e7f13142ce851108c25b94297473d8f3e1b8423080bd00f11c9626584ae8b0b13042ce858489df045c277471f81ce4b6238ec1d700aa075238dc08f21451c6603193f48e1f08e438782aa8e13033c06c82308def18cca5446f580aa530a379c12303e6067a366c0ff0d8f015405745ef95de2bf22f6c56f132d1626b138620831f16240c7441b84ca106c1b845e58c5618dca09942c8bc718cc15d83d105fd16c63f287632682173a238c6870d45119e3c596cd0eee0aa41db44498ad21aa2214c3d903a9106e98685d0882f016c028817c882715a493243b58c4e5afa1ccd5c90c9d0e46add864e871b1aac3578422871718a43138bda87030f3c212432183fe41fa16fc35d2d090b6e331866b073d0b2eb25861c85871b041eb92528563189c2df864d26461732146d0212abd0a1e19d937a83d30f4c0f4424b86f6144c8324189a76a43cc156871d0311092631996cd05f218d4993421b88d611220f4d24d2c0e3464ac8418b840a164a0aec63305761882096c6690cc20e72065c0f905b503261eb842680eb192426b8620800f040416f92be8007000c955824b000e00346544007800e01d40b0977d02ba32f406580c91981032e0968cb5060e092c607829f02ba32f4003807502c2032c00180ed2e9e1b1a096c00700ea05840968bed197104b6001815d197a001c03a816101960dcc06b80d5031632c409685db0f0d04b600180ed0496303c1898741195e042c65681e300c6482c65d940d025a32ca0c5c00700ea5d840b0415d800e01d40b080cb06e6000c07680d70496303c66092ab021e32b40c08cb507120e141c68381196232e4adf829f060e078c2eb93f2800733040018cbd099a13a400197811979055e26583b48193176c06440039982000c064c0c91991000e1258c0f0006055c6588307053e086c40f4157998205741908cb306523324001821b0496303c1248479050e32bc0c58cc7196e122c2488cbd198632ec88c8156831711e41908cb3011a0c9c65c832919920c0c10d824b181e331c2458491197a32ec263803f00f6213436f81f103d2078c0c58cc5195632b465f85ad0bc50a1e01e82a100f61b7c3a492928493331c1249157197909260ae83291992092407480030496303c158828d195e0b0c14342b18496303c1508caf051b090494d42498496303c65d847d049205741908cb300060cb414694272f3a32ba146c24b181e32ec23e803f049205741948cc9098e0c84659808d064e32e41818003051a0a846578157196d0a3610d824b181e5de4426424982ba0ca466484c701d2000c10d824b181e175c14683b5197600fc217847d243a092c60782a1195e32dc94d8cbb2232330a0aec06f0006086c1258c0f00c601d466090c3197e023c1248cbd02ba12fc21982a1019232bc65b8cc925be42bca1f83890616175c65c8ca903da4354868974908c50926660806f00ea1334075802d198e17c424591e682bb330403780030496303c03a815d198a133c07580c91992092423c8287195e4db496f42498496303cba4888c82bb092c6079749097e023c66080030436092c6078cc701923324185815d0d9a21342eb803d25be32ba0aec24b181e07c465c82490e49000e6608cb5198e51541c88cc7197a000c66080c9199205742748491197610bc1258c0f092232ec01f8479098e118c3d386e9056105760ae8cc71982000c65e824b181e0ed465d847d197a331c0018cc1076a32ec21780c91992131c1c8824b181e018c231838b21a258ac1cc8349197232b418c80f505950ed624884e8873332f466080c91992131c66380030722092c607829d2c560d146578cb719720bb417485b109da12440b58cc3197632a428a842f06ee) (ReplayFast.packedGroup 6 0x214603688851b6e145479c483180de01b44188f9d1232540cb0f45cd8b9a39e2418c91f10a2055c11e89390c4e248ca4a88310db2586c327492380e201bc31a86372e4a24fa442c07100de01b4442491f90a25332481c6850d412146428860301c2038c32480d10692240c470887b0c6e4e9c784490382ae214430180e101be0ffc071864901a20d2423c83e31205242e6da8f210a2a3cc2481c07100de01ac77c8f3d1e6631cc758833906620ceca244885a0f23702428d037004d055e07080d1002e0094442834904ee055c037806b188917362ed8e8282af009c48581570b9a249c07180e100e201b442889030bae18dc3248fa70a3a377a481c6711246247c31a8902923f1a3440886d9123e244e313864c920f0a8462d490380de01ac442891f0c4e240cab78ca5053e3b72481c56b01c2037c038806f00da1acc2e186010d120ffc44cd3711b8521460ab85cd124e19c434688091fa621422e6c90301c60384038806d20f6248c32486790c6e242c7d38ddf0a3a4f620abc90301c60384038806d1216055c493907b27ca248c32485110a2622620abc90b0b9a19ec068807100da1a3c4048fd310a215e42888513122637448369247251205c40ab85b490a31a2c038806f277a4e4431a89230b864f3430045cda79e214407180df0ad616549f2892709f2241c48f85690b994f96485890320f6248c33d93d9923e1f9c44253cf80da01ac11196ae844b0894b0e53bf8cd614049ddc2c107954ee602e95a2a76f0aec92e83c90cd20d7410290b31e154eb627c8fcca74319a4332866b0bfa56f4b87538b80d64f927e7c6871f9d4d26082971b0a190496092850320d13e2602780849c7714549a481549a6b34d47cd84b11f1107b60f081ed1c75338e044808f19c5432604590c88a9b153426a9668a7135dfc0a8537b8f4e1d3a4c3c627130d11962638464a6eb0f441e25373885e434a78ec5150a263c72099c08b02654dc69b8851d0a263dd29b8cf770a2a3e02869c069098e434a9b7c04908a54db6024842f08a54d7e2888db88a0314049af536b844610a29afc4ff00694d760f0814ea6ab07dc11853538a2a3d22532ca2f066e29929a8c0512f494d26263977ea6830044229533f8b7607e42d9532f82ba135c785532780ae09da98cc32d2e4d26ae2b289aaa62f08e418682aca6270c3c156530d8b525a449574ddb81ae376a972c6330b960ae430e52d987a20aec86752d5812a511a969c51321454b4607794488ba316fc13285d0a57f17242e5915e9c974afc72552c580d6013cb6252bf8b3a3eca8e4cbb30ad227d2463cf69118e3afa2acc0dd095615642ad91c90cce188a95ac5150e094abe01d80f500ed4aae35595fea54302340448d0ca53b516c2b39250887b10f4963529ba6ca502c28352938a22144c6e052918cca19a42fc5285a50a2f9c3188ae6a50b18bc3168ad4a3eb0f6450083d113c20f544f791f50c52194c4008793222d4a061328780a4cb18a440d52538b7e4cfa925c4430c0148ce15c85cb04a548c62df9424a45719e42b786b8904b20942045051a0a2151a82bd30720ae46da3bac3dd0eea46da90ec33929f1173631385cca43310dc282401980325532909c3df23d5480673e8f0305363aea899c099226515c62b8944ea3eb0ce44d851eba7d210228eec6270c522d5a8ebc627103127168eb8730938727144e151d7a17a428a4e2c3df07ca27128d7c0ef235d01ee23c807aa3a34d1c5b551cb87be206c86e90e30cb259d28e0cb550ace27628dccb6f0ace27828dbc3dd2565466e31b8cc6a3230834b3043a18cd20e828c1c62714f1460610695f8a2ef0c4c1878e9e86fb0df41fc5171834e59828b4c12b2f4d147e27985790a3d459e1f290f8a2cb0f9483247738abe1dca8b0ca890ae629fa8afc13f028e00d20adc15b2a1d42a60ef90a8a2b70c1c94e515783c205528aac67b29cd454e1eb9578a29f189cb5a5145845e4c4a89dc3d728e144ce2b3922aa257043c22651298d825362658c6bf1961447e36096dc88e30eac23851198122453a717c0f71c5d44360779350a20b132c942474f8a221d3a2d4c1a70b510fc61d383f0804300b401046cd839a1b32379c1c10de543be0449230834707ec0d150e9820648822c8c4d50b21439e1e996808ffb18ac3fe50d78d0a51b286ac62f28814346317947e8043006401050c78aca492a862c35f2a792f0e5dc85731785430630d862109b6511285fc0ff244142e6242919ca15f03fc9f8506980b641a2854c0f12e09428e0f394c6a1370b24a6946fb80ca07b437d509780b210e422c5095899613a2845c1fd25453e76331941c9aa33e746a8847f08f632327cecf9d1f121204648503f8d7a16ca32ac327052d173637f87010fd2202c34786550cb2173482a844b288540be3a583bca03315ccb52500ba85e2492800c5731aad3fd622593f89fb74acc7dfc18324853e2e31b92ee9d8f15ccb834e818c6e261a6edc0d30b2536461d58cac9aaf08349964cc9828e115c2844cc78c521932662c22320251f9e31b87e72721330e33d83df222e4e2c35c4cc19fa2058265fcfd1130b4d4c8df850685871b041eb8985058532f622a85049977158c0c295ae99734ad43474cb7826a578265ac63707f532ce325840699631a149404caf8c561b52656c603202d0b4e31582d29957)))) (q (q (ReplayFast.packedGroup 6 0xb0c88f435386a64f4a8afd4b11789453658991eb15f1439e322864701d5430eb278af92c9e0f9459b489d913a4842860c2fd203e4c9a4c1c5bf0ce6260a85dc6272651422e8368bc4a0f323342834bb193c6159c5be4b4b938e158c58549d793ae158c5a549f393e615a42b38bb093e727cc2b289f0a0d303548fb500997a243845874fd981aa40227e5c6290c4e2eca7e4c18d12a93ef6836850709fa58fa76ecd231ea612c47a0406da0da141c28684fd09f6116476e805900d93ea6a9191ee9f4f15b482e4d279a4e00e407786ee9e6309ac5104edda772116276dcc3d15952b26565855f15913a0e15c8620911f2d3c5e88b7f111e2c3a73cd17b05f13986b7e84429cb7199c335924a9bbf10a4b294dc5acfe24940a282230a1a16ec2db805926ca008a6e1c87b080d005e00b93be824b005c0924db9802e4b526d7c017257d366e00b9068994b005c8af4559802e15620adc01702b5316e00b90c09823005c84542c3802e0b0a4cac017280d263e00b90c2931b005c94c48ef802e23ba097c017025d262e00b96f892f3005cb2c496b802e30424b1c0172b29255600b96a292a3005cb4f4891802e22424a6c01721cd251600b94929283005c730493f802e473249cc0172c8124be00b96509257005c9a64927802e5622491c0172b1d247e00b91729217005ca0448ff802e4cf247cc017217523a600b92a291c7005c4c648e1802e488a10cc0170431237600b921a91a3005c8ba40eb802e03aa01ac0170069233600b8fc89197005c7e548af83064a72452c20d2751228e42a8f0a913b4074300488f87ba19dc1a893c9104e1b5cb68813503060cdc10384291599222613285bf069e538ca3e43f181ca034c1a383f090ff0f74a64487b867229ba43bc627246921ce1e893b690db0aeca93815c8b5f13e41e9819523de16bc30883c88b5f005c1e981952c0e4d8425685af0e3a563a280c0170a0225e401a485d8cda215600b918690830cdc510439986720e62085c633247501b6b4381da80d7042ca2e4027821e453200bc06d002e0eb403580268c130c54968406d80da182241ec6c1045e1092304c8a5002e009c035934b074e04d448c887a8ba315aca3c441b9e963aec2ed8f62875318b4b5043538ad6447a11ece9919420a7476d406d80da009a0dcc27d27f90386319861c80db01b407088e3119a18a4b5f88dc81c3038403541579ac6308414e8d5e81c30e9c00b406d802e4d2c09a814512322554439834f0c52106a035c01700da01ac117817e81a357a47de4071853a3672037d3c1208501861e993c6804b14e4257402383aa4b740e94017837201c40358023075601840ab8017114a227445186270c0a57cc9a34017804a005c0dc802304ee055c1d580e101a201bc03583490c0a31720abc1b9004608f41d5815706a6263c44e83390dae19d44b1435382ae0d4c19c8353047a055c13284070f160e963f287632dce4ffa1a9c1b900460eac452823d0d1201c403785c31fb108f6011815700de01b41ed83a506ba08f41ef887e847b055c19c806f004601c403683db074a009400b81b904ee0384068834906ba0d341d58157047a09941b58e691b2a39bc3b58515102a43fc4b5423d87be23e2030c23d111221740dc80230756250411e83730c12210449f94db10161f943b1836b06a60d5411e8889107a01c4037806d00d6018400b8025127209dc2e88e8d18a2396c6cd803f085e2154364870d07512106038806f0b865a2a304c1570372008c1d58941047a222430483390d1221041b5876b102a582c347484180de01b41a686591f51008e011823d1196005c0128277047a22240ab80e101a20d2419c884110bb099449c484180de01b46ca91ab06ee3942071d3711b89008e457802300d601b40bc813501c6055c468885d0672210444788698ad2567242ec65326121fe220dc56920a9037e2df841a804706e442e88af004621b44a8898b114615a48eb4023915e06e40b880df0a0e19ac071820720da14342258023033e21dc3c587e511a24f0c43496fb129923463138629129921de0ab93df081a102419c83db07ba21dc9bc887e915f01b4035814502f2088c01348858856249242ec3af0c064e4a428c51d1b5d210619c8840837f02e403c40e381c60ebc0dc40e3804e41ec470887b11a203840688349274e038c070807100da18dc324890a837306e406f80d100da01ac9c5817f028a08c20dcc15700de01b4035817f040e088c0dc81bf07360f6c42e8409128a1e4c4b18569106318b435441bf837201ac036817f2716081c09a8157298a23420dcc1bf0cea01ac03681b902fe088c103938b026a01c403788310736221445788512d3122be038806d1b7236f42888dbe910b19d4038806b23aa126c22593c90d1e196c1a7880b119a23743f293f890a301c428a85131e9a47547a4483182ae0f6c92041bf906201b4035938b02fe04d4103896b1062055c0df95c511c6214447f48558bb64ef2428c06f00da0e6ca6f83db087a26520dfc15701c2037c1b983e307fe21420dcc885123e01b4037839b07b64e2c103823d02ae04d40a28855125610242b4878b0e461d8c0df81b921f60db404e818311d20d3492e88ae923f01b4035817e923319dc86f4885847a232c0ab806d00d622141ed817d02fe04d41039486910b08f4497815707c6) (ReplayFast.packedGroup 6 0x65a112c3d50449147e33d851e8fcf19e43f3509b81de426a8b4c0c32345111626a8444a09b1b048264edba5ea3b6a436c3d110d9338e0458ce2871f0e3c8b4424b8cf6092a2c4c5890c3942c603190b08817159c205471b80d21c6a38cc0f70e3117b62af85ec931702444c547d583d61f527f3c6271fcd16160f28584a34703048d153f181f25e12222c4452f510a1614e8284a7df5a24a3753e58c665bc29ecc31528911b3e04786ce92c756344b14e5b8cc6396a9e7d54b2a594f3610c81d4a78f140c33653c38abe159c50653b7a76e553a214c14508514efe35586ad05f14ede0a286c1209a3fec8a253b5832a4a2a1a5c2eb069532ee279857919754eae0bf93712f4d4b7696e92d58ad24b52885c6c122154e9e2af89faa73f26b42b48a78a7272c642b489d0a71719d433b8b20a6e30604090817ea6c307f485952918cd619949b19290a46b233465ec507197a329258bd4ab2469248e87b94d515e5065e1e880310036258c49182b3032e03aa4e7c9cf0ace15a458b49ab935629dc2b389a4a69b016c01a48cbab4e232a42bc3cf10ad273e4e48565139d4d2e5c5856913d926be4d7856914f54a6694c82f8a67b03fc17e40178d16005a994d07d2ad54c2609a8506a607206c7e9944f07c6167486552f9a1d2141258ac5690ac62c5296eca0d0ac227f296ac56317b54b465b5856516ad4afe33886b6a5571abc11192ab2ca6076a2ccc5990b3e4cb2951c05700b6076a840c5652102455294ec8cd22e547a60748476882b03548f4440f881e105270dc4dd0b65351e6a38e1b0352393a165d2e7059543c60fe90f0a0e356e48385299a9960bf2925c0d701ce08c2924c3df295d3b6e8368edb2511491e21c8ca4a47b115449c43438c5a0d0a91bc3d729e90b6e16d837ea46b53c45fe5223809e528290dc1ad1c3548663338554a3ef15cc54151ef80b2076a8e6c4f90cd946ae0bc83850301461e22b84a1009e14328bdc3f307ea03aa48fd11f123d17162e385c4a2eb164c0ff855a8b8b199c2e29173994a141a8afc4fb2431453617c932705f9447eaf78506a177133422150098af241da7edc35d07d65234a684fbf88ae4922442c14511090e061f583809db711546524bc386c25a5a5ddd0f7247a445a5a5c20703012c2e31496a0958b10cc869493b851e5a2a38ec4f90a16115c22a857f8b8625e21a9c527150503261e89236802f15fc9a2871d002e032492b8c3d06a5032692b8c3d01923b6c2b28ac491d706d416c4353936615a456240c98ce20d4c1ed80c9065a24da2bfc57f21fe202c38e80170c4e1c04319903313e515fe0c480170afe18cc3a0457f879e08840a29717270e07540ed8357032202ac2bf93bc90af24fc4b1471d961e062400b90ff10161d8c38e95c315991c7687f880b0ec62c3c1a7836b04aa19c49e481350e3a27d458785e3269e45145e485671f964c5238ecfcb127a18cc15d960d0e3a2f3c0bb86450c8e24fc075818d22b11c7640886d92ad915fe31a88a2802f062447580170afe43fc40587630c4e1c744f19307262a04d42b1906d16f51c7687f88150f2620243b68fd310161d8c1f19495289e325498a91eb080e13240f290e1260e56640d988572a2d15fe5bf83e321fe0fec40a86350c6e1e4c5e795fb050f05dc19b8acc802f15fc0d288eb031243fc00b880b0f920a1c5bd8c3d156e1c741ed83d3057621b41e484a30306152c5bc4287a1fe20247e9944f292a13241f1876d0cee189c64a90e11276498c36b95992d7e097449a81ef050d005e0ca83d321fe005c61e8ab70e3a0f6c15d83c88e3b43fc4048fd307f64b1c31a81771701005e4048fd3032a00841e9944f0ad6493433595ed251607dc38e80169277189c87f88091fa60f8cb4d876d10161d8c33b95510dae4c1c93191eb04da0cec866457f8afe4a345e2457f91d62dfc1f1893b0cee402487f83fb27a61b5c8f588090c7a18dc2bf95170eda5662475cb0f0c4e23ac4e392570ad22c1a475cb0f03122c2c922856b277a30f44758aa09617189c58592570ac22c1a475c6350c6e05dc58843b7895a186a1abcbc30ade15e45dd418983122f445898b510c4e23ac4fb911f178e2d1c40d8567179a0edc5898b83168e1d841ab877503660db25a3c3e51fa6438c832856b1fb523ae0c488eb251a2f1a4ebc565176d23ae0c48b5117a2189c58983e5178258845db48278ade4eaa3bad32d0eea15ac7df47878ade4cb21dbc4f922524a6c9cf4189876e1e1c41388eb07ca43fc405877725661d8c1ab86270312495c0d7836c91d71e1c41390bb20ea54545a54827961e0f9441393d3030621148af4787969e2bac33b834f21764f24a8a89d6876f06941db878711d645cc0c4c3e506ae19dc87f930327a6202c404863f0eee1db49da90f306f60de40f5818891d70f5c58783e5104e41d40c18135044207523c3cb4f0c4e1e1a447cb4d0aca2d1a1dbc1a52186223c87f880b10121ddc3b688eb229a19dc1ab92b3076e0dec1bc830d03ce062608d823927a64acc31392570a7a30f40c4514da1fe202c3bb914d187a41d4a418207154204d40c1842891d743fc404876d1fa6430c4758aeb166e189c1fd86772aa256649e992c72da21b5c31e95a4a23f06142b1911e81931b0411480c88f5b0aa43d65173ad9228d288fc81b21c643ca161c22925f2)) (q (ReplayFast.packedGroup 6 0x494e3139252a4db057499784aea4a7495cb5f89aa8ba319c4a889103298e538c02a926b29564f4c2e893bc87030e9c1c051519a32164a7e4c2bb10da456406484d71f9144e6b0784b48ba30f6c31a80c8896b174425a94f922a244e4a965151858630f44cd8a2322735154b5f499b987a18b455188f313352a8e31696be94530cd449b44838c5a494c24145d1896a19c487f880b0eaa1d8c2e88aa322725154514513995461a2487f880b0ec619c4a2a9103273e4b74ab9834d15c3170c8e64aa39546515456982c329d22b82551cad328aa558a2e8c4b50ba22a8ca2a90ff10161d8c3aa867114530b0ca94825f2cae440c51492d0954712d42e890ff10161d8c3aa867128aa440c9cf825f2cae4d0c514d23905520b4a2e8d0ff10221b64572919b15a512d62e88aa3096a287461e8a2914464c5450d44b58ba22a8c87f880b0ec644e2241c5650a56560c227856f0ae612d48a88482954754a487f880b0ec62a8ca938ad2954743fc40587630ce22a8c31894052a3653545964aa395c21594a9e4857866a194a2e8caa30586442c50e867121fe174442b880b1012112c7fd87e529a64514a6c813524d9537e32d93c895470b0cab390ff10161d8c3f294df15464c7422588578ce24a24286813510ad537e2e894deaacf43fc40587632ace44e655196be8ba344a42e89138aacf2b4ca2a82c32ac723cc4de554d866a0b62a9ed45524ad54b64d594d2aa532a4453c856529a5549eaaf8b18aa3f3feca87c1730a1944e616191292216133c11786c1079e5c042139381021e44e447c9159078a4eb41b18cbc85870514161950f2289545e1ed88bc95474fd4551550fad2605ccb474979a5ea13e44bc516f844645bc0ed449d867212728f7c14323dd5126a2485ba84ff331c13f84b4a9ff164c0c59634a07b03a481e54fb9caa315c62443a18cce0e82a78d23929a24b9ca7854f9874e051411092372d260602a7ac01b029258faa78d48b07350a2e14593a4a9d7159493b54e98aca495a73ec6290ca531e673e8c7905423c0a42bc68f10161d8c42b9102a9cf15ac89445898576162222fc5ef2186117c54f54e3a7ca01642f154e1830205f40fa816093935c6c082817a90af4c1c4e443b7815202ac87383b6857b0af442b49a18ad22682551c62d0c5e2a8aa6fd0ff101219c4a6c94552205536696e9343168e4e4aa69c67121fe440c40594d329f618b451154d3945618c453c4e77ad0639da8e0d6f3238132ae10e9729040632aaa61c2b90b112996a618a64a99b033c06d970a84a7094c3365485812a024406780db2dfd094e12988cca1b310548ef508fa11e436498b54198ac65212059c0b3283216ea8cac1752329315e72a8c57053631a244ec5c31139530e19c94c2a1a73eec86954c9ae5a067a869d7330c3d10d621a90d28697015c1a554c78c522f8230ac6152bc5530e19a8ac2a78718a43138b8aa30718a48c14a7594ea28442b08a0094eb15a42b18bde943b18ac3138a2a8c2b157c2b28a74893b0cdc50e449989321274265861494274f0c50940b1ac7e02c482d54b181aa13b2953c62f254d52b650c856917d1275630e861f0b9212ba02ad3e500aa178a1dbce59012a21541db803492b7256c4ea8968a94319d43398bf6a90f4bd4a43549789ba317a058c05901612c06b918b00a92718bc413548dabca2e6aa43c855239951fe1e283ff078a07f41e5429981d20a62a3ec0ab2c7d51760fa89848c1b172c3064afba8fa2beca2e547d9ed6320423f8f6ea0535914a3a4afb890211ec6414aed95da0f941f18b3895db2bb41ef8afa8c1b215430680951cb102c6b1f80b101a641fa59dc19509fe12b42ad4aef81d252b230ac10909d5183642a86150c1a036c81445ef8bde0f945778b3aa8f710fc2348c5ea8f35bbc17c54718c52189c5f3546f8d7a1a82a36c56717b149d60189274a8bb321c23e8f74a8b70cac03a5275895a49d2740c6791d0140a62e48e5920521922a2ac62b0c52189c56954539b763cdc1bb8eb8a70316ec2db810f099e13a29b1c31b26c5328e04e9380991f323c6514c1fae7235ca60ecc1d0536307aa28cfb31f26120464e544d8ae629b29ecc29d27b15116a228f5692071afc48153ab860e04ca9d2c0750c3912a6254861a9d5739647ff80750b9240a272cc61d0c3e025c42a4907920e4e94626829f1cdd241e75589071cb14276078909c884b4eac2124ecf81ea0852647cecf191d512626785b69197199c33188caa3f3043c8fc544797f215e4602544598ee11fc7a454418cd61422a1dc10d09d545be97090ed22de16d2a16c5650ac215a4505541da83a15a42b089b8a83b26d42b18ad0a80f501c5c3856313c94d0e5ab856913bd446e0a2934291d71a9c88d833304be23aa4fdc5630ac227ea8b8d67d22e243eaa09c62d24ad503e9448135089649b693693c893932c544e48561139950362259332a8175604ab14d59812a02446ac51b7a36e06bc38053d1826a4f42a04c09501220bfaa03c5690ac227a2a02c5652205284e5fe856314250f8627994e286f71b0c7f7414d87c205341bd53fd87ba46dc0d396d0a14b15440ff90a4a7f71ab49fbc3d31b894d0e11183d903b602ac9a18924a25f016c89753f584ca53529f9c33515714e9e14f8ef8a62b159498a49f9a74e27e28d1c473032f110428240298052) (q (ReplayFast.packedGroup 6 0x4aa624d85b309b256fa888d2a9063a4442176c2ed068916e622190bb0b714fce9f98a25066e296a9f9c33927e545060749140a9a73f04a1582f6a9934d6c25754c38ace45baa55cc571cd1525e343946ea8fb018c0348c74a8f713242638f4ca8ef134432446f98a06126a26ec4dd0df151ce19c8337145516e626c85b8a8db15ac93a5425a84a51e2a16c2ff284b01ac180541da5ce59941e2533da67a4a6281dc5272075442680f9108a82715a45f34ee18c5628ba166c2cd1dc1254e2b985a112a64e4262dc4d318b5503e2b78bc49d5759cc75554078c0a39ca9f2c34527c940269fd928d20114ff61328a9aa7cb182c7395347857622e420583db106a43e27efcfdf2d114c2ea7886891fb532de7e786870d5a1aac94185070a1a465c27e866b119a263402c805306020bfc0358180943f32dc50f52478b8a13e4944906d124a4314a8192472d850b6e34382db073549d6b0186b890bb050442e526782924ee42855253981615945f4523d8c4e45ba90cc35d117145be33f863722dd436e86d9230a36f18dc840516f8ae65682884c25128f127e6a1689f8996f09ac88495eb196d44ce87385f893f327e44fd946ca21318bcaac51018572064a4e4c9c902f9437e3138652a0eb18ccaa7928d124a115c33394c3119941ce05594f492d748f44b55009aa9e051422b916e9db71d8c3bb89e49d93525c30d41938326140265bc6d52a8652da607c46b28f52f86466885c97a72ce46cd45438a86092259cc03328ed2b86b06893e93cb43ec65b9482929b27944a64ad38922141252cc22f225249d48854a499ef2176c76449fd857651fa4f2c2c112c526fe15483bc937b18d40bb49bb937a157c2b189ba937b2b6c2b389b891d70aec0bb864728fd16c615d840a8b0f067c2a1c2552dc1092e2518542833f092c12485870eda2e2c4fe819f17c20834a88867124ae484c884862516ae0d742d88ad3066629e2125c2490b0e1db45c589fd033e2f8458c94ed1aae04d42b7906d17b5067e125819f0b0e09243b68b8b13fa43fc4d29343102a1e4c4058755133e2b4c475939e8497161c0cf82490eda2e2c58c824b17a5067e12485870eda2e2c4fe89bd1632495c87f89a5033e2d5a4dec91907c604d45e9906d17b626d62bc95e7034e4cb23b6c9bf0b0e499c4da8569140a19d434788150f26204436c876d133e3f1c4de49d986c6303a4dac9b50b0e26fc4e88a0513b2092e2c392dd069e0f8c836813526164c1c125876093b3161c4e8834f140a18a488083e30496206a4dfc2490b0e27b44dac62911e5067e0cf94548edb20247e9880b0eee28144ef967d201241dc0c188451419092e7e9876d0495269640588150ec61ddc3c991709343115c286499f86ba266a2efc6390bbd260e27c90c51db516c610683d10ce243fc8f5910910160f6c196872326f20c040c191328b0f19c4313858700aa494a2c3c62724ae260c2c390ff102a1e4c40587770ec609242d896f722e229222d8d40715462ce22c3d0ff10123f4c40587e50ce209244f289b500aa18cc4ec8a590b6250920cfc35d0bc64f9492e88b927aa040400d81fd033e4cbc2c384ab2431266e45c907327a9260e4d289830c5a504c2b48561187a266c9a3835d00aa26e44df868915c1266e61e85610ad2112c02a92891371260e31689a12d7e266ca0985690ac2267c4c19075141e413c1ef82a907f618d4b6650758c5a5afc4cf8aa389f2141c09a907494b3413c1ef87ac933f15a44cf49a1954609244d09412934b0ed44d24a378a723ff24d2d40f146e19dc1248a59134a1a3c405877727fa30f486f8a2300aa46dc52453fda81e28dc33b824914b21a3c4058777134a287486f805527fa2922a07d4130ad215844ce89a90cee545486f50cd84da03e4866540586ba47329a4d26b16c926d661e89b484ff16f4319827ea63718d444e53158b7e5552929d0ff10161f94929940f20d949d69448ffb2051494e87f925710161fdca0e45af8b5e4912607c5cb181d48a627c927493f350b44fc49fb8abe27ea222c667088944e6314957e9d8f19ec7634c3b8c4e30ea036c3d900d91c7697a871c8a034c6c28050c983ce432280cc16f26912d663139280931719ec80c455981ae1562080c101131523de13290e08ba30d3c1a88a308b63112c47b4249a62a44e42e890ff10221b6440587b50ec619c425a83d52452189c929940504925b2487d9103026a41b430a42498c663fbcb8a87e514920994a7285d50b6209245ac54058c663fbcb8a86530aca331c196863506024b9404c80ab218e12ec46684a30896186c285814110a9494e98a92290c4e12d42e8913921fe204436c880b0ec620341ea9253280a5b2487d8b0b026a41b454454058c663fbcb8a87e5149e09942ea85b128e609262258135049249ac28582b909fa51f44665229896a174498a913921fe202c3b1940516ae2f8487d8135044210a48368bd3030648a45ed54058ce250142b293e6a80b174489c8671280a15849468bfca80b531c88153158ba23f2425a513b8a4e560a7e4c63327aa178c89d809101563f2449f932f0cd221540c8925ca4a72d54b648a768ba344e42e8925321fe202c968c7c90ec6544492b94c70c5227f45ab90fb026a41b45ed883917a5015615d93e529c6015400d801f24d649b433494c924b9174689c84b50ba2) (ReplayFast.packedGroup 6 0x21b426b97711ffe4a6244cc22107da0b0c44c833f12d22dd415983d52d72109c35582f9254609da44cc3ed12d22dd416187dd8c6622e415d866927490fb6606896916ea0fb416189990c660aec9fe93a50cce16f433486610b9640d444c86350c3e1f747e4819111de2f4c28547dd8c4e0b0c1ea8a190fba52da44cc5bd11322cd433e83db0d6e20b43f293ff153525a6606862712d2301c1618899166a23f4b078c0a92d3303416186272c1e226459a8b4724a6206a47ec67d07ca209a161c2c314322ba444c8b3517d2027454d889f8c56557c12f87670eb25532161c2c315d22fa4318925311322cd436a90472abe2a6a44cc83d04420e9c1eb822b028a07547ef8924907b52b460691d715350b4e12f82d28fbb159c7fb8c0a8fab1f545488a830ae644e453c47d595222a0c2938a990fba56b43ea8a97196229823eeca910fba26b42b3882d23061c023eeca911506227c41e8a91150622643ee87d9101a3f4c3ea8a610dee169c54c489995222a0c2b9958314f120f6292907514dd1f568aa90f90bc218d41ed80c914a114d62c79095232e47f49ac906c8a0303d4850442187c628d21cdced31e4a0a7c64c407180e2241a071c0e311310e36288847b0e9e1e8c3e18534870314e42c543478a821f52115c22b2db612d2115d239057e0d74b3b96db07d60e9c1f8838112d20d1c47e8421261608ac25580ea868f0f3c1ae83eb074e48e41c682c1283a58f44929239057e5b6c1a3810f06ba59dc8a583f12f120e041f583cf05820e34a0e83a729a220f44b494031f76185c835839b02524c2c280950b29d10e061d383eb070125a61f583cf24720b041ae838d283a0e9c096963d2db63b2462f8555229623f4985438da4720fac344838d074e3f6c47e8007246d25160a488cc926354e4496438d8b861a24a0243818d560e341a3822b070124b654c825f15cd244e31491b6913b1aa4a77910290b3524487d470989e615e48f1469f8ae609721bcc67d06f258cc832427184e217821ccc255049109765de839916920d4412e8bbf030e29a21ccc39916f209745df8a6904ca374c2f2899707b62b1c90c8b0889bb0f6c90c439994d2099412e8bbf09ba25a4303827d0d3e2c22198cb3924d9097612e8b7909ba1bdc42c425d977a09745a48a6904db0994991425d87322c245de87090c6a175c498892d292a20d43c9882f0ee220b43b183e320b20d3c98393f524c6101c204825d04da40e40f096a7022a0cc438682830d910e6644e83db14d22ef431387090c6a0e6244ec35d117221665348ac7177a18bc38486350fee1fe4ad94817a56e49647f1470989ba2ef453482650e122b1c0bb8b4926461bdc5bc470994d22ef43c282a90e111e1613282d30eae411c3f095730cb64ffa384ca69177a170c3118bad23ae1584a918bb88c8b18ccb6686159f8222722e8d601239d13765e08a69177a005c30590ff10221b6448986350c6e2efc2e186890bf217dc13d901d242218cc563833504c24472238c5110a3a37721abc64509ba1c2410384f906ae463c30186ab0d5a14342388fbd08ae205c91a89f90ba25094121933c8ba3515442c86a90ed6475c89a85d1219653941b5435789f213742c584fd0c8a5a1c38484fb0cd6199c331861500da492c7ec8443291258c44a2878502d605d41ab8b17155a3dfa1abd24b102e0d5c12a82f71f82435c31a89f90c4e4bba1abd24b2912162c50f83570c4e35443ff844b0f02277250fcfd92c623dfc86189c3160217bc2928d4f243635024a2c3ab196d21661fc83450b162c5c55687d71e21185642c878502ea137410386150a19216632284dd09f219ac33183ab1f9e216435690191f7a139492584432889216613983450b160d5c7828e7f23ce1f5a322c6450cce3c2c286885909f2199c8c786030d5652047fe921090b3137410390190c2b13941a284f90b16112c30a8b171e4e1f5ea3995288c2b515427c87d70c2a09942ea90270fda2164a97461589f2185450f92ef0d66432a3ebc273068a51542c58f270fae1854749905d2a351f5e64d82a11d25191627d863509ba1c2427c866724da191c32294550c9a25143fc89f90e011e1627e901929c1137627c850d0f0a3fe433186bd1fa2199c3eb84d51c3613747e086228f0b198c7e8907b0cce40fc9cb952d0f0a03a426894f2aa5b41ec8cb552994c20cd455f470981ba13e43eb870920f61af43c285b28e131c24982954f0d5a463c00c5527820a400a8b8c7930ed61dfc8b854f987a20aec8e954f78ae6330a1e6c927079953d66158f1aa9e30f944c554e99cf631dc75c8f491eba0a74b2d4f99860e0a6c7cc4043846a010c14d96d6a9cb53dcb90825f157d538e17f83011e1f0c64a0a4ec59e1e3b1414f8c86a7231ab43558345224223e417f40b1a0da141c28684fd0161479e1328f308c133ac46398f331a3a182479e4c8fa8a2479c64750dba1b64e42a6ccd190b2952ae92e866902b94c8e19c8bbaa52720d42f04cc7889e331c99185d49e3b097c41d4e619cc240c272ac14527f6088c0ed42cb8bd24b02145d2e705160b2a6d8c9250cc61a8a1e0c3c1253d364e85a879d0a3a1314b9793e098af3cb4615cf1d1b6214446d4407180e2364c72a829b18ae14546154e55989214546144d939caa0a8414f8d9280e352ac28a8d9500e230b2071d29301c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afa027c1211d663aec04f804f08f212042f9404f8296049c75a812108a2013c1f68c550a0a198c33597830b6a1364221848f1d7d0fb6039817e809f11440278ebd0b5a3ae2027c04f1be63aec22885970a2611bc969404f8242013c94486f2809f0fb475e8ebb0a26049c75a81211d6611442cb809f1c5216d40278c55055e1b943e1852e809f013c7d743ed824205149018504855f00fc961412782423acc75d814508a2165c23d8505024e0fb46cf851527321efc3ce90b51b261c148518ebd055e3ada1f6c45102424a247598ebb08f605142cb809f02c6522c7148df302ca315401f80f500f21b9439990a90c750cf64e290a882433aec0a284510b2e027c3738eb500d23ae48748d010112048475b84bf0dda0cf462a910d01de146c36f86e50a2214543998ebd1b3e133c2d682031c5240a48548df3012621bc075917b06060fb4758433d8dda1b9c75a8eb91d76124c0b2833d1b3d1bb63738eb51d723aec23f846082433ae43738eb51d763fec62a847f1d723fec62a814521d234043738eb5221a1b9439987c31d7605142288597273214bc6cf85110242058c75e93ed1be642a471446e7a72e3ae2230cffb18a905463ce90b508c200440a8463b8d8e34022f9cf8918a9114675c809f0be63acc228919d201a3af475a8ebb08f6144412e44518be63acc31d8eb70862027c23c8ebb028a1b1c6808045096211443cb879b0f3a1ba48868c55091a059475a92b51b3d18ee04f863a8be7027c2f9863b899613aa2f9c4e50926315423c809f21723ad475d8eb70be63af426784ea8be710cc288873f0a3638a43668d008a3711fc1cb43bf88fe14541cbd6df22190cf628a825c85974e5c75a42098c763b02063cd5317a5028e29c93688143090c9a6409f9d7203b408781030212340462a8039013e3b040508079235e028cb3340a1813e3b040848c5501423aec051c48108fe3acc75f83bf1d69028637086ed0dbe1d2404f8ec1021231540818d0100720434714810f1d4603b405180c703ca078c0ef81e11d7a3ac46f98d9f08024814bad81290a360ec474f80a11d6e4a5c2588e53072e3aca051c6e50e661b8437686df0e2e042462a810d1c52040c680810f1d4603b406a80a31aca06c49ee92150422426c72982c5080a3a7c95d82431d620ec493091891be5028e10480a2855f4fb46f942098dc21bb436f8749013e3b040848c55021a38a40818d01021e3a8c06986171d3e0c1484d82c9034a06a41578df307624dc40ce40a38dc21bb40818d01021e3a8c75b82091d6a028c2428eb30962483c9c282c50592394c8978e9e81473adc10480a31d69082675d86df0f3a027c760810918aa018c0818d0101120434714810f1d4612fc382938d27e214442eb8eb1237a3af2051ceb70dca1ccc37086ed013e3b040848c55021a38a40818d01021e3a8c05182090b2e3b3c19b920f272e3aca051d643077e028c75942099d76027c76092c1059609742f986a314da149c53940a3866a483a04fcebb13ba3acc0878ea30616042462a80630206340401c8089021a38a4076848125861b7c04f8ebd099207943d5409f81da043c08481031a02043471489dd1d66315401c84812586082437086ed1d46028c6f981a92136027c2778e9f058a44bc6b240a38dc21bb436f89dd1d66043c751830b0212315403181031a0200e4044810d1c5203b419e93f10f563ac40f08d9f025202842588eb70aa2146c0d181a521360f0c74f40a18146028416481a525923a7a19ec4c709863ad49ab8eb684131b9c3af86e10dda1b8c751830b18aa018c6228e5327ba4e148bf82d11aca12c40d281a9067a3adc6f9820902464d9c9f684c91d7927760878ea30616042462a80630206340401c8089021a38a407693971d6a131c75d847f25861b7c37086e727e21eac376875f1d62077c0f08df31b3e0e5c729917f05a20824622833c872f042408681810252042408680d3019e506c1c78397131a10ec123812493331e2c7724969ad7e293a477c82d040e3b6a44cc6872c5d211631983d90602450c0559100907b0cdca7e459184e60d1473945458ff23f1a1f6c1e30f5506ae0d5883c858745f42c8861e8357211444c8c07035615845f441ab92d206ac5ba884507b60f4c1618bab07c62cd41ae83c703062264603881b0f8e54dc1f6854491330f6c0d58b7505862eac03083e3166921161618bab108a2fa4606862d1fe20ce454d4845908a2ba41618bab066e101c3c48fd303562dd444c8c0717f615e493a4899a8da4912422cbe9058606ac5ba8561180e1ade0ca8873248906ae1618bab07be06ac87b90e50ec2411c0c18fd3108a2fa20d5c2c317560f7c0d591b10ef2411c87d813521c62fa49328561113106ae12a86b705520b1c0d58ae88d6f0b0c5d583df080e1e4c35b41ab85862eac1ef81ab07b223bc4cc87930efe598410389e4933306ac1ec86b7065a450a35bc83505862eac1ef84070f161ddca4181830d6e1aa44b4cbe90c5a303235bc2c317560f7c5f485610d6d23be5f482c317560f7c3b090471fa6438ca418183108b18a4b5086b7980e211493a41ab85862eac1ef8a1922e220d447790fb2b8a1d843b190e30f16520c88b81ab0d52580c32586b691df04d45fd92750af222668368c0687db15e45fd42c3858625a45ba83ed11320f5431982bb0192) (ReplayFast.packedGroup 6 0x5cc6b5816d1b6609cc739825f242e5a4c68d4127840e3c1c1398e7300e6018c07a812102f236cc09a81e1024e09ec1c192e71e263b9c046830f02a204ba0dfc673126d054611b825f15ca19cca6d93c910221d2c32d87ef0bbd04be54b8a1d104219cc31c8cb8824f01cc62e8ead152e4f6c33986d682430dcc1c483851d5a561478940bb8fae013ca2a9420809f24c4942804f14ca02ec51780c5874a4cea05dca650fee4cea04fc7f70a89013e532827312624f94027928524ee504c8048a16809f0d141398a651262398c9f283af280e4a1404f86ff009e1b6457388571531027e4c19544809f24c494287fe808f392c7db402d808e00b41f68eb8808f3ae4016809f257900b60168e29008e05a475a8c55009e11fc75d404f809e359401d8eb9018a02ec31d8eb71d6a10cc034802d1c52023c1cb87050e7a34043d381c30dd237cc03e9639022e03dc3648ea304ae1064729805723c9031675c80bb005a38a4023863b1d6e3ad4219804f1aca027c0b48c5500763aec28d847f1a021c1439e90e90f461e6475987c306ea14cca65876c817700b47148eb5009e3aec2888ebd1d7241b47fc40479d6a367c06280bb0c763adc75a8433097e054431d8eb71d6a367c05d81270e0a11e421984bf0242013c6b2811500d2023c04f815321465b541b98df31d6245b47298047094a1ebc365823721ea3a7a093c63b1d6e10cc25f937c8243367c75a863b1d6e013c6b28c550076049c09781210e0904be0278d650176367c08a863b1d6e3ad421984bf08f23ae40978ebd27c2054620e870c825f00b48c68e28824f367c75a80c58a2a3aea05dc04f1aca367c08a863b1d6e3ad425f802d1c52027c75c80bb1d6612c468080c5264a1b9c75e84cf09d504863d187a7205a1ba40df966a818b013c6b281150c763adc25f802d1c52013490390af034a37cc75d81e708f6145495281510e0502ee6cf8eb91d6a00b4714809f017634040628c550926403c75e81ef018a315475d85150926013c6b2863b1d6e12fc034809f2cd642f475f91ff1d4613a49b384d11d81031631d8eb7077e3aea05dcd9f1d7218ec75b8eb5097e00b4714804f1aca43a40e18df303ce02ec7518ffb18aa00ec07b8ebb08fe145403c81510dbd02ee874805923ca1062016ceb91d760844759863b1d6e013c6b286f3017637cc04784c103ca00b43858c550f2e031429c948b03463afc1e982072822076a062c63b1d6e023c1088eb30de613040f2802d1d761c2c62a859d02421efc0938479018a14ba093cebb02421efc0278d650c763adc37982111d6602ec6f9859d013e1e5c093852f08f64af475a412783f615ac31d8511251e3ad426691ad08ea110494a855505bd048631d8eb7011e084475986f309820794016870b18aa027c3ce87d30e9e161475a80c5257902ee08b81a70a824a9438385a8805b1bcc04f802d0176315406281212c6e3ad2090c1210de5031624680c4817700b437980bb07da03160908eb4817708440278eb30de602ec75a97b5235902ee05d83030c763adc260920b0bae51dc104402d8176013c6b282111d66012431d8eb7042a367c0628c55024e00b475a93250be500b6181809f099a46b423a802d23b63afc75885e9062e3b02093c04f1aca084475980490de611e403c86e50f863aec2ce852e818b18ec75b82111d6610c437980c508f2123475a873f1d75031610a8d9f05963a8c18182111d66013c6b280c5022e37cc04981fb100a3ad412e847b1d75031610a8d9f05963a8c8028e53018a02ec1088eb30de6079431d8eb7009e359404f81271d3e45dc18882371d623b04367918b22561ccc04980910b2e5ab41094127842a367c1658ea30606084475986f3009e359404a812f1d820c5c7588201100a3ad419781271d750cbe0278d65034a06c4b758d00825f18ec75b86f30982013c6b2812f225607ec2cb8df3034e0d1a165c09f06120c141858eb11d3e3b0404a918a842b0844759804f1aca1bccb53821518aa11bc680934f009e359408a863b1d6e130423c848d0dce3ad210ad02d0dca42f439880bb0606013c6b282111d66012437981e5013e01cc03c92af264a11e426684ed0b2e271410a42118de607940278d650f3614046cf82cb2d4e42f481687310dca118418180bb0422100c7fd8c55065e4aba165c51d059514067fd87171be6081c39684618c763adc2308ffb18aa018c23c879b0de613040f2808f0a02165c272472d825207ec049804f013e0c0c07584d11d820c2c18b83111d463ac474f91df25920f5c00381da8e2f315407a804f1aca018c3cd863b1d6e1bcc26081e5011e150498685a9215a1c5c066872d060608444e2c403065f0cbc8ef8ea288c33aec3cd86f303ca013c6b2859d08c200ec437d2c321d650e23cdc04f1aca06940d890e91a011e5e027820702f51d7e031908d25851c2e031848101ea423415746f3840e013c0c08ebd1d72133c04f8ebf092e13a2376d1750b151b9e9f0851d0e2a1e9c8e144eb8b5a13aa31dc04f1d724f8c28645f3adbe01e2237c04f1aca04540d880410e165a9a228c1df011601a426380ca832f14e42c7416381f2458a093c74f2b624a92090c5111d75013e2288121024e3ad40278d9f032e4a240b185b504063f5a0cbc1271d6a13342379031024e3ad4090819688df049c75a83ed8916)) (q (ReplayFast.packedGroup 6 0x6260c48fd108390626027828717a1013e5a783df031210645e893d3009e47ac92b859b1792114c21889f4883306247e8841d03132d3c0c48bc904ba21eca7b4189969e062420c86bd1b8910665878fcb13ea10e45e7868508c22f2420c904288c3355c1068775281d114e1ef845317a219c434788150f26370a229c41d20922b34537825f264510c620c843908622f3a21cc3df1ba629ba218c6890862410c5e8443191e62eca20ecfcb179210741ae8439100610c43e78453041a27d403088bd178a060c893825c88a71c043c593a914dd10e621c8bc8883b2f245a7841d087315945d9443187b621ec7f843eb869e5254a279273207213240f293ca850f0d74338828707d610b488143eb8ce21a3c4048fd307b60fac1fd92c716fe18d45e792b702ee2b32143c6710d1e20543c988091fa60d748e4843107b60fac1fd92c716fe18d45e78287080d10c64998bc50ac22eca216c8b9268910661ef8419159a597c53744198832182a20ec2a514dd106682489f522e20fb68e486a887d30614b88926886f718cc1bd43bf928a07621cbc3d113f909ee13d931a85b3189ca63423f8d7e4bb20dbc6a90efe472cb3a92690afa08fc3a541b58c56200a0d8c3970c5e09ac19b82d9036a0dc40d881b72bad06d63b587630d521e2c0da93de872f09ac31787570eba1d64823878f06e24f7c0d986a886ff210452b4375949e0e5c1ba4355949e2dac1cb837f077e2dbc1aa957d06e90dbe313826506de17521dfc39711ee2bc21cbc397026a2dac8368a4f2cf6475a1cbc39716de0efc5aa862916d6293c13283390bfe4cea1dfd06b167d0e5e1cb83bf16aa18a49e2814523810efe1df93c516be19d434793c91016196c3f28b552cf649ac7fa8b6a877f18a45aa439796aa0dfc09a8b5f0cea1a3c406862916162d949a4871d089647445b6439584ca0ce415383a50e890dfe1bf8b6f169a2dac5aa844f0c5a293c13285d50fca1fe43298339066a2cfc37b8ab28707113c3168265216e4fd21bfcb5516d618b44b4435586aa293a1bacb6b15e22cfc580921c86ab2db4b168186868f121c944432fa5060eb44e486630a110c5e8eb8a8e86274684a90430f9aa24a247eb42df92a61a9cabb42cb8c4e18dc98a87c50c990a9619c9718850b59cc8bc42639e723ccc23f8c72842b15a4109c6310da908461f7938284134e9c63941e7853a17320add5dd143609ac51f4153a8020546a8d820d29c9053e1ca837e825f439c0bb412783ae040c27441158aa63f3205ec579173902ee05582fc817331fc14f8f0880ef236463f404f87f643fc40a87931965004e24390848023013c00896e1009e539400983370672004431380b900ee288a05cc68f0cea289203bc80b101a1f94b50952b251241b422581350ce2537c9fc4013802600440278c3d0f49004e0088627009e19d449b4011809e09cc1a287d7017601dc302860b0bae004400983af06e6049c70f817102d605d46af8d95188602e428a8e69090e143205cc115007611e40a9902d0dca01e405c80bd259e4e242458e68824f013c00887d729ca4fa420640138fae09cc1a28e631c5a5394206878b0f1a1d8c406868f0cb2527c1398e630026546c83694552a961c02009c2730446067a008c0770c1611e430285d701761f5c0278273068a049c097814f075e054462181e725861b7c37090a70f3200446ca838902ce0e147288d5f1cca0c4c144801326de056a008c47925861b843cc86df216a4d74b9b80111cd2121c2298e6683cf00fc0adce67092239b20a8c15104c609a4515415188f2053c10385d702a205e41c4838502b603d496182850dc2358c3cc8ea90922122c752936d1d4d056e6108c5318ca08d418982890e761e6463584790922122c633936d18d105460a880ed01e203d499b8c1682a311e40a781670bae05440ad81e7185a31c463485eb2e6e145462987130e2a08d484887a728460a220f3c5d725860a1436f90b503ce17ac79097371b69079e6ce97371d4d056e2eb85e90be231c41428eae82a311e40a781670bae054461681e11c7631a42458c6a82a3059c23c85d725860a1436f90b502a2079c0ad848b0be23aa20f3c4c72e6e482c6d3415ba5861b843cc86df216a3c546d4934126b9054623c81670922121c78c90b50f3a18d42eb938d2e6e36ac04b843926ee32920a7c2070bae09cc731817f0302318c01e80f525860a1436f802d0f3a17ac2f88f091dfa11942638463271a1444905842d1dfe3c1477d8097028e40a4281815a825f081c1b983af07d20602093c0770c161f5c1a284971e0201dc3058121892a543a03bc7d7009e09cc1a28e731e0e53941d78373024e04bc03b814f1b6605440b981211ad505461398f07029e081c0bc8145033d053e1c4816d18b9048613182070bae052c08a880f02f21c34389807321264244090814f0d1e20443a382570dae0a941898288829f19d493b862b15ad01de1b98f0704e639cc5158a1d04d201dc637817302da35ac6d98115101e1c348498a830cea440c090c1b3027501de10383731e0e01cc07a812100ee05e46d986df026a078485a9157029e19d41aa93c8825f0d143eb804f04e639cca72840d0f1a203434786750f1e1b647e38ad6824f09cc7398127081a1e34406868f0ce6573c572412786e6049c0978a97143a06fa097cf0718de) (q (ReplayFast.packedGroup 6 0x35720c4c4eb1479047e069971a823b01b419a95b681374e6c63b4065947a2cb48eb89cf251a502a007c5670ae619ec2cb85a9031218a416f86370c7a18fc89c8cbb21ba1c0440d88031d8e417429283e707be1ef487187290f72082c9138065001e060c1d981a921920ab486384f109ea128c253855d0f621bf4488897720d62352007c5730ace0624314867b05be18f431f913921ba3b1c82e83e710061ee410592270c6e149439487010f7a003c25d81bd08964dcc09a97350a4613c4284400f8ae6159c0c486290b2e19ec16f863d0c7e44e486e8ec720ba0f9c40d90e310061ee410592270c6e14943948065023a1c043de83df0daa06941d8809b013a1cbc3af800f023e069c156850f06b2481461c8ff31c1d0d666e78ff318650ab629184350cbd069e2b991390a4a18fc31b867b0cba0d6429193730e36029208fc4f706b6047a08ec1a50762069c04e81a91c2e48146ec800f8df61b443a8800f023a0ab41de41a78976350c3859207193501960d283b125b6376c032859309aa13640d381a90976112c38593731a6a481c64841a7834e10649028e13158a383220ccdd5158a37320d3c5150da23834089819c80cb07fc10181a71b120194b9a86d1037a003c08e809d205d069e0d281a7035243246a686c719a10b7e2b9867b208106262e385670ae606242d282df0832459441691372afa2f9220cd57d20d62c6a16fc1890b4a171c1d885730cf60b7c35c85e115da36445c642df8ace20b441a91370f2646445c541898ace0b7c0c485c885bf069416f856708c210648eb804e88c3171c2b385730a4a262c2d083e50fb61f2489b8839163211845ed45c996ee4f0c29290988b8f16a42b3857317ce51c491e91371d8e32ec0d587db163a2f7c4c185c9176d16a62b38573207516962b395ad247a20bc406878317ce159c91e95ad105a20cc3ef87c9107215cc2d48567171608342d245a9ab5a20bc2cb85a917b50b7e2b9867b0b2e177c2e382df176a18dcad6948f230220bc5db85a916ed0b7e2ef85670ae60b7c29285a10fb644dc5f245c78bbe165c4fc85cd0b8d177e4ff82df13e117362b9818510724ac43e486370fb62ed42e4c5250b41171e5ee8baf05bf149416f45a989f21f844929289089648c42d494a92b5a20b4a8894550e0116a6312951122dd16262b292648b0b3fc497f86a9065a09543bf967905f115f62af856f2b3d154e3168565103115162f78afb04b914be380882d0f161b543b883e32a0e102419d83ea85bf19ec2b982de8a0315e48a744eb946608344ce44bf828e04fc914892f290d12361e984f9249a0654439905a88df1aaca16966c82c7078c0b140bb87b202ea232d42729a5118697a924688a70f6483943a18cc20e82210c56908410abe24082ae8873171c49d43c183fa0f021dbc633076d10c6044909c857b036c15e442d8c52215a210c6312e190fb6319858886ff18ac91f423f8b92303a107c5c30c190536341814c824f08bc8859129223e4044814406d802e10b40a2906d14d6577c52b820f14da049c523825d009e01b4510867b07be524a107c127148e0974216867b041e081c1148a5707be5714b3081350f123f4c83686b90af229aa107c42d002e412400b86bd085a16dc80984cf041e049c52384e923f2040c0eb81db030604d482283db07be454c52b420f802e1af4107856b0b6d083e0938a47085a0f5c52b83d904ba0dfc6614127885a005c1e9820f198a515c11184cf024d083e536825d07da08fc87c882d0ec628d4a26842d0842295c9969307040e04d49c38a6b0abe083a210c42d2bbe005a11fc42d07a6005c1ed842114ae0eb411f43ed94ce29b412e944d0cf610b42b2843114d601841ed83ed21b910c600b83ab04ba513429c858b09ca3d621f6c62d009d083e44583ed0e02432c7f895f70ede20b410783ea885b10c451a842d14da106452b89a3041a09741388a4706ba51342b3905d0c4a18ac9a38a20886309744d1842d14da106452b944d1aad10b620c8a57002e3f442108a350d7a10b4a629307040e1d842db8fd325e110b600b8fd1146a106452b8421134604d48368a6b04ba158c4da4419802e32c4538825d13461064536856707da45ba20cc017075a41ac35f822f0b7644a452c94ce87db18a453340178832013c7988a6714e6106412a804f0c5a067c1f68a5721fe202440a880d1fa61e4c00b8a4720ee445cb50856b065a2114535401794e6106412a83ed002e43fc40a8793133e295a00bc01714e51076314889c883329cc5339547009d0fb6539824904aa0fb497d8a4687db29cc12482550456438451a432f97060cdc56742878c522eda0c4c20d04e1052e1eb88c0809f06240a58b0f009e2f441438aa3169d06265e2804f17a219c4347880d16162eca027c14b161e013c8358b7e8297052c2b5804f16fe44a434f8bc88297062420c8b4f02960f6c197876b1f960fb2197c04f16fe0f3c1b9801717a224f49838135075a32c4941906d04ba238c5e7866514262f24216916e8297013c5bf8373002e2f441a79065112a20b40a58763260e04d41974419831227d41f29165105a1d8c3bb90fb256604d40c2908a824f049c0ca818d229106260278b7f06e6005caef8bd0809f29bc0278bc903122c3c34f9628809f062400b8bd10d7a2c3c1f1804f069e29bcb9e810b1599) (ReplayFast.packedGroup 6 0x175c2fa8d0306ee47b41444227a51a0b9c05b81c70642022404780e919c6068c6678d3d294634ac11384db088e34ca113c08f011234f43598d3e838f0c84173928d016e02240e380e901ce135c26983fd044e0cc40d1929f27ae186433686870d0a0df425b8fc3078207120e3c32105ce4a3405b81c7044e43bc044808d21e2342c046808921de068c6658d131ffa4a84223c51d036d089e05b90ef05ce0f641139125219d089e04480b7011a34541908d130d66342a0e3c32105ce4a3405b80890c2e071c343868507f212dc7dd8fc3066207140d1822686630c8405b808b01121c3467441c78c2e071a113c3c106f9071e19082e7251a02dc0448ffd095e53240188331034659bc1be81b70782118411381c71235089ea2582270fb216821e0c1b701121acc69d851d19a90df60448d311a52333428e89610ade2572198c32105ce02dc045808919d233b43598cdf06fa3372190d28d0b150b9e173808f011202dc04682bb1a1d0b9e15d928d016e43bc0c6833105ce0f0457783208663022404683ab1a110c86a6492d90d0e57f2173c5e30192184c19841c787be0dd20dbc90d07be23c205fd25511cd02de16280b7017e0304061808b05ce071c0db808b011e02240468320838f071c045808d29560aec8828dfa85cf071c22383d9011602346fd82e70d62380c34d8e18888f441438f96188643089c3d990c7121223b44a4905124d1089e045808d21c6089c48a926911e9089e3e3808b011e151a0dbc91b129625bc1ba86290ac206da107c20f02b9071e0e3808703ff177c28341d1815202ac35b818d03220aec9ea812f0a12083c7554001a09200020e2cd071a96176c69b40018c7633140e286cf0446138c83d86bd0b2e06942db933903a2071c0008497092650c2000c479000215442d58447006615349ab8123016e022404683210c22183c13a9503182a33dc9508d15052a4f6467f400180020304047808919e621bc60c41d189c64ce435781db2d2643b400d86bd0b6e07fc6608178838b1b3c83d86bd2932089c27081c50b6e07440e481ff0e2a05e424b869d0b2a19842a88c5e8e2b04a466041d18d7a16dc1e9907b039e0744b4990ed003605e41018cc0839f12dc0458089011a336c6718fe90c2e336467685db19c2122c67541c589c2021ca4c86bd0116022404685ad039e071410c8ce919b6338c19186170e1b337c3598cec844f52641e984b70d7a022c044808d202616cc99f8227039e071466d8ce31b723fa46768cd90bb63eec670470586fe1d4c87192688d9f1c34a4c943d0d9e1c1438a894f0ac23ea44b947158116023c044808d21aa1d4c7d487c70e2a251c2a589488e2b022404690d50eae1f842b089352bea225a382c8b11f52158445b46cf8e1a1b3ca4c86250e0a239c389875d10023f12389c089011a0dfa386c6bd27ed1c2e454867d2c911c1e47388c52b522202367c08b011e22cc45592550d9e1df409a87cf20da152c45b4705811602240469255245e1dec12f875906fe221a37dc75906fd18ee032863a8ce719cc2a446b58ad2255a31dc63b2c1e1ad237bd32f0de718cc15d8ae08d6b1ad445346e7a1aa54043ab46b59186264404687848ce713cc4b6463b8c7619cc032897b0116023c2a3856f0f961f443e790470efe20cc92a89010456239433e969b0d6a0f6c31a80c911861b46aaf88a68d9f497c92a467380ca262231dc0650c75197e2b3856510b518ee31d88751312021c32f8b3b032a255c2b292270f7206d446182bb1f9249748778057124d197e480860da4aa1dec3db860c8c7726242b3860d0f6e1bfc31cc9570c5a2642306c989011e022486389568c1317acb2541df83be079470245f3857618cc43694ab26c2187a2efc66709fa13e427d850924da114c01a45cd8d160dea2e5c5430b931a2c0084193a5ca0f6442292a30325171e319801083d30f4c27c8b3b032a07a49338926891b123493540db812a025c06d80dd25f9169628482768a47430417c450fa2620c02284c0330c66172c28444eb812a13aa284c2b909d513de01a89272d8113d6a84827689d71874b12862083cf079c03b44bb8d5241543b5835106e2295412f8ab4894f017c028849a80a71434029907888eb0904993447399363b5414f8f2688c3334c28a8d36886b1674749436f86de46ca212c4872365106627c914887670a5c0748836875b3f04a1582f886df13648dd860320350d6e1f281b886b309941ac4127907e4214a284065875a1094093835b06de1afc83584350c6e112c032857321b62c64314908086b71094093844b06de0d6c35f86a50d4219843328663120641ac80383b3092a11841eb841888c311845418a910faa26b450e94c288c348c4a3387ec886b28e459085e504ca2a941ea8c3a884b1afca1a44238c4e56721d9c27d005a1d0c7e183b30d5e187214cc47308ea00cc14c436f8d7e1a8433185050dee0d6c35f86a5120641ac212849104e6112c2118ae5155228b41a7836e8847112c21a8a4108462a5a21ac25f1cf5109635f86a51206181a211c34f04d644f220cc22108490f9e19a8ca2824f1afc350866320d6049c35243b38caa50ac211435b8d7e1a8409a93c084c7098c304435984be2b5a16fc04f0a562fc402742ada1f60d52105d05d040e076c28680992819069e19c89ec82af055c60e82a1053e)))) (q (q (ReplayFast.packedGroup 6 0x1dfc94941d9808e18ec045808d245a1c847e990e324d223c487c954903b1076e023863b11ce243492a877f106a43e48b381d99f9e02da060c633008e000431d808b01120304429891b0d7a48ec47392550efa1ca48368135121215a40de40c18c66011c00080c107a252644a589810c5a21942b4808b011e022437f86a90f6e1cac25c93d10379030600081d9109e022c04488ed0c5215a4060880283b30004045808d24d2438c0ec886503b6252a0ecc00103b221ac136884283b3022c046926921c614e40238fd103b650dc0ec88ce83b715a493241d9826a415a0e7c0010c76022c046884f24d2214a061c63b017d011e00088750d6a011a060c7290181011e31c9251008e000443a808b01120306a8a81bc808f18ec494800110ea25ec2b1800b1186000443a863b1252022c044897b0ac6011c0de8135011e023428384f10cce13ec1f4926d1201011e00088750ac6022c04787210f8e19ca004c5bb0a1a141c874858f0b6e480c67140018002023c04580c30ea61f1c004804712f5002606187590f1e1d4c871863b000224a406088c30012022c046926912020cdca6085ae8187000406088c30c761c4c49440c18c76030c35b800112f603043e3800112ae158493241b7937a12da061c0011202000492a877d0f9e0304946897a81830004045808f008f152c4b6400980022624004897b0abe011c3e786391005011e045912712d9002631d80010012230c02386b71201011e000860c801300044c4800912f6157c31d89290017022404681ce80130004045808d00122404917825f114d0026000863b12520024472898900c2255c1ed86310aca541445340098002262400488c30002002c480863b12521adc0e3897a8017000431d892901160f74959895721c61622004c0010c7624a4044808d0da21bec3b340018c76000400580c10012011c45d88db07c60d3cb9e889a808f002406080c30016011c45b88d7036e0d3cb9e8896808f071c02341cf8c563f82023c55f0116023c02388a8838f0f8c045808f0a8e43f4b4d41b787c6235a005c00b036e0b041ae8687010e071c49c803117c1071e0e380592a9d071e00581c7036e0afc1e9808f0112076c0ec83ab1a42224469141c7801606dc160835d0d0e021c4a2814910b906de00580c307560d74343808f011a3bac9ad87251dd9030e005808703d1030600488ad1236242431885650746489a023c1b50f9e151a005c1b7008e002c06083ab0116023c0468e011dd652941ef8f348183011c343800b0012023c044808d115603041ed80c30756348477581c31fd238d41ce8405049e59c477f40c38116023c0468ce31bf20b94440825f1bd50306045808f01820eac70040c1811e02340609125294a3b8c19988808183023c1d58f34808f002c004808f011202341fc8047018222ac46283e31dea34ac19b8f0d063244b2060c009008e022c04692690efe20d406088db0bc2234a060c08b011a49a43bf88350ef61d6438988bb2a9222ca023c08b11ce246c46490f30efe20d48b3890c8017022c005856b008e030447388c921e6444c8b240c18012002c2b580470182030c38340c18116023438588aa808f002c2b58009036e011c06041b7801222b4473808b011a071a023c08b011a011c1ba92690eee266444d40478012011c7f4800b09aa073c3c5882d036e3b942f08892836f22040db9596839f0224046875506fd06de1ed86bb2e39011e004808b011a011c45681c711cd011e00594030116023402381b707f223141f18df6836f022c04683ab1be9011e2b5808b011a59241ef86790cfa19ec6fb83f9040a0ff41938df51be20e148b48d8480170234023800b036e239c0e583f9118a0f8c77b41cb87563bc20dbc00900160234060808b036e19ecb2481c7a45e071612f8886836f2434004800b0182030e1ef80c28183022c04688ad1156592433d88b28017002400588bb0ae622ca005c00b06aa15cc478400b8012002c060808b011a0eec3bd87b7018603fe91389088187022c04683bb0ef61d64044837e818300240db8573001502de46483df1189011e05b80090c2e3fa430c80470182030c07f81a3096e3eec76f40ffaa3a12dc93f8ede8187072c30886b10d36030a060c047018202246a140c1808e186430b9105011200247f48d4909ca02240d1848b038a12da023c009016e0304023871f01fd068e342946881ff132c30c86171fd24f5c07f86850bf2180ca58946481ff18dc25b4047808e030405b94a501121acc69640478c22002405b81cb03864414358800b01861a6c02340c3ad26598a060c0b70112002400586170182030c67a859b0ae622cc3fe890c8187030406184151121030e30b80891a890306004800b0c2e070c8828e4d0b3a3ed205bc08b011202dc67491051c2d02de06080b7220a022c0448cea816f022c04480c3220a335c673859d016d030e00484cb220a522430181ce81830024045808919ca02dc0608de701fe0734970850c8183022c2ce8e14816f0024005c08b0112023448d83750e0a22ea004c227016e071c6718089011e023468782e7001234ac17a8c108013023c0e38089016e002469f83210d6634f2004c0b70112023c0e382e719c643c46958227251a068c66783211a7a06dc28e8d3300120224047808d064a343a004c089011e002c00480c10186) (ReplayFast.packedGroup 6 0x5a1ddc68120c641848294385a1c20e1444e43b586c64eea1d6c62920b90ea62ed8f488747067c12a87630e0243dc8ee439d8d220e163148b1886ff4054915437d81c60c845248f86851307bc144432186422fda198d2e722290c8619081ab076a2a12190c3211fa22fcc54291d70aca2f52190cb2306422f545f98331172e0f8c314837d105a20bc41a87630e021dc43c994d5260e15a49318407219a10221bec62906622e5c1be8343102a1aa42b48a07209243fc0d54343a92a513c26483e3069e1e4c3b586db080e1024a6a903901f20794161432186622e5c59183e317aa159441883430c5a3fc486586db105a03e4190437d97ee2b64198809f172d0cc603281ab0a862fda184c3d31299066e135819a83c73e142ce8e4082c718ac98040cd83c60c240b1873301990c8e2bc93f280030004297432180020faa18cc001233d0b9e00090a085af000438c42d580024fc2065c00101950b4600090b0858700049e542bf80024faa144c0010f410056000801484f30004364424f80021b12113c0010df9033600080cc842700043d5421180021b2a102c00104f1076e2038b8283b3099403641cfa8d60a4a0e5d4270759071eb6581aa838b2bbc0c541bd84be0f9a0ddc9bd035506de19a958a836b15bc2bc8b1e833718bc3ff414981aa035c4954141980641ec5fe40c1ab6a56ac55d40bf87a65262005c62b041a002a04ac2c905a23972047c0e502c10236287904a81170c8c04a88ff273902261eb83ef031a08440ea81d7259a4562043c2bb0b8604bc37b9610808f5404109400badda5752004c8ef2bf1000600080091016011a004c009008e0002004c0090eee495400088ed010e551c00540878eee4954004800b04ca2202004c7c90ec61d54045808f011202340cd8009010e09541b8836b026a197493580bf01820b5c0da8948817f022c04788b1017e22da043c0090336000440687c90ec61d54044808d033e559404381b721aa22c41d488b6810f0f4c043926b032a2cec0a480ff8282249c9dd80348013066c0048001101a1d5420180870112023422581bb033e0f4c07f90d5116218b4a5e96a1096e22dc2e18195167649149dc892712f234649da41bb88961d5412a93b3117e03044a7419b8ec6002400088091fa6100c04381bb0d6e067c12a950b06d60d3492e88b903360f6c4518635257d06ee00488150f261d8c0dd8255133619ac1a6866906da0fb4a2141bb8ec600043e4836b0cb6197432c8fe7036f022c047894f017e25ca0dac6a70a9103fe3aa8009011202341bf88be81830224046971e817f15842a4400980020024023c68f0ce20002005d25511f50026004800b1016011c00085430f6a023c044960f1302431c4a740b784aa067a023c0010a8622fc00085431016011c4b987550c56023404482d704aa1ddc92a80010a861ed43b1819f07ae237c47d894f260e0654913813503aa08a44c04047901a2c2c4a7400b8012002c2a180008017202c3bb9255045623ea004c009115a18ac044808d0016202c3aa81c505ad00260048001001620247e9804724320f6c1fd92c7036d011e005880b0eee02fa005c0010d1e19d448640099192002c45680091241002e4908001119219dc045808f0b0e1a3c484880b0eee1f2405f86b7122a15842a484f312190026044808d0dcd0006004863b110e002431d8001119202dc4568089113d000602380c10c7602dc004808b01123f4448d8567001606f409a81bb040e0eac000906d02f606042c5957529161b4c674400b818218ec00480471fa2246c2b387290c7602dc00481b51159002605b800910f2030405b8009001622ec91687290f222292005c047001202dc7e888a910f2002405b899704ca22fa004c0c10112023407f800b038e081c106889b00121bec393400990fa011c35e80c10002022c04485b70ad6072c44b80090ac654920e5d06d026a15c20e3c3370182556c0458089011a1c8c3aa81bb0d4e0b52005c25f0016030207fc0c1008e0224046837f0eb61ca491680ff04be002a07fcfd11135002e19b8089011a0dfc3ac878f081a1d5c82383710366002a061d067222d030600080c110c2022431d8853016e211c046837f0ea61f1c0e540c18002022405b8847011a41b409a90d110d502de07f80b70182022c4b7808f0186152c4b040c381fe02dc0e380c112de158c3e39265129502de060863b0116023405b891512e607641e888f524d21de482393b1112d02de0e38633008e18ec045808f016e52641e880c3121a1df43e7854a816f158c023863b011602340ed87d10f9e1dfc419926903b20f440e785792bce3f44a2780b683b7022c047808d0a9607640e7887712c907668158046839f0f4447841c7800203fc43280c1000221840e587cf038d072e045808f0a96217a0e3c0470c661af43be923b039d03fe0608047000218ec045808f011a165c07f885310c207642af85470ade071c3e8884b0efe073c1ae943d057622e416181ca81ff022c04780ff245a1c843e385470ace1cac06086a9129218b44b940ff818218ec045808f122a151c3e687b701fd03060ed863b0182000442985671212489c31483a283b703040ed922d0e4e1edc3958567011e02248639461129d076e0608001011e022432f885b10d618b41d190c683b3000435683d103b6076442781cf10be)) (q (ReplayFast.packedGroup 6 0x6bc4f480c5139a26a41f1921d141903160d881b7243226e44d481af13d2097c0628a0c83b70ce44d441b787b606c450581af13d206dc4dc8337080e1e247e990f9140506de1fa83f307b606bc431835d24ba53e47e68a0d003600c4313857f1d02283a0d8c1af06ba06c40db891713d62aec90c83db07e60fd492e94f91f9a2e7400d8031226e15fc41692c7173d06de0ed81b106ba06dc6008adb0d0e089c9bc948b0429089e0db8bfd0c4e06c456d8971035e0d741ed83f307ea4974a7c8fcd003600c42bf8e8117fd06de0d88567036e2b748eb8a26842b0eac1cf41b798820f44106856706ba06bc90c925d057618cc1ed83f307ea102c8e9843d1f9a518400d80310afe300a0d8c9f9035e06c410a81b714b908560058bfc836306bc8eb81b114b9076e87f880d101606bc0ed8215044e27ac4dd81b11425089e89b8caf15b9085687f880b03b620541ae89f924ae18940d79137173a16c45fe41db8b0e28320d7c1af00ca089c0ed90ff101a067c12a92fb04562d4c4ed8215156106be12e94e7035d097612e8065044e43fc4068a0b08262f620d7c63300ca089c9de863504ba43fc405948f035e44dc8198bfc835f18cc0ed822b04ba019411390ff10161ddc3b1903314160d541568bff06a206bc4df96cc84f709941d2425d83b608ac032822704ba02dc97d425d80ca089c4ed85a916b9089e12e822707aa25f40ed83a711c50976600825d16d228440078bee84bb089cb6d81da844f29d45478adf0c561b5482381db2cae08ac5b441db83b601940f8cc0514ea0c5a0f4c62b0c522b420edc5871652076605b90e0834f161c0d3934b033e2e2c314825524e5069e1f185870cee1a3c40a880d0f26101c0ec81a7135907661f1841320c629e20d1c5c3231e068c3558fc12d95052e084844c823b136c8d340a983e21314054874e817f49cc52140a98f4e089a036c0e72799013e15a9673219d005e1ef90ca8013005c03280090152005c0ec804f0296278c05f8b36809f013c03683eb2645013e03683eb21ee1d9c36c81d913c6005c00486bd009e189c93d811d0ca507660ed81d9002e0024054806d07d643dc3b387610fd23f4c8718fd12186013c8d887ad27fd076e0ec8009002e3f4403683eb166e265c57541d980da0764004801707d6076ca6a8fd115f1076e0ec801700121af40548767208e1fa40ed856324762dec55b928908964ebc02741db83b61b520ecc01700123f4400b80090d7a02a4027923b03b20f8c90e806c83b306c455041bd84ca0312004c1bd00da052c004804f0aa62dda0dec01700da013c05486bf0379052e0ec806d009e0316313833901890026027806d002e052c0f48b7d0c4e00245e586870152099419c83a50e8a1fe4151827b2bb107a600b80a90d7e01b40ded1d71fda27ca0a5c01700ca052c0de8b7d03d2013c4f1856704ba15cc57c867d002e1a1405486272b4218d430a96ca83d3013c0de8af916fa07a459b928d16f6189c47e41e987a6052c0de8af9120a2df40f48b7b0abe0a1cae988ea850f2adca6e94d683b718a45bb41d983b2013a0a6c3e30ede1e2c4169039029a101ca279495062a03e42c082e6837b06f47e5806d07c60ce4ae69062837b3f2c586806d067253ac583414b802e0194004825d16222f2c5c085732c5201b2004c009009e475c03641198d521dac380882d0ede19e42df8feb292a4c1c1f19263289e432ca8381190c86190428c82be801300240a5835b00d9052e004834f050e02a400b814b155e555c55b83e3192a18dc21e882d20b2081c3b1825506da208c0d989b307a652649c38ac8829700241a783730152005c0a5955707a252640de802104ba076c416876329aa0db412a81350bc617cc2ef90970a15076e64a95ad16f906f6054801707a25264aab8bb107c606e4036414b86e602a400b806d037252a48614009850e005c0048aa103b62adc0a58fd10379052e054814b002d076e14382d300122abc1ef8dd300d90026169800924f602a44f9832f15d6271c0ed903315f10cbe7e880168013005c35e89f305a6005c35f86bd0d5a223c19786370cf20022169c2870152005caab82d3156e48ec35e832f96fa15945bb42d380da18dc35383390c9e1fe43f294bf009d0a1e03685e5009d02a6054804e83b7588c8b8883480130f7c0049622815318cc8f3806d0152189408e80c48153019400b4047815202ac90c835d22f64974997819110a9005e02390ff009e202c00b913681a3484c10380d0802f5bdc00b41bd91062b2a068c3df13c9011e5db804f008e2f1c2b083c0810f57dc0004047809e021c4fb8047170606f4567832f04d62eec41e8b5116260f4c0ca835d00c20f2c1ed82a901a2076a0dec08713ee011c35b804f008e2e0c5a8826d002d06ee3148448810f0a1c1e0804e808f06ec5a88087159e011c4fb8bb700da595c8c281bc8377011c4fb81bb050f15a45db41bb810e2b3c31586ff0eb206ec1f38b128377021c567923905520b4c0364087810e583c5e64087808e27dc2b3825d0d3e19ec0078b51050e45bc0dd95a0808f013c1f48b51276e2f344a1822b16262edc2b28087008e2b3a043c34f07ae0aec7e486332c1a095404393a303550fb6a6b904723b10fa603683eb07d243da1f5c265009d0fa69db8bcd050e1dac4eb86a887cf0a3400b43c1a3ae) (q (ReplayFast.packedGroup 6 0x30cb3e421587a2546473c41f180121af481f85bb267e406418741e98392572c50d8a2b145a288c51285bf0ac20f8493241c9a9ca28cc53095c114c5071e6a8849b001106de19089b728322b5a05ec43b2a4102265c280bd036e2e4c0e3907b0111071e0db8b930012071c5ca8009089e02f435e85690ac2279c005906d09f2548c09a855b23c2072493c8ab8838f2e542278627226e066c40192e90ff22ae43dc827e836f15945ca91d714b502f65cc81b7170a2e640e3814503d2204c3ef88110f52202c3da87e500122e5424180bd172507a687f8b98838f2e6493781c7172a243c3fb90751571071e5cc81b7972a43fc40587630fca2e140cf862d04aa173a044ca5b172a099419081b701122e620dbc6bd06422e540db81350a0e13c44448fcf15f906de5ca82650c4e2e5445a8320835f20ecace815a83472bdc8dc959c8327389c6f085411c4504ee02d850c817b249472a82232a9e4fec975911b2556199c84b80592ca6075431090790b6a0b049b24087810e064c5ca808703262c0c33b8009017a2e8c295868d1012069c0a28773001612345a38b40817b021c0c9800903462afc58181a7034a19dc48e90ff21c22464404826904b604d43dd906d172a002c05e85290a3e148409d845d049e1c0a0d1c08703262c0c88d81a68327021c2e480870012064c0d38b21034e274429485a7101a104c58c4193810e00241ec81a30d26202c40487630eee3f4c3dd81931642034457986b7001641bcab889bd1661068e88d82de832719c41ec868f1016202440a8fd30f260f8c92082070346101c19681af20ca0fec2b585790c6a064c00541af9db62d820d1d0e126321b5a0c3c9d1165a16a459040c18d8232ac2864087896a150c004960f010e067c12a80c10a5604de8708b2c8183067c12a85432a221a4c405839d0e01021eb0785430d160514836858b162e13943058fb68017021c09b8b9d030e112c043813703462e7c00580090b86189c52e826516b22e1cae38cc7167a5b8c06041a3810e002c004813705962e42043c065010d002e09b8087001606bc0d1907b00ca06dc5cf41a3810e01940e381af026e2e445cd85730cf6189c043813714ba1f9c5cf81a30c6a41020e3c1af026e021c03283ab17222e6c6568a5d0ae61f9c5cf41af826e021c0328b9c830f553c005413783d2021c09b818707c6002c31381af1d02071a0d7c137035e061a0f4c087026e061c35e81af835e22348b041af83d2061c20181ae83d3002c0edc3d9124a4c142ef41c787c60d3c0d2859728ae03142b594d527ea4cb49c7889506f203e43ca909f2db106dea2b856b229d061e04381b7026e002c1d581c7010e0eac7e880870016162c5448a7f22c2061c7af8a8d0a4a32b400441c784f60ce41ca878b081a05140398b4a836f04dc0de8a3a830f574486d4137826e002c04381b1030d06ce2728fd48363249433586bd27f6088c6e29457289253620c3cb17030d06be060938e830f58a45454137826e2ca209cc3df0b0904de09c813682830ce4780413795164f3c1c58339026e2b747f882a507b648645b34137827218ac0058a8b04be4c8c5b383d306ba4f3c09b41399fa2021a09bc25f0666205a08cd0ff102a1e4c4048fd310161ddcb3e904f242641dc88b961303d60c4407c84c90e95021e04380110232021c00586331fde1b0c88d800a8233021c0058509299a177c07dcfbf12d502267f290fe810f021c2a180892c1e2a2c043867115ba07a45144089810e43fc40593cf07161c02043cc05062e002c07d8b2b010e55146028089174254fc90e8a8e81131b0411480890b6e452482640fb810e08ac043897d0016004402385df0bc654242d2408796d22f7c602862d010e00242279281151d021e043800b08a625f4284896a810f5514005808720120022043cc0515be09ac5b48bdf0c5a113c3c040178c6a18dc0e3400b8016005c0f8400b80163f4404389cd14762c548eb8b28818b0f8c3b087631fa61e2c938944e810f03ec1f180c5010e57342034087818a03ec043867d07c60d3c00586bd06720cec08c8c95292a513c31e856b0b6e081c41284090eca1e34161877103de498a08cc0fb07c620b441a87630f264c1c20481b3135103ee0d7800b002e2e847e88aff069e03ec004907b173e2e740c38a5c81f706bc5ce81af14ba002c00b8ba11fa22bfc1c18b86818b07a400b800b018a1af407d40c5818a189491d40c5835e03143138b9c818b031400b80fb8c522f7a062c00b0b2e3f443138a0d16522d9c1ee8beb0d0603140a08c030d0a45c4a538644818b002c7e88b2907ba0eec54540178b0e28340cf92d517b6095420e400182320002005c0c5002e06bc0058b3d13d2003c5c840178016031400b89db1406076ca7b401781f6083400b862916a609c45f54017841a159c00b96ed0f16229452640fb841a159c313801723ae2932062c1af00160dd45cd8a0b22e206ec5ec400b818a06dc0058a89035e2e6c5fe948d2439002e0d88567036e06bc0058a5d23ae2e72005c34f0cfa159c0d7820d07c653b400590012a1a021c6ab843d104a1d9409c81370f1a1e3c3c486250c4e15d42bb8067046a09543b88fd324c6525418c863f0c960a2414180ed053a03ec04c8add07a20bfc18082b3069106de0d880c5035e2bfc5938a3b114a1e2c13d8b288363) (ReplayFast.packedGroup 6 0x3ee35b82bb008e4b646d0914113a903ae11585c8816f076c07580b703b22c8205bc0eb016e0b0c31981db2066067c12a80fb0a4e04da066c0f9019903ee0ed80eb0d26202c3b1819f04aa0b0c31980b7206653540c340eb816e0b0c31981db21fe08ac405903325a102de87f880b0ec6076c07580fb016e2d0207dd0ff03b601b4a5080fb134a2d5c9a193e681f743fc405876305860b1403081db10ce277c87b8257023102de05b90f681d703ac161921907b60f4415d90ff102a1e4c0ed806d0c660fec31a92e5229a0cb42038cb5174d03ae0ed81a7033e4e4c12a8384811b4d3c802808c810f021c5b840c7866a0ce45604087a3362d5a036c2c3010e05dc323806d0b860f4415d80c7287e076c9c591c500c22ce4936822501d6069c58c939327cd03ae8e285c3167249b411282bb02ee4cbc1e8863301d64b648a6920700ae09144b182a5081e179c63e40eb87a20d044aa893f03320f22063c24904e1021e036808707aa18cc1248ff7018e18cc1ea8ff704aa076c0758573026d03ae12a81db21c22c82063c1db00da4e2c06393d30d1e204c3ef80eb07ca2c6489d8b2081d7076c5ab913b16c1031e03681db184e4f4a043c1db00da2ab4063800b010e4b740d38b19164218a4a574087818e076c036850902762ab407581db0a12471431980870b86186c7fe86010cc603ea09dc5c31f820a4432380e0818f01b40ed8aad018e03ae31a83fa818f01b42e180e100c218cc8e282b50566186c255813b0cc619bc0ed8aad0d161a3c40588150ec61e4c06386b10d8608640c780eb2e7e04d4a59413b8b8601b40708fc103b6021c2fc83470c01031e831816280db0b0c063813b06ba47141b0834d21fe202c3bb8763101a170c134800b05960dac1b68255026a09240cf83d904e258fc15482b501560ef4497818300da0522165c1db16ae4774b504149a38a052431985c31256439c2544269818e04ec8e2863306c20d7c1a6866b21fe202c3b1903306d609540cf927b031e0edc1ec836b06da095409a846e818f0b0c09d836106be19ac34482690492031c883827684d304ec1ae90ff101609a42e683a284d304ec1af866b03b61a2ca88826906f60b0a09dc13b05871a2c25a801084ff19b4997815d054a59a209dd1c50b861a2433684fd239a13ec13f8509006a067c4c6813a85670b8c1ec819e854b0f440ae82bb19dd0a16647800885070e6497d406183b60a1451f8061033e09541418a790aca0a36a6a918320410a16146822b05090a360ed867100c226b41418a790aca0a1453081a7041a28fc92b924109ba2872030c28d050a0f4c14181db14f2159434988130fbe0a94005819523ee20a42d1806107b6081c53083c903ae0b941244061854a002c146869310123f4c14281db1052513c1ed8061147d0a96146869310261f7c0ed8a79050615bcac1428d8506076c1a9428583b6294487f880b0ec643dc12a88091fa60a0c1248a830bc22982141c28303b6067c9cf825523062272141d0ff10161ddc3b1880d03b61a2c1418a6100220f6453c8b0b0016034435b8a5085074edc0ed8a9084ff13e427d86670c6613ac2ef42718c660be414282fe84d313d412441db8c4e076c0cf82552aa1096e94a857e83b7076c2e5424fa4d6002a0a4c0d30291092e2aa800a845315ac29e8227a486002a0ddc44b2d424a24005418596620d0c5d341638b0e069c58140ff87b622e455640a5844e06140dd8ba9045202945b9816316660f941eb8edb105a45940dd8185175203fca2341858496285c0528b73030a002c65d8bf8830b285c0c28ae72512112c99a8be6830b089c0dd8ba9221602945b9835113260f5447183a72a3e2ccc8a283e5026a41141b681850ec22d1c005424b83762ea4113862520664a12113cc09044e029413f8b72844f30245fc80a516e6003c13841ff826a0a0a052c0a503fe4a12052c227014a002a113c227142e158c0ff8ae703762ea4115824f1665089e0dd8ba904562ccc0ff8ae701fe4a149db953b049d07fe5fc81bb175208ac599834f014a583c0058633057619ec604953b03fe18d430f84a31e1616f438441ff89e64554958882d03061f2412594aa8377100c008947104d2096c0dd800b03fe285c2b1822683ff07fc143c403002109a60dd840316e62d0c1a88bf9288e19ec66186b9065a20b441a87630eee45c487b963b142e095415482c715ce0f648a140a584d2285c5f38287181241b4944844b132636bc052933509460574573428989f2156c1da8940850f06ec5d483cf04d2285c4c994712a2a238c1d38b3310d22f9a134c0ff03762ea207fd3b701fe2f9ca38822104d22dcc0ca842884d3583c1348c0881ff0f5c4c984f9050e2dcc0ca92672b362cec07f428784fe30220b1cba92c1e4a345d48ae700162f9c2b0822b16e6058c54c4283a08a43ec0c187610dba155a13fd28517ce159449692fe84f7157c2b788271036195c3e38fdc84e3285c0ffc145132607fa134c56509f2097628381351c7908960ca82bb0d6e45641128559127d093e1468a9883772a641278403002206ec12dc3db07c6486459941bb84b6285c831879303762f9a12dc4030d6d093e2018b731686093c2018b4320c5093e3c587890eee3f4cb1181ab0b8613e45a38b330d1247341a68bf9077219ec0c1925b0d71089ea578bf88187))))) (q (q (q (ReplayFast.packedGroup 6 0xd7492e82bb07a2546431980db022a04c4094825b07424e9208ac35d24ba0aec1e89519297218cc06d8855041e4e9408a825a803718cc06d812f042a00c400d802f0c66036c94e421586ba0aec90c83870c6609fc42a8057042904be00b82bb0c66036c1e882df0cd20d94310812f07920b9c1a380d3014e507c15e892685cf0d8c33584f50bc504be15d82df0cd203849979601232604bc1a3912125b10b7e15d863307a20e5c45c972d01aa57f494c40fbab3a03ea068c5d50fd61fb43dc876b05be1084a4e80d085bf527413841a380da38f40d142c183e6507a0d6cd231c0606b46b74153a9ca546c0ad81530f0d0a9664b8541193507460e88e0c812b3444609831701290a1ea04910900690a0e17382de84f720ec6f4853f1cd50886272860b1d29074618b8c36837f18a40d240ab8292069413292fe804300841e98017045602aa0cac097001502ee05d85b6832300d41608e590c42009626b8024817751248f84047802e011c11583d3015748dc11081452d2607549478178808f005c0df8017050d0086008801787a6005c9db8021015606340c881d1016e065405d83f3008e4b6488783492546228c2009416817718cc01095fd216602ea0e8c017276e02ac1e982bb078a5ae433584f5032b18cc01081d10bc502ae492866b002e4edc01083d3206a0adc1df80ab1199005e00b819507a60aeca55927b0792025c16386f30d85005e1ba80a50c4e09ec1e986330576497406d83c9002e19a41ae83db0dee15f4141427b84f607640c1827b014a0dd417282a50fce4ac44de81aa84f7157c0c1830f04f6032431a839e84f70c3c0c183db04f50e7eaed881a817702ec4514395872a3d4a141c2830002069a1ced0c51979063e07380d701ba316a0a6c30f276e01b40a6409d813a0c44ace409d831e0274138439983320db2079c0f31ad1030689481352216141c0608418872b3d642a08e02871b0194838438b930a05e210ec507043a5ca4988817884cb09940524385810e141a0fcc1f90b190e0e265802486f3133c2c643758abe1584122419b833609a21b5c087049501f623c807c80f311e403c407f88f201fa165c47905950b0e23c82c2856711e4159432788f2118a004c45d00110c6623e8008862f11fc00442ff89020022171c47b00110b4e2928008859b14e483f400b8ab6002a164c55d00150b1e255800a857b12b400542898a9e002a0cac195001502a603480a883634a340d8404f8c66013a023c091008d04be8e2812e829f053c32a414b892e052a124c63301b5089621b842483ff157c7d341db8b324c0a0a7c327029d06ee10683ac829b3e2c0d540eb83b215940a440bf85fe02fc0368565276e076205fc319017e0ccc17f822b02c643dc82380a503761e02036c31725ea13e41bc806d218a03ac1b5917281d70c5c27c850706f201b4344831725ea12fa036c06d0ad2095c33d831709f209c4075837507ca07fc83640eb80da15a40a4806d0ad209c41a7831705c641b409a836d0ec21d8c7e9878b01d62fb412440eba0da04fc27c911f25124bd436083cf221608bc8948c93051215ac83283db084e4e0408788d108aa0af465e406d84320c5c27c82e30d4e089403680d101d6061c052806127ea174c3b3960f03761fa498e81da80db01b41ba80a5044a086418b84f90d4e01845ac85d3037501b618b84f906f21a242e1806c81d70d3c07582d3062e13e41718597029a1d8c984836c829b0f8c3c5814d0811025616480951a1a0b1c68b4095812a0b321bcc1ab014a0c5c27c850508960ac21bac1a50ad206121b5c4ff29750d867c185151b8d0d7e04483e314710d6e2388dd10a263e92093c127001102fe19980be83330d441a781988593397467d82c91cd10d4e8228374868f532c02a434381f6058c763813680c30184b7440a580c202920d1c0610345005e0308016817f018405f434180c22d8a19fc061097506ae03081aa86670184498432f80c20e3218cc0611dc10c5e0308a7486230184942430f80c251c217fc06114c90be603091f485cf018497b42e580c254d2171c06114290b7e030895885a7018443842cb80c214b2161c0610a650ace0308536854f018429842a580c22fd2151c06116890a0e0308ba484e3018458e426980c22b5212bc06117ad09260308b8e848b01845f1422580c226c210cc0611401076e03089c083b3018454a41cb80c22b8a0dfc0611585069e0308b2e834b01845ad419f80c22ad20ccc06115ed063e0308aaa830f01844f7418580c227820b1c06114a905260308a7c826f0184543411980c228ba07dc061148503ae0308a0881a301844e940b787865292043c4f9001501b61ae866c80c343fc40587630eee021c07d800b01d601b403081db016e2dc48ee8b41067206fa05bc0b705860f6403681db21ee034412a8ba72786523c0df856b065a211207dc06d21fe20247e9880d01d6076c1658b0b17ca588c5c54087a1fe204436c80eb00da076c141808681d70b0c15d8633016e069403680610d16181406d822521fe20443a380eb1f9203ec05d85a481f7095415d82c5065a0cfc17582a3054e1f742088d271de503ae345806d03b643fc4048fd3102a181431980eb016e0f4c0e58061075e0614990863716063da46d0882a81d702dc1e9806d04565c2408c80fb01d50466345822b0b8d) (ReplayFast.packedGroup 6 0x13dc01a823304860904776802d008a31dc02d80490dbe01fc8d780f71a460bac78040498e924c5a022c065001e02346a992091672015c01a8241005a019c1218eed046609cc27b82c51eae380c24a848f1e823d24217805f008a084413c874d0f3e0aac3a78f371eb20fe4b468fd103410116701805f061a0b147ab80450092348c6b782eb02ca05bc7808dbb1c6e03e428a870f02660afc79b8f59098e35dc7ae405f8236045c6dd81651add016e03282c5011a380c63b95311e02448417591231a463cdc0778039055644fc03c4057811a3d5c701808100be015c02d8c771e82348c0d68d6f01de13ba055d497001d0236007806503b21a1435086ab0d5a07c49a7808d29c6003c03281d903e21a1435086ab0d5a023473d946f1eae0d14a8d80ab1e010236046827283e3019400781d90d0a1a8480b8f5718ee0bfc18b8f411e9247f40089199044a40741ca80e7283e24940a2966306ae59b20f4c4db0c9107663038f5a839705c402a400b810e0b1c00541bf924e0adc9ba41bb801e021c2828455231e0dbc7dd836a802346d400841b99d36314418b8e8c832b003c16983810ada393c1c68fb0825f159410681bb03fe04bc2b58195044d06ae84291a280c3018465e41a7801e1af42d9853506d506967d58fb9062e329a0d1d46f001d067e286850502e20154043419b80ca003c342946f202607c485f817106ae141a0cccb31147e18dc9d483390721065609a88ae832748c450241878cf219ec1904185807e01ea032c065001d06061528c3682ef3e342a08e0a82c70a5c14a80e5005e05820aec02d08364e54289935e82af0c840a4cb1f03722a0209cc515064104de09b813919060bfc7ba413985c60c6464341379ede320418b8f6a8253492c0fc41198112269c9538a82822b08fcb9940fb868a39cc1918e9c81d7003c1398065068a53ec483807127e60d647358cf90a36310a068c27301f6034407540fb801e09cc0328345146e071c20a8379131e03b408a80fb1cde39a47338e710b3a0cba07dc00f04e601941a293f300e203ea08ace1f1c3a37846c58e212756389a060c17128820302075c19306f23892068c0d1001e09cc032834509160de407593f301f6055c0b3807081f7003c03281e9080a0722075ce6b1abe39bc67c8e691886146c0b38c2a81a3003c0328273068a39b4007945500ca1ffc3eb40c1801e0194925943b2b7e071a05fc2d928be2a42055c2d327e502964d68a61152253b451f409d82e6049a04cc193086a3eb474c85411bdd025e7cf8fb1062e326a036c00f0d3a1a140934055801e1af4809931f017500860498194802f021c4924011a03a0daa007c00f004200441bd80168043005c0108011028a553c111892526d64fbc0fd936502f23fec2da4017801e004400b806d014a0c3c02a8097025245c43544097801e005c03682f9030a18cc09c4055801e005c187806d0112061c1518cbb010e0972023c50f00a50046008800f801e0304023808700aa1d04312822b0c66008403680a50666141422580d10155015602a800f01820264188806d067d011e007960f012e0274023806d0436046204ec097001e067c06090fb208e2c2c13440978132003c060806d012e08ac188833e812f01b404b800f01820c4410c827101f6027444f4099a76e003a04bc00f018218c42b080971e3a03ea04bc00f0d8208bc1f880ba80ab583c007c00f061e025c1ba8055014a475c10a4097810e249404b808700aa003c036809907aa066418786a90ed618cc1248cc9197a0e1415c813506d251e204cc31100aa003c1c281350345025e04c80bf0622025a04cc055001e02fc04c8115026e060c0758257048a09c4879911322cd03ae02a8115001e15940d381cb07ca439412f80ea826f021caa083d72b2504561aa85650349026600780bf0622021caa0844b00aa06ac9998099246d02fe05f806d010e55040a48633022a425c91b4115810e096a05fc055001e02fc08a81bf0c52095c13882d329e102fe02a800f010e1aa43b593090731015605f81490b8605740bb86350492008402a800f164a0c3c010806d2b42420c17283db010e0af445c9509124d02fe1888021012f01b405287010ff2066c04b80aba3ae046204bc42d017e39f2007c22b012e0524007806d05060dd404390c509ea03ac13282211f7e15fc2e184550301003e35786250156086c09b81d902c6083c2b98e3d001e04d4105421ba3ae02920c0c2bd0435018627d88cd194a2682007c0a504ca01840078136812f05240c08087012e096e1b596bd0dd9025e0a483a70302096c0438097073a182c7ad425b810e431496d836b123e089a0c0c3a7061e0524172838106ea096c27284150e3e02ac06d85c304fe186c87389510106040c0c0839d0a0655ea13fc4e5032e28dc1c1849909f62b4a12dc2e507023d62127c0871b36093a007c1d9001e058a10ac34303b106ae12b824504e23b1c0d2414d89f614120a4c1ab014a052403686271f1505260a68021035602942df814927fe09943f387ed12ce0d020a4c1ab026e07644898148841f4bfc0b141a181ca417a005c1a1001504c627d88cd03221abc1da412f83fe0e12094d1d702c504563148244814f453412093be803715e419040178036178c12a80a5002e01b418787fe8037005c00d80a7068d006e00b812f0036)) (q (ReplayFast.packedGroup 6 0xc1402d8085a28e01fa02dc00f00025adc90f82431d420c1413982c51da6091c9048b391aa603dc196806300e63b5c34c869b0c06526c092824f05e61be47658a371a0a0dbc23b803f1da212c423984bd00be15ec39c4043801e03dc001805b05423a5472b860325ce397c1828085006611540214085801e180c00086990112447c282884920fa02142438373071218240918d991d2e43246f64089801e000403986f907560eca02dc0f70006016c040808d09f60222046c00f0002059c30186990a0a21242438e571da63b346d1803d0a2a017a044c00f0102180c000869b00e6021c37c811d06de0ecc76a8ed90c6e006a042d07d039d020600783ab0001016e00780730002128424f83ab00ca000c28184550002016c1d9916b23765ccc5778ed51db21acc761405b801e461c342907b231e1aac3569183027e051414389ab035d010e007807300020a8474a8e570d32180c1499429038e03a4adf401f807a08d47cc842304dd000e6bf800f003e14342838d7b0002121c6ba83ab000614542888d4d262235f2001c00f00ca007c28386630cce19ac28684570c06010c00180010756016c6b48495184a1a6c6bd82c30f861b949f9815f05e6358202dc091259650ac1a582528087010c6ad801f0a1a125461280ef0072121c6ba8d7b000205ac03c8d4d0dca14543e182c28087003c00f850d092a30940778039090e35d42838d7b000201e437287c305660b0c2ce85151afa35341d59310803f003c0008d7f0d3635ec00f80431aea0c5c6129527269e400c0b68d5b0006034c06b8d4d0a2a0e1428385bb085613f42c6941f1afa35542ce833c8087007c842800f00ca35fc00f8043184a000434d85f11ace0e148cc91b5228235f42d98d69053e15e42b78a808087400c06b9198803f003c0008d7f1af635cc1718d7505fe30941678d6700b635a4183934f000603cc0338699003e05d4042816d1ab603546a681e10086110421f8d79183e02046c085e903d1020691284c30dd648349c282c52ac23582021cd7b1ae60bfc612808501ae0b8c8188d74803f016c6b48d7f1af635cc17f8c25269e000c1718d75059e359c00f80511ac2107c021405b80ca35cc6bf8d7b05fe30941718d75100e007c8a09030809701940e2404980ca022200ac001053a05cc64e4001801e0194000808d1eb6180c0258e7b009200547ae8da10c663c0414d805b00590126032804b1cf60d140a094e4802b02347ad804b1cf60004061863504ce09641308015012618cc97280cd005a019c024809b1dda18740408495091e4c5c42a8f411e921d34089842f04210336007808d1eb6180c14a9665052602ac0d0964681870004066800f00ca3d740468f5b0c06012c73d8015030618dc5d3825f06722b9478080c322822dc42f18f0b019219a408040cd801e0194000808d1eb6180c0258e7b1b423c0414d87d7005a18cc02dc6091b060116126828a8003003c032808d1eae3d6c30180010156011454b8a9114c218dc33c96f50ffa1f545154045801e023400080ab1eb6180c313804505623e2c225954f1355011603281871142298c549832114f615cc2b2881f210204bc82e90dd0c7a0332000c00f011a3d5c7ad8603002a4a3c6dd807d000251bc33180450a2a03847a4404580ca061c044832115060f8c31b89868003003c032808d1eb6180c7ab8015251e36ec03e804b1cf601143ea862700b63d2428a808915021664000405b801e023400a928f1eb6180c7ab8dbb00fa016c350866301c3121c282407d947e28e452085130a2a177202dc00f00ca1ab43558f57011a3d6c301804b1cf60054022805b28a649f40fe95fd277d012e007808d195a012a02fc079255a0b0a025c00f011a2ce49048015009607ec9478cc10d0e017c7ac91bb0702129c14491a480bf01940468f571eb62ce402f85111e92121c24784771e8231dc07484bd228200fc96f8f01005a160c16b405f801e0054025928f03f64824660827304aa060c190805f1e02003c03280890d0e0ce43ea946312b60d74525405f80ca2ce46d092e322823d7401684770751012e025942704e600547ab841704ee090c123805f1eb242943198ec880bf3bb40168dbb058a07bc28980e10c664c5c03a874d065642f4a2981548097003c3438417234a09dc1208f9c802b00547ad404580ca5394a8d8a1d03b500560078065011a32b470180451cf600541a294e51e0251cc31383372a66453c1148f8a802b003c0328045011a32b400a8eed25ce00b402482b500963d741928617250e0aec81e83951e6e0b24b1e91348097003c0328eed056a0234a668cad0c6e0aec5318a5307be216479b813505ea40f4b1891db02f501260328e7b0536026c7878f00802b019416280451cf602347018237002a012401680670536026c7808495091e505402f8f411e920c74025842f1e6e08443a682aa8093003c0328045011a3d5c656863300b61ab41e886a10cc61a1c0a7829502c60a5c79b80331b7603a42f7847726a5005600782a9058a01140468cad002a00b402486a10d561ab402dc065066101260078065011a32b433186650d0e053c81a91351e6d005604680451cf608dc7ab8e0300ce012436f873500ae31dc24a848f00be3d047a4804b085e09bc426801526f6453a02bc03d00f901160468d531672482413982c500ae) (q (ReplayFast.packedGroup 6 0x389421a8317236a3a1a05ec0030a0600541698049000205540028171008605cc0bb8189062e0a8405e8f190be20a620c4cc3f18d60a6c2028c592d8e32120bbc0030a0600541698049028a00040aa800502e2059c0218173065a4d8c05e8c31187e316410689cb260e0ddc8d440bd862e0a747158ecd0b3a089476a40a5800200540018173003601b40aa8005008632640528f8f0a06526c74882a1053a3c949b18ed2814b0054000800302e6006c036800508960202002c0150002000c0b98171003601b40b3800500060514000804302e2086c052862700060054000817302e2086c00d806d028a05544d595f10179007e00a8001000605cc35580078c0e01b2002c00102e6071c30385d70bd217c40038c8d1c863e546e58ecb03c203d418a863d040a00141684007800205cc00f8177187e316464f81e1062a18f40c482052d7603c46358c1b0186001c16287f318c106261198235243e312a0bbc2ff007e39247698fb503c203d418a863d05a1022600a8001000605cc00d806d010300040aa8173038e051428281ab203a19ac04385f108860e04073827f275a0e6c0bb82ff0301007e61882ff1bad006e00a8003000205b40a78001008605cc0a3813f013a32747d9831705fe3e847c98437233255a428180dd01d24a444854015800600040b9801f0006005400d8c30802b007c64c801500060004044818901020b0c64d827d02e230fa161c03d01de3272040c0030002127c37c815501de41f404082948313022464c800118b20b5c61f8043028a06241bb8c8504fa012c64d427d8a26167454040899932083c122856b23065ad4190851504f9005600f800301120b3c00a82d7043509f6648803d89b20b6200ac01b18620b5c00a8c3e8037059c00040159932316400082c3002a3eec16c84d919360dac00d85130b3a09f40218b1e802b316400080ef039e005435586ad007a312a16cc47722d60532161cc991922127c28a80ef05860c843df827d216a5cda16bc17100010b3e00182c982e60002044c001000605cc044417782ee3e42044c003003e000464e815501de0204044406580ca4d52094c065025104660328118858f019455e40fb80ca03ea052c0650149054e0328152857f01941af42bd80ca39e20e4c06506a506c603281c8818f019406340ff80ca03fa007c1b1001d0ade032845e8563402c00742ab80ca40f2154c06527e502de03280b6854b0dbc00742a380ca17ca0c4c06503110a4e0328544851b0194afe415180ca0542145c06527210a26007806506ad0a1e44c800e850701943eb428180ca164213fc065228109e6032913484e30194890426f9b62003a135c2db001d09a6032948484cf01946ac426580ca436212fc06515dd09760328b0084b701942f7425980ca51fa12bc06515d9094e032924a849f01947ec406b80ca01aa037c06f001d091e03289c2848b40fc0074241997e003a11fccc1001d08de0328aac8463019454f422f80ca2a72115c065282908a603294e4844701946d04221a086003a10dd013001d086603282f4842b0194a51421180ca5802107d07b001d082ea17800e83ff019494541fd80ca544a0fcd0d7001d07c6a5a800e83df0194a2c41eda932003a0f4d457001d076e03291d483b301948ef41cfa31e003a0e2d037001d06b680b800e82f71a94007416f8d3a003a0b6c69b001d057e35e800e82ab1a64007414f8d2e003a0a0c695001d04be343800e824b1a14007412380ca28ca08ec06514c1046e0328b88822f01941fc411380ca08c2080c065174503e603283f681e701941ff40ef8c06003a070c065160903360328b02818701941a2409b80ca297a048c06514c50236351800e80e71a84007403d801e487c59c8d53048e128435886970249007e032800f003e00f403980030002128424f805d086e023435586ad0d2e0d140a2813f0a06526c143408d801e01948a0901a80b701942e8401f807a007c79440438756003a01ec00f003e000c00080430756003c30180010d361a640b38171012238ac07a803d2936023201ec0651d520d1401e82ed05d21ac201ec0650cd63aa41a280f52282016c01e80790dbe1d24061809b222204042f140c385c20b74358409b9d860b14750823726250246007860300021a64031942b2d6e4b9c3a188490caa0a5c7368dad1c5e3cac181803d03da01e436f8213244a132479184451e4d02261d986f91091016e72b942b1cd9015e032834504e639b2021c043053a007cb0b90df00ca015c9e1865280af003c32886350c063f1c1b887630f16418c1ed863715ca2eec0648b708087003c301801f008617fc3fc86530ca2189c31b8a968087010c39b86e100ad010e032800f046a00f400f804304de2984162862b068a562c8ae8f25040e167c809951a8087003c313801f0ca61fe43b187fb0002180c34d869900e64cc41b6804308960d3428292a9010e15842af8a768087189c93b401f80ca003c021829f01ee000c000805b00fe0eac0b381710dca404c3e1801f1d22366471282b327b610d40e28e84803f003c021829f0002000c1d5814502e2404c4d580f700fe1b7c85386e10e6e019414f80a504d6007a02dc00f0002000c90f823304aa010c14f830701ee01fc0b881450dbe404c4d590a7051a0a02021c0f70006010c90f96b704e608cc12182c51d42) (ReplayFast.packedGroup 6 0x50676e811704ae3cda086c037092a581403940378172181c0e28114804f009c01b8fc1021a0504092807308ea4efa0a0c037052a360c9724037804e00dc086c27104fe446201bc037025e01cc35686ab014d00de097808d01560432013c037025e02ac039808d0d561ab4013810d82824b9a013c26705fa09c413f8027000100de7e08465024a01cc35586ad006e029a084c1f7040205fa04fc091152e027c51640ed84fe052a05cc125035a03bc039815f022902de0b2850c813700b405c80770bb64dfa03cc4e50236099496d8103007251ec21985db094601e4288832080f3045408d92db082a3c14a3b8f6700ea00b40348f6501ee125c63d4075a5ce026a034c5db1eca0c9c24b84910f4e31ec7a186e9053e061201cc10300d2045408d81890372000496d84150e3e3d5403a898f220a51ec18580ed021204346928c7b031600e403c86df0e92084c16a81e103be3cec6df80b7042a03cc1c98ef10762456c01640759ece3d5430786130c2e01d20c5c0451c7238d40d084d52806062c2c98de31c62080c1358d8d052e145440e802c83733c1496d80008313040c08a811b008a144419080a900021054a3b86371e1102a608a811b0206011428883210552000408d841528ee062401688c7060e176c24b849118fe02e47a280f7230602a47404189a5ce0a5c96f812f277e01ca081c11502363bf400092db082a1c7c7a694771ea251ec18581031e8e44144c78d1f01da0424086947d18ea38cc01c81e50311040e7a792db1e9a046c081841528ee3d44185947b092e1244a3e8c751e7e03dc2bb81b8823703bc0d6410382361054a3b8f5106163d3c260871f092e1244a3e8c751e7e03dc2588d1f020606e40f281eb1c6637fc0e18112837300fc0c4c2130dbe01e208dca770672046a0a5c107200a4d3c1454045808a06b40a0c0ef022b13940004045808a3d7c96d8f568137187c31186ab0cc201ca022c04504ca0002022c04501360c840a0856b0296045463c90872cb9045604d832102964b9c0a08f03018e4d4417b93bf009a04540bd414b8282599c90080511ec204568088f56808b026c190814104465dc478181b9008a0454b338f61092e00020a0c573152501166c180452c950456b33916d2401026e0c482231e0606e404d8f4b01b70454960409b9ec206240ce82230136599c0a580008137036c7b0818904463c0c0ce802d0bb207c404d81d5057e0a8c95c8f388137145c2b98a3d01361fc44178c9481b73d840c482231e0606740dc81d10282036c0ec81f1855215cc16341d986e600b4162908f1dde0c940ebc4d10001036e06d819d0446599c9008051178609dc8d2827310aa0ae4a2d963c83a301cc097818904463c0c0dc81d1055248ec0eac11704b63ce20dac049036a15bc1f1815683a304bc2b5851d0af236f49478226837315ac35586330c1e01cc15486630af2092a0ced2e70e861824194812f049a01d43558072831318dc7b14177852a0a5c01991e882a7080c11f411182be16da087c1a1250d04160a282528203025404b857904b503e6adc91f309da132c125401f822e007a05fc1d1062e15047cd4095990a3dcc18b8f7c805700cc015801d061102267be8f7305c63db2040c2791e6d007e1be823104b60d6c76f4007a32e001c08482c90a19006e04480bf003e31b2003c01b000e00cc8cb8284803f0c6478d401b8c0e001e019801d08b2049400d86ab00e6001c0e3819f09c9006e00f828f003a00cc015892f050e007c147801b0206043c10c89d925b209ca00dc01f051e0074019802b125e00bc4ca81250036035c81881c70cda140c8d58286803f035c01990310102006c069801f0a060e2a00fc0810036035c06980d5005e071c0878103003e143c35683d907a2067407c8137010e096c12380bb23e215e46a382d304b9007e0e38103021e020400f80d5042204dc0808279046e08bc130809504e653ec483831705c6311a04acfc1287e0252080c2110cd600ac017801d132a03540198273020207c47e08259079a5ae435692032d3a1392080c5eb13b102fe17182ff18d102266338f15062e3c5a040c02b005e00744ca81250036035c06980d5006641f43368251203e249c818816103f2471c0bc81350102076400140818422020484b853502210206149813700e209e202ec229280233c40ad401f805600bc00e8995024a00cc99480d70066007c8188438803f04940b786ad0d56007c0af802b005e00744ca80d701aa00cc818956b11963f0415e808702a606e200fc66b024a05bc35686ab005600bc00e89950036035c06980d50066007c818956b0bee10e47e091c704b24f5a00fc66b02de1ab406b81d503ae040c9e39031038d006e01980d7206204340829197038d00562818288800f035cbb340059e4a0c5c78c40038002000c0b8821b000a000c000801502e6006c036815501020224225805d000e189400f850323fa02f4124890b069a05141b687670fd208eca8880bf0201001e001808900ba0204000801502e6006c0368155000a010c003850323fa526c05e82492476242c1b3811704ba41f47618c85053a3a1205ed51b058e015a003c0150002000c0b9801b000d029608b825d01c6055a044c0890009020605280150002000c0b9801b00da0014040800102aa000c0b8801502e6140ca4d80bd1896)))) (q (q (ReplayFast.packedGroup 6 0x26142c680a32062014c14881790302025c07582890ada02fc08c81b6800b00042cb84e5000604d4286801300865c6c0028985022605e2002c0010026165c2728003026a008c28384fb0a1a4cac1c2804301ce40c40028179040e04a41448195036a025a002c4e5000604d428384fb01ce40c41c2850d0146030c1018181012e07c400240238002141c27e850d070a010c94782c1275a047c0bc4013aa9e0514014801307a6416a009c0010052165c0118925010e0e040a2954f008608bc08b802b005a087c0a2954f124a4b8405882890d5a004c158402d8002553c49280870b2e0e040148043004608bc08b8145005605ac103855f01c6012415496d305f500ae7ea8ddf03a500a60008597004624940438381028a553c021928f005208bc08b9689042e05e47fd8fd4805300040498597124a021c1c084fb0cce0514aa7804307a60634014802b0612014c030805923de1394144856f0356025a014c25f01e643d41958e44804700043158925010e157c33584f1028a553c2cb804301860e040148337005a008c2b795af2a0a060c1ed88bd04b5008e2af856d1e5a56bc169955d0306115c10380231e4d00b619b862b0abe15bc9c795af1472492495b81832a2e28c2014c0010b2e249404383810c56010c06180490ada00a419a812307da0472014c273045239c200bc6ad0d563f04053831b21120af2000c001006e005c0af81c500e61244b024017806e00ec05c8017033a00042488505010e13ec1c18074802f005c01b803b04e6000424884970916011401480b9005a3114020804b0a0a021c20a803900f214eca3b8f66809728747c5809e8083000401b849703425c0c8f988dd2c8900ee02280b9000205ec04686ad0cca04bc01d804f08b614440288f65099e012c8f9810f22a2080c02040518076011402785110a2a023409780b9052e058c0d08dbe809f00a408180b90002013626682d8807700a400b82a91e0d00a600b80c2804f031c51683370121005e02681d7002e15ac014804d04fe02ac0228027005a00ec01c80a909463c2403c84de80770134014803b08d2046c09780730d56009c869818f05760aac0964017809a005c2668000802f00a4097803b00e61aac35682670156013c7b3838100c2005c043801d2211013e01480ab008a009c01680790001013601480ab00024b5c014812f011a00ec000848b0156040c0148027005a02ac022803b023604bc04680650002122c248804d009e019c02885110e9e012419087a7013601dc2ed86e9007e3c2419d807a80cf3d347b38c7b1e863c14217947b01ee01a2026c0290076046c111804c80cb00a401d812f011a009c0328f9d0e21014679f80511e890196014803b025e023424a80b680a314442ed8320809f00a4055802729fd0136014812f0076046c03986ad0d56009c8c983252c7a148a01dc0ab022900c604a971b011100a6013802d00520134947804f0062039c25e827f237e0584095937900a209e46398dfd1df235b418380f700760b440f58f3b099e0202028d209188900c6027804d0052009c01680b9058a0144032806704e2088c0b0803108ee01ac03e82791dd225fc3f9407d805a39dc0f3823080d70134033827124120582033c06500a2013c0268029006e009c01680b9058a01ac622808308ee019c904808f0c9101ae13c8c731df23ba418380f704720212032c051009e013401480370172009c192806500624dc40ac847700d6019c13c82b511c2098a033c02d0412026c1184065a5e600b4033816129c2077413881f500ca311404180a080cb09e46398f3d1df238c431e80cb01ee1b8c03f4051809e0134947803707a256341e3836300c1013e026928f0052097c108838f022e022c81a404d8052013412f8211022e016c987810902fe03cc474817d009e01940e081cd027a050c17b8b3909ed013e1e881a30d9a1984027404d81720134028810f0c66036c11186350052009c016817d02fe04d407880a500fa3114104825504b617fc416915481e31f7496c81cd049d01f60bf817d23f609e46398db71df237f47998f3b060e03dc0994051809a02e431980db044600a4013802d02be01cc33288b902fa05fc8fd820700a209e46398db71df237f47998f3900fa0c1c07b81330a2a4cb40244051826a057c03986651172198c0148027005a02e410480ff0462493c06f404d8172014402682d881072ce4622404d80a200a401b80dd01ae039c266846901060134a3a817d038204f40a184f704de00dc05c8fbb090e1b340a0408389b213341224051804e02e40648040809b044ca3a40298172009c028827104fe088c083828d11f20134014808300824dd4332836300e6412c145408380a200dc13f80b922d6123c0864041805a010412d823104f205742b587e7046d01066db897f1e6604e479c4029809a0144083827f04e223e41468027005a0b140b2928f02d205840e985c10052091c7748e311ada347407880410ddd01360288107009a09fc11582ef05e2020c07e92d7000103f60f480ae810707b40d04051806e020c24a805104d2009c282850d0cc6199c33584fb24664b12041c05102f61aac356830101fa013413780ae80a3014498780370106052c1218060829705ec35686ab04de4a62086d605011901460288037092a09dc08686ab0d5a143c07e954f015d) (ReplayFast.packedGroup 6 0x44401480130a1a141404384fb01760364072802b28ee32949728008805f488c09b402b8a1a004c0e78043026d00a60099397029a0a9200fc0190b5a517402680e2802f045c00980170032007c2d9803d045a01040188035038d007e00b81170032517400f8035004b06ac0208094803f0064282850d010e04141c082d901c5005e10d8117003e005c2bc8f7e802f086c1138385030604d400b401f870215ac33d86b9105a1d8c15681350709005e7ea81c8802700240098017003b00d401b401780261aac356826700c200cc00e8027002e009401d815f005200ac02d827125ae06fc4c28593093e08ac18f85fb003d00ae00986ab0d5a099c030801d004a00ec28796cf20ea02ba014c0130d561ab413380610066007401380d701ce097c13f81bf0a1e4fbc21480ae804b004c01386ad00761aac012803d1f760b641b580dd01ae039c12f827f099a11a48c3800900c200ac017850f037e011c91082cd006a10a2012c6ad0d5600941338008804b0024009846d08d60064013803b0052018401585c5002e00742fc8051004a035407280af130a5aba012c01300c2007435680290d5641d415c9109238e00940434051808e007401386ad00521aac2878271130a22140bc85032211011e00986ad0076057c355954f0a1a128413286f50a1d004e01386ad007600a4355800904ce004c2e28051002e457cab5401380261aac356800904ce00ec093800101da4d3c02340518d561ab4013800904ce00ec01485c5002e17f2009c15f09c900360e7834f07c6006400985b70b7603142b5804b260e225409a800c8027004c54090ab132d004e1f1867d00a2004c413856f0c4e58a454140518422376c0d9404f809e18dc31a805500a22904070826d15e90146004812500a2191202acb31147e033411b8af32cbe418c1a88467154d013e31a804f0011014631992e5024a03bcb66813b148a4842027d2e50c660f4415d80c900b6453201ac45508ae006c28384fd0012092401a92e508ae006c28384fd08aa002412480350cce0e1401286331d05000604e80008097547c000404582ce0002021c173000101060ba8000807705b4000403982aa0002014c14f0001006e0b88000803300040b8802901de00dc8cb80190a0e006c83c4037800205c4286402da9ea315c61588508053000401481710a1a141c85f8288805304940b78009004e005c0008171001204940b786ad0d56099c0b582172b0e04942e19132804f010c00040239cc2040200dc0590511002600080c3000a009c01480090a1a05cc00d819f058d005610d944900aa13a40438021000e45ca004c001004e008c0b680050086181c004815b0452546c0079195018a4c1c09a83850a0e087405d822d015a0052004c001004e47f4011860704e6112c014816d000a00b415482c70506003c8ca86270baa1fa437f819b0c4e112c2ea87e50ff21f8c7e996530a6a193431f863d006e33f46268e891d1e12cc00484a50f5e1ec437186f1235e0cd43fa40378cf600dc031831719f600e40d385791d1500e62b581db02a61ae47108d97080a078421840379892144428a8c4f02a630a2016c0010052009c0618e6f1cd20c5c02b951f188500a600080270046001402180c3035617a41398029236a4e5c8cc8245058e546c12f8e711cea1acc73240298002008c01381ab04e640742f485f102da055400280c30a0a553c286866b010e396c09a81710b72515407382c72a364eb413d40278002008c0b68005008603bc01480270916121c0dd82d902ee00f4282954f0a1a039c12293ad026a05c40b380b52a3627ec068402982420002013c00104e6008c0778155000a030c01382c72a3639bc62182b30f861b9401484912a9e030473382af1c3d00a600280bd004f0004a2a802301de05b4021800f0166009c99f821b0b66090410381710ad60e1428391f10a9a03a414b80eb03624cb40cc8a390a022902013c001001e008c0b6945504e603bc02180c315a61244043850d026a05c40b385b7017615ac07296b5052e0c84038802880470004061802328aa00b40af806f041e05c40b385b70ad600f4b5a8321004e3c7c79785151b6500b600282c72a360a02015c0010912543a011c023070a021c2828021002200ac27280010a0a051c09f8173008601b404e814f2742242a015c0010046021c2828011070a05140b9804302e204d4061815f0442086ca24812509d241a400397712aa609d40d28c5d28aa18dc014c9af035d008e0008023039601ba011c005070209cca8d80fa80270e1404380f9026a000a002c0050026515400085970086008c09a83850a1a157c8ec844b0e02411c3c5802902b650040a8822910fe12742064029a04a248a002c01328aa001409a80238002165c02181af03fa54440de89aa800b00140098597070a1434283932b08ae199c27e802300520364073871f014600ac01681ef026100b600080e701ca03641c28273008605e40fd91db0406017404c402b8b2e004c00280230052036428384fd0cce198c286845708aa0e1424a816f0d560642014c0010a0e13f433586630a1a0e140218985283e044c0bc849502de1ab40ff40238a0e13f433380050a1a115c0098385019e034ca0f8130800b00040098597008613940018135070a1434283844b265613ec0118005019e035406980d7000e)) (q (ReplayFast.packedGroup 5 0x21c1c28505026a112c0018237003e08c2007c0010026073c00681170006096c11b823104ae13cc3168279297e22243f18fd3009e50ca001c5971faa3e0471f8003191203d400384910a1a3dc4022803f0066017a001c013092e124cb02816e8003004c001816f0cc6049428380010026000c0b78125035600342cb8117006e001c12d82b705a63e92003c1e31f05000e0068597022e003c001800707023f54008804b02f256e44c24011801e00e41894007801a165c08b83850022010c27280948007003c01c800d0b2e096c1698007010e00841c291a1026a010ca4d8279194a41f400a80370005005600685730479001e006825b001e165c1c0856d002a005cb8d80cf000e014a00bc00d04b615b42cb8381001e005401c811702f2261406980e709ce008a00ac00d04b60b4c01c80450086140c650949b04f208f474c884926c60a842f8802c801f00e40068597022e1414286866b010e010c1c0800f04b60b4c2b68ca11f2e0c647d890bb1f45003e7ea90bb026d0036006825d002e086c00e8279002a14140078087048e158c8eb8236803b003412e8017043600740888029002605bc3318125056e391c00792f9048e4a6c69c81a91c210076006825d0026073c11b8231003a05bc0378663026a1414225801f81be09e200ec00d046e095c316825b0026073c118825d002e086c088802915a6125c13c8087262202ec2b080e504e20a5c0388255204625d200bc01d001a097400b801b00dd005e00c8606801b045c00b801f001a0064a2e81ab005e0064012402fa31a006c1c2850d0a0e065c018803b008200ba01dcf7b1f021504704403183e65a22017c2a70f7e42d401783171eee37043b48d70805f322461787691845003600f811700620034088803b005200bc911801519163e0c18b8f78807704442868507262232a2018c21b001b005c0248b1f002600340ab401f802e004c0e78321003e007410d8148803f004c0e78117002e007c0ab84e3092214340228ad3010e125c245801b0b6e003c00480bb26ca1b1c23280e504e251dc01d82cb00621f046c38d8f1b8236942288dc8807734bc76289a680630b2c3df87c3216a1b948518c3502224d946f282af1c0d007e009816f0cc6141c28280450036124c7c18dc71916390416580f503c21efc02f90b512bd005e08b8013002e007c0188033008a14342838491041500ce019848b25b6038a019c01302de198c2828485006500c60188016806f56e48f9403386c23de2018c01f09c900ae1c0857919123e0418b8f76803f045c00f8111005200ac0188015807212448d08013002900c60378f79008a0d82015c117003e) (q (ReplayFast.packedGroup 3 0xc0008019040e00342cb81170082006c1c2850d006a06ac015837f0641000e0008019040e003412d82310cfe18dc00d83850a1a17b401a82d28003004c0068001000e000c11b81cf0462095c31691b6800700340008003022e165c1c08385008a001c019800d0002000c2cb8381010e0e1400981cf007a376cb81892500c2010c09f800b0d8e127c2c980392936094413882f70009001e000800d0b2e000c1c080870a0a112c00981cf0ad6012412d8321030e1ae441688350fca1e4c4928409041a064a001c001001a045c001800f1faa001c569856f010d003e001800d0ae6096a001c0010026073c0068117001e) (ReplayFast.packedGroup 0 0x90002004c0854001804e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33892 : (runProg 6 (evenMask 217) (s33892,get4 s33892 0) p33892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h114 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z5010 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z5821,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2665,(R Z7356 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z182 76),(R Z4135 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z938,(R (R Z5158 u84 84) u107 107),Z938,Z938⟩,⟨Z1833,Z6848,Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1128,Z5436,Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3405,(R (R Z7692 u28 28) u40 40),Z3405,Z3405⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4651 u114 114),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R u63 Z2418 63),(R Z7166 u40 40),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3606,(R Z7791 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z796 76),(R Z5061 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1653,Z6737,Z1653,Z1653⟩,⟨(R (R u117 Z2770 117) u125 125),Z7404,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z269,(R Z4169 u84 84),Z269,Z269⟩,⟨Z982,Z5210,Z982,Z982⟩,⟨(R Z1870 u108 108),(R Z6878 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7573 u40 40),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4447 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R (R Z5475 u107 107) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6995 u28 28),Z2212,Z2212⟩,⟨Z3451,Z7717,Z3451,Z3451⟩⟩,⟨⟨Z650,(R Z4908 u84 84),Z650,Z650⟩,⟨Z1391,Z5630,Z1391,Z1391⟩,⟨(R (R Z2475 u40 40) u64 64),Z7220,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3645,(R (R Z7825 u40 40) u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4050 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2842 63),(R Z7459 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4235,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),Z5242,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R Z6896 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3306 126),(R Z7596 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4506,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1222,(R Z5515 u114 114),Z1222,Z1222⟩,⟨Z2310,(R (R Z7027 u40 40) u108 108),Z2310,Z2310⟩,⟨Z3505,(R (R Z7743 u28 28) u40 40),Z3505,Z3505⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨Z1485,(R Z5678 u107 107),Z1485,Z1485⟩,⟨(R u57 Z2515 57),Z7258,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3727⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,⟨Z877,(R (R Z5121 u84 84) u114 114),Z877,Z877⟩,⟨Z1787,(R Z6824 u40 40),Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R Z7508 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,(R Z5292 u114 114),Z1106,Z1106⟩,⟨Z2061,Z6925,Z2061,Z2061⟩,⟨Z3352,Z7636,Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),(R Z4595 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),(R (R Z5553 u107 107) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),(R Z7090 u40 40),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3563,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z4977,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,(R (R Z5732 u102 102) u114 114),Z1559,Z1559⟩,⟨Z2640,Z7293,Z2640,Z2640⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z761,(R Z5027 u107 107),Z761,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5841 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7366 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z5165 u84 84),Z943,Z943⟩,⟨Z1848,Z6853,Z1848,Z1848⟩,⟨(R u121 Z3059 121),(R Z7548 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4427 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5445 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6972 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3417,(R Z7696 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z621,Z4667,Z621,Z621⟩,⟨Z1375,(R Z5601 u102 102),Z1375,Z1375⟩,⟨Z2431,(R Z7183 u40 40),Z2431,Z2431⟩,⟨Z3614,(R Z7798 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,(R Z5066 u84 84),Z800,Z800⟩,⟨Z1657,Z6750,Z1657,Z1657⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7413 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z287,Z4195,Z287,Z287⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6884,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7583 u40 40),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4463,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5482 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z7002,Z2250,Z2250⟩,⟨Z3456,(R (R Z7725 u40 40) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z654,(R Z4913 u84 84),Z654,Z654⟩,⟨Z1427,(R Z5641 u114 114),Z1427,Z1427⟩,⟨(R (R Z2480 u40 40) u64 64),Z7241,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3656,(R Z7830 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5104 u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6799,Z1706,Z1706⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7479 u40 40) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4319,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5250,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7603 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z484 106),(R Z4523 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5523 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),(R Z7034 u52 52),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3517,(R (R Z7749 u28 28) u40 40),Z3517,Z3517⟩⟩,⟨⟨Z684,(R Z4955 u102 102),Z684,Z684⟩,⟨(R Z1497 u125 125),(R Z5687 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7264,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4098 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z881 26),(R (R Z5129 u84 84) u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1792,Z6832,Z1792,Z1792⟩,⟨(R u121 Z2962 121),Z7515,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4374,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,Z5305,Z1113,Z1113⟩,⟨(R (R Z2079 u102 102) u120 120),Z6929,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3359,(R Z7643 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),(R Z4603 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5564,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z7123 u40 40),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3569,(R (R Z7768 u28 28) u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),Z4983,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R Z5745 u102 102),Z1574,Z1574⟩,⟨Z2645,Z7309,Z2645,Z2645⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5034,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,Z6714,Z1637,Z1637⟩,⟨(R u117 Z2755 117),(R Z7381 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5172 u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1856,(R Z6864 u40 40),Z1856,Z1856⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7557 u40 40) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z386,Z4437,Z386,Z386⟩,⟨(R u7 Z1145 7),Z5449,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z6978 u108 108),Z2194,Z2194⟩,⟨Z3427,Z7702,Z3427,Z3427⟩⟩,⟨⟨Z631,(R Z4687 u114 114),Z631,Z631⟩,⟨Z1381,(R Z5617 u107 107),Z1381,Z1381⟩,⟨(R Z2451 u127 127),Z7199,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3618,(R Z7809 u40 40),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z5088 u84 84),Z808,Z808⟩,⟨(R u1 Z1666 1),(R Z6759 u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2792 62),(R Z7444 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4211 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1049 u53 53),Z5227,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,Z6888,Z1931,Z1931⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7588 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4479 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1191 56),(R Z5494 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2265 u12 12) u42 42),Z7006,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3471,(R Z7729 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨Z1447,(R Z5656 u102 102),Z1447,Z1447⟩,⟨Z2500,Z7245,Z2500,Z2500⟩,⟨Z3670,(R (R Z7843 u40 40) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R (R Z5109 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u42 42),(R Z6804 u52 52),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7490,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4334 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5260 u102 102),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z6912 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3324,(R Z7618 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R Z515 u12 12),(R Z4534 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5530,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2336,(R Z7058 u28 28),Z2336,Z2336⟩,⟨Z3524,(R Z7753 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z695,(R Z4960 u114 114),Z695,Z695⟩,⟨(R u126 Z1535 126),(R Z5696 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7276 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4113,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5133 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z6838,Z1814,Z1814⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7519,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4387 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1118,Z5424,Z1118,Z1118⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨Z3380,(R Z7649 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z584 76),Z4624,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5572 u114 114),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2406,Z7138,Z2406,Z2406⟩,⟨Z3575,Z7773,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),(R Z4991 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5796 u107 107) u114 114),Z1585,Z1585⟩,⟨Z2649,Z7320,Z2649,Z2649⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z788,Z5049,Z788,Z788⟩,⟨Z1646,Z6725,Z1646,Z1646⟩,⟨(R u117 Z2764 117),(R (R Z7390 u40 40) u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z247,(R Z4162 u84 84),Z247,Z247⟩,⟨Z969,(R (R Z5181 u84 84) u114 114),Z969,Z969⟩,⟨(R Z1865 u108 108),(R (R Z6874 u40 40) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3106,(R Z7561 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z396 1),Z4442,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R (R Z5458 u102 102) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,(R Z6988 u108 108),Z2202,Z2202⟩,⟨Z3443,(R Z7713 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z641,Z4704,Z641,Z641⟩,⟨Z1387,(R Z5623 u107 107),Z1387,Z1387⟩,⟨Z2455,(R Z7210 u40 40),Z2455,Z2455⟩,⟨Z3633,(R (R Z7813 u52 52) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3919,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5093 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2831 56),(R Z7450 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4226,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),(R Z5238 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1949,Z6892,Z1949,Z1949⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7592 u28 28) u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4490 u114 114),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u56 Z1200 56),(R Z5510 u102 102),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2295,(R Z7020 u52 52),Z2295,Z2295⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z675 u30 30),Z4929,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5672 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2504 u110 110),(R Z7250 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3677,(R (R Z7851 u52 52) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4078 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z868,(R (R Z5116 u84 84) u102 102),Z868,Z868⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6813 u40 40),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u57 Z2941 57),(R Z7497 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1102 u30 30),(R Z5280 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z6919,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,(R Z7626 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z520 76),(R Z4548 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1253 57),(R Z5537 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7073,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,(R (R Z7760 u28 28) u40 40),Z3531,Z3531⟩⟩,⟨⟨(R Z703 u110 110),(R Z4968 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5725 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,(R Z7284 u40 40),Z2629,Z2629⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4123 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5142 u84 84) u102 102) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1818,(R (R Z6844 u28 28) u108 108),Z1818,Z1818⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7524 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4398 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1124,Z5431,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6948,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3386,(R Z7688 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4642,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1363 u28 28),(R Z5589 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2413 63),(R Z7158 u40 40),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3593,(R Z7780 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),(R Z5004 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),(R (R Z5805 u107 107) u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2661,Z7337,Z2661,Z2661⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z5021 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5823 u114 114),Z1606,Z1606⟩,⟨Z2700,(R (R Z7357 u28 28) u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u76 Z185 76),(R Z4136 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z940,(R (R (R Z5159 u84 84) u107 107) u114 114),Z940,Z940⟩,⟨(R (R Z1839 u40 40) u52 52),Z6849,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3034 57),(R Z7530 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4422,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5437 u114 114),Z1129,Z1129⟩,⟨(R u106 Z2171 106),Z6965,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3412,(R (R Z7693 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨Z1372,Z5596,Z1372,Z1372⟩,⟨(R u63 Z2420 63),(R Z7167 u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3609,(R (R Z7792 u52 52) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R (R Z5062 u84 84) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1654,Z6739,Z1654,Z1654⟩,⟨(R (R u117 Z2771 117) u125 125),Z7405,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z270,(R Z4170 u84 84),Z270,Z270⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5211 u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1871,(R (R Z6879 u52 52) u108 108),Z1871,Z1871⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7578 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5476 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2215,(R (R Z6996 u28 28) u40 40),Z2215,Z2215⟩,⟨Z3452,(R Z7718 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z651,(R Z4909 u84 84),Z651,Z651⟩,⟨Z1392,(R Z5632 u114 114),Z1392,Z1392⟩,⟨(R Z2477 u64 64),(R Z7222 u40 40),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3647,(R Z7827 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4051 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z5100 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6795,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2843 63),(R Z7463 u40 40),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4247,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,Z5245,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z6897 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7600 u40 40),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4508,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1229 u84 84),Z5516,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u61 61),(R Z7028 u40 40),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3506,(R Z7745 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z680,Z4952,Z680,Z680⟩,⟨Z1487,Z5680,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7261 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z878 26),(R Z5122 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1788,(R Z6829 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2956 121),(R Z7512 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5296,Z1107,Z1107⟩,⟨Z2074,Z6926,Z2074,Z2074⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4598 u107 107) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),(R Z5557 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2358 62),Z7096,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3564,(R (R Z7765 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),Z4979,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),(R Z5736 u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2642,(R Z7297 u28 28),Z2642,Z2642⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z773,Z5029,Z773,Z773⟩,⟨(R (R Z1630 u30 30) u64 64),Z5845,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7372 u40 40),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4143 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R (R Z5166 u84 84) u114 114),Z954,Z954⟩,⟨Z1850,(R Z6854 u52 52),Z1850,Z1850⟩,⟨Z3071,Z7549,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4434 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5446,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6973,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3422,Z7698,Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4674 u114 114),Z625,Z625⟩,⟨Z1376,(R (R Z5602 u102 102) u114 114),Z1376,Z1376⟩,⟨(R (R Z2448 u107 107) u127 127),Z7188,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3615,(R Z7801 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R (R Z5067 u84 84) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1658,Z6751,Z1658,Z1658⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7418 u40 40),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z290,Z4199,Z290,Z290⟩,⟨Z1044,Z5220,Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z6885,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z3201 126),(R Z7584 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5486,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,Z7003,Z2259,Z2259⟩,⟨Z3458,(R Z7726 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z656,(R Z4914 u84 84),Z656,Z656⟩,⟨(R u76 Z1430 76),Z5645,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2488,Z7242,Z2488,Z2488⟩,⟨Z3661,(R Z7832 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z5106 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z6801 u40 40),Z1712,Z1712⟩,⟨(R u56 Z2882 56),(R (R Z7481 u40 40) u52 52),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4322,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1080,Z5251,Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z6905,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z7607 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4527 u102 102),Z493,Z493⟩,⟨(R (R Z1234 u84 84) u120 120),Z5524,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2321 u61 61),Z7035,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,(R (R Z7750 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z686,(R Z4957 u107 107),Z686,Z686⟩,⟨(R Z1498 u125 125),Z5688,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7267 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4099 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u26 Z882 26),(R Z5130 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1794,(R Z6834 u40 40),Z1794,Z1794⟩,⟨(R u121 Z2963 121),Z7516,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4375,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,Z5419,Z1114,Z1114⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6930 u52 52),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3372,(R Z7646 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z578 76),(R Z4614 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5566 u114 114),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z7126 u52 52),Z2401,Z2401⟩,⟨Z3570,Z7769,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R (R Z5790 u107 107) u114 114),Z1580,Z1580⟩,⟨Z2646,Z7314,Z2646,Z2646⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z5036 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z6717,Z1638,Z1638⟩,⟨(R u117 Z2757 117),(R Z7383 u40 40),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4155 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z6866,Z1857,Z1857⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7558 u40 40),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4438,Z387,Z387⟩,⟨(R u7 Z1146 7),Z5452,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6979,Z2196,Z2196⟩,⟨Z3428,(R Z7703 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z632,(R Z4688 u114 114),Z632,Z632⟩,⟨Z1384,(R Z5618 u107 107),Z1384,Z1384⟩,⟨(R (R Z2452 u107 107) u127 127),Z7202,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3619,(R (R Z7810 u40 40) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z5089 u84 84),Z811,Z811⟩,⟨(R u1 Z1672 1),Z6761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7446 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4219 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1051,Z5228,Z1051,Z1051⟩,⟨Z1933,Z6889,Z1933,Z1933⟩,⟨(R u63 Z3231 63),(R Z7589 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z436,Z4482,Z436,Z436⟩,⟨Z1193,(R Z5497 u114 114),Z1193,Z1193⟩,⟨(R (R Z2266 u12 12) u42 42),Z7016,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z665,Z4925,Z665,Z665⟩,⟨Z1459,(R (R Z5657 u102 102) u114 114),Z1459,Z1459⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7246 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3671,(R (R (R Z7844 u40 40) u52 52) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R Z5110 u84 84),Z859,Z859⟩,⟨(R Z1736 u42 42),Z6807,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z7491 u28 28),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4335 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),(R (R Z5262 u102 102) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6914,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R (R Z7623 u40 40) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),(R Z4535 u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5534 u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2339,Z7059,Z2339,Z2339⟩,⟨Z3527,(R (R Z7754 u28 28) u40 40),Z3527,Z3527⟩⟩,⟨⟨(R Z700 u110 110),Z4964,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1536 126),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2585 u58 58),Z7277,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3750⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5136 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1815 u107 107),(R Z6839 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3020 57),(R Z7520 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4390,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,(R Z5425 u114 114),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6940,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R (R Z7650 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),(R Z4627 u114 114),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R Z5575 u114 114),Z1341,Z1341⟩,⟨(R u63 Z2407 63),(R Z7147 u40 40),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3579,(R Z7777 u40 40),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),Z4995,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z5797 u107 107),Z1590,Z1590⟩,⟨Z2656,(R Z7322 u28 28),Z2656,Z2656⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),(R Z5058 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,(R Z6726 u40 40),Z1649,Z1649⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7392 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z265,(R Z4163 u84 84),Z265,Z265⟩,⟨Z971,(R Z5185 u84 84),Z971,Z971⟩,⟨(R Z1866 u108 108),(R Z6875 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3115,(R (R Z7562 u52 52) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5459 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R Z6990 u52 52),Z2204,Z2204⟩,⟨Z3445,(R Z7714 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z4904 u84 84),Z644,Z644⟩,⟨Z1388,Z5625,Z1388,Z1388⟩,⟨Z2458,(R Z7213 u52 52),Z2458,Z2458⟩,⟨Z3641,(R Z7818 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R Z5094 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6780,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2832 56),(R Z7456 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4227,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),Z5239,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u40 40),Z6893,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7593 u28 28) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4491 u114 114),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1202 56),(R Z5512 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2297,Z7021,Z2297,Z2297⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z676 u30 30),Z4930,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5673 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z7252 u28 28) u40 40),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3716,(R Z7852 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z869 26),(R (R Z5118 u84 84) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1765,(R Z6814 u108 108),Z1765,Z1765⟩,⟨(R u57 Z2946 57),(R Z7499 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4343,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6920,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z7627 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z522 76),(R Z4590 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1254 57),(R Z5540 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7077 u40 40),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3533,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3533,Z3533⟩⟩,⟨⟨(R Z704 u110 110),Z4971,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1553,(R (R Z5726 u102 102) u114 114),Z1553,Z1553⟩,⟨Z2632,(R Z7287 u108 108),Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨Z164,(R Z4130 u84 84),Z164,Z164⟩,⟨Z917,(R (R Z5143 u84 84) u102 102),Z917,Z917⟩,⟨Z1820,(R Z6845 u28 28),Z1820,Z1820⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7526 u28 28) u40 40),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z360 u40 40),(R Z4399 u114 114),(R Z360 u40 40),(R Z360 u40 40)⟩,⟨Z1125,(R Z5432 u102 102),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6952,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3388,(R Z7689 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4643,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1364 u28 28),Z5590,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2414,(R (R Z7163 u40 40) u108 108),Z2414,Z2414⟩,⟨Z3594,(R Z7783 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R Z5005 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R Z5809 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2662,(R Z7338 u40 40),Z2662,Z2662⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z5023 u107 107) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5826 u114 114),Z1614,Z1614⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7359 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4138 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z941,(R (R Z5160 u84 84) u107 107),Z941,Z941⟩,⟨Z1845,(R Z6851 u40 40),Z1845,Z1845⟩,⟨(R u121 Z3046 121),(R Z7534 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4424,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5438,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6966 u40 40),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3413,(R Z7694 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z609,Z4655,Z609,Z609⟩,⟨Z1373,(R (R Z5599 u102 102) u107 107),Z1373,Z1373⟩,⟨Z2423,Z7176,Z2423,Z2423⟩,⟨Z3611,(R Z7794 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R (R Z5064 u84 84) u107 107),Z798,Z798⟩,⟨Z1655,(R Z6743 u40 40),Z1655,Z1655⟩,⟨Z2772,(R Z7406 u40 40),Z2772,Z2772⟩⟩,⟨⟨Z271,(R Z4182 u84 84),Z271,Z271⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5213 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1894 u53 53),(R Z6880 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7580,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4451,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5479 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,(R Z6998 u28 28),Z2247,Z2247⟩,⟨Z3454,(R (R Z7723 u40 40) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4910 u84 84) u102 102),Z652,Z652⟩,⟨Z1393,Z5636,Z1393,Z1393⟩,⟨(R (R Z2478 u40 40) u64 64),Z7239,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3649,(R (R Z7828 u52 52) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4054,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z5102 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z6796 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2863 117),Z7471,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z312 7),Z4315,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,(R Z5247 u102 102),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,(R Z7601 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4518 u102 102) u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5519,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),(R Z7030 u40 40),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3509,(R Z7747 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z681,Z4953,Z681,Z681⟩,⟨(R Z1495 u125 125),(R Z5681 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2547 121),Z7262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 Z879 26),(R Z5125 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1790,Z6830,Z1790,Z1790⟩,⟨(R u121 Z2957 121),Z7513,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4363,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5298 u114 114),Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6927 u40 40),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3355,(R Z7639 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4599 u107 107) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),Z5559,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2362 62),(R Z7097 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3566,(R (R Z7766 u28 28) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),(R Z4980 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1566 63),(R (R Z5738 u102 102) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2643,Z7298,Z2643,Z2643⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,(R Z5030 u114 114),Z774,Z774⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5855 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2746 117),(R Z7378 u40 40),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,(R Z5167 u84 84),Z956,Z956⟩,⟨Z1851,(R Z6858 u40 40),Z1851,Z1851⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7550 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4435 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5447,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6975,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3424,Z7699,Z3424,Z3424⟩⟩,⟨⟨Z628,(R Z4675 u114 114),Z628,Z628⟩,⟨Z1377,(R Z5603 u102 102),Z1377,Z1377⟩,⟨(R Z2449 u107 107),(R Z7192 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3616,(R Z7803 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R Z5068 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,Z6753,Z1659,Z1659⟩,⟨(R u62 Z2789 62),(R Z7434 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,Z4203,Z294,Z294⟩,⟨(R Z1046 u53 53),Z5222,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3203 126),(R Z7586 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4477 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5488 u114 114),Z1182,Z1182⟩,⟨(R Z2263 u42 42),(R Z7004 u40 40),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3469,(R Z7727 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z657,(R (R Z4915 u84 84) u114 114),Z657,Z657⟩,⟨(R u76 Z1439 76),(R (R Z5654 u102 102) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2489,(R Z7243 u40 40),Z2489,Z2489⟩,⟨Z3663,(R (R Z7833 u40 40) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R Z5107 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,(R Z6802 u108 108),Z1718,Z1718⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R Z7482 u40 40),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4326 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5252 u114 114),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6908,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z7613 u40 40),Z3322,Z3322⟩⟩,⟨⟨Z512,(R (R Z4530 u102 102) u114 114),Z512,Z512⟩,⟨Z1235,Z5525,Z1235,Z1235⟩,⟨Z2332,(R Z7048 u40 40),Z2332,Z2332⟩,⟨Z3521,(R Z7751 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z689,Z4958,Z689,Z689⟩,⟨(R Z1499 u125 125),Z5691,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7273 u40 40),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u26 Z884 26),(R Z5131 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1797,(R Z6835 u108 108),Z1797,Z1797⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7517 u40 40),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,(R Z4379 u102 102),Z334,Z334⟩,⟨Z1115,(R Z5420 u102 102),Z1115,Z1115⟩,⟨(R Z2081 u120 120),Z6931,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,(R (R Z7647 u28 28) u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z580 76),(R Z4615 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5567,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z7128 u28 28),Z2402,Z2402⟩,⟨Z3572,(R Z7771 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z4985 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z5791 u107 107),Z1581,Z1581⟩,⟨Z2647,(R Z7315 u40 40),Z2647,Z2647⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u12 12),Z5040,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1639,Z6719,Z1639,Z1639⟩,⟨(R u117 Z2758 117),(R (R Z7388 u40 40) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R Z5176 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,(R Z6867 u52 52),Z1860,Z1860⟩,⟨Z3102,(R (R Z7559 u40 40) u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z389 1),Z4439,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5456 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6981,Z2198,Z2198⟩,⟨Z3430,Z7705,Z3430,Z3430⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨Z1385,(R (R Z5619 u107 107) u114 114),Z1385,Z1385⟩,⟨(R (R Z2453 u107 107) u127 127),Z7204,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3620,(R Z7811 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z5090 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z6770,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2825,(R Z7447 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z298 u102 102),Z4222,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u117 Z1053 117),Z5233,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u40 40),Z6890,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7590 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4483,Z440,Z440⟩,⟨(R u56 Z1195 56),Z5501,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2267 u12 12),(R Z7017 u40 40),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3488,(R Z7735 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z667,(R Z4926 u102 102),Z667,Z667⟩,⟨Z1461,(R Z5658 u102 102),Z1461,Z1461⟩,⟨(R (R Z2502 u108 108) u110 110),Z7247,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3672,(R (R Z7845 u40 40) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5113 u84 84),Z864,Z864⟩,⟨(R u106 Z1740 106),(R Z6808 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2939 57),Z7494,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4337,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1100 u30 30),(R Z5266 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),Z6916,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,(R Z7624 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R Z518 u12 12),(R Z4546 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5535 u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7063 u40 40),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,(R Z7756 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z701 u110 110),Z4966,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5720 u102 102) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7278 u40 40),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3752⟩⟩,⟨⟨⟨Z160,Z4115,Z160,Z160⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5140 u84 84) u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1816 u107 107),(R Z6841 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3021 57),Z7521,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4391,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,Z5426,Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z6945,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z589 76),Z4631,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1355,Z5579,Z1355,Z1355⟩,⟨(R u63 Z2409 63),(R Z7153 u40 40),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3589,(R Z7778 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z736 71),(R Z4996 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z5800 u107 107),Z1591,Z1591⟩,⟨Z2658,(R Z7333 u28 28),Z2658,Z2658⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z791 76),(R Z5059 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1650,Z6734,Z1650,Z1650⟩,⟨(R (R u117 Z2767 117) u125 125),Z7398,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4166 u84 84) u114 114),Z267,Z267⟩,⟨Z973,Z5208,Z973,Z973⟩,⟨(R Z1868 u108 108),(R (R Z6876 u40 40) u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7564 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4445 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),(R Z5462 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z6992 u28 28),Z2207,Z2207⟩,⟨Z3446,Z7715,Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z4906 u84 84),Z646,Z646⟩,⟨Z1389,(R Z5626 u114 114),Z1389,Z1389⟩,⟨Z2461,Z7216,Z2461,Z2461⟩,⟨Z3642,(R (R Z7823 u40 40) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R Z5095 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z6786,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7457 u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4230 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,Z5240,Z1060,Z1060⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,⟨(R u126 Z3302 126),(R Z7594 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4492 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1203,Z5513,Z1203,Z1203⟩,⟨Z2299,Z7024,Z2299,Z2299⟩,⟨Z3501,(R Z7740 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z677 u30 30),(R Z4931 u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5674 u107 107) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7253 u28 28) u108 108),Z2507,Z2507⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z873 26),(R Z5119 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1767,(R Z6816 u52 52),Z1767,Z1767⟩,⟨(R u57 Z2947 57),Z7505,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4346 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R Z5286 u114 114),Z1104,Z1104⟩,⟨(R u71 Z2023 71),(R Z6922 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z7629 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z525 76),(R Z4591 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R Z5551 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),Z7082,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3534,(R (R Z7762 u28 28) u40 40),Z3534,Z3534⟩⟩,⟨⟨Z705,Z4972,Z705,Z705⟩,⟨Z1554,(R Z5727 u102 102),Z1554,Z1554⟩,⟨(R Z2634 u52 52),(R (R Z7288 u52 52) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4131 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z926,(R (R Z5146 u84 84) u102 102),Z926,Z926⟩,⟨Z1822,(R (R Z6846 u28 28) u52 52),Z1822,Z1822⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7527 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4402,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1126,(R Z5434 u107 107),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6955 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3390,(R Z7690 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4644,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1368,Z5591,Z1368,Z1368⟩,⟨(R u63 Z2415 63),(R Z7164 u40 40),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3595,(R (R Z7787 u40 40) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5006 u102 102) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R Z5817 u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2663,(R Z7353 u28 28),Z2663,Z2663⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z5024 u107 107),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5830,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7362,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z194,(R Z4139 u84 84),Z194,Z194⟩,⟨Z942,(R (R Z5163 u84 84) u107 107),Z942,Z942⟩,⟨Z1847,(R Z6852 u108 108),Z1847,Z1847⟩,⟨(R u121 Z3048 121),(R Z7547 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4426 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5443 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6968,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3415,(R (R Z7695 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z620,Z4666,Z620,Z620⟩,⟨Z1374,(R Z5600 u102 102),Z1374,Z1374⟩,⟨Z2429,Z7179,Z2429,Z2429⟩,⟨Z3613,(R Z7796 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R Z5065 u84 84),Z799,Z799⟩,⟨Z1656,Z6749,Z1656,Z1656⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7408,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z285,(R Z4183 u84 84),Z285,Z285⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5216 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1897 u53 53),(R Z6883 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 Z3191 62),Z7581,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R (R Z6999 u28 28) u52 52),Z2248,Z2248⟩,⟨Z3455,(R Z7724 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z653,(R (R Z4912 u84 84) u107 107),Z653,Z653⟩,⟨(R u76 Z1426 76),(R Z5638 u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7240,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3651,(R Z7829 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R Z5103 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6798,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2864 117),(R Z7472 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4318,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z5249 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z6899 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z7602,Z3318,Z3318⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4519 u102 102) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5521 u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2319 u61 61),(R Z7031 u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3512,(R Z7748 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z683,Z4954,Z683,Z683⟩,⟨(R Z1496 u125 125),Z5685,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7263 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4097 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,(R (R Z5127 u84 84) u102 102),Z880,Z880⟩,⟨Z1791,Z6831,Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7514,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4371,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z5301 u114 114),Z1112,Z1112⟩,⟨(R Z2078 u102 102),(R Z6928 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3357,(R Z7641 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z575 76),(R Z4602 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1282 u90 90),(R Z5560 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2364 62),(R Z7102 u40 40),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3568,(R Z7767 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R Z4982 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1569 63),(R (R Z5741 u102 102) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2644,(R Z7302 u40 40),Z2644,Z2644⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z5031,Z778,Z778⟩,⟨Z1633,Z6713,Z1633,Z1633⟩,⟨(R u117 Z2748 117),Z7380,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4146 u84 84) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5170 u84 84),Z958,Z958⟩,⟨Z1854,(R Z6861 u52 52),Z1854,Z1854⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7553 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4436 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5448 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,Z6976,Z2191,Z2191⟩,⟨Z3425,(R Z7701 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z629,(R Z4686 u114 114),Z629,Z629⟩,⟨Z1379,(R Z5606 u102 102),Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),Z7193,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3617,(R (R Z7808 u40 40) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R Z5071 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z6755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),(R Z7439 u40 40),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4206,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1047 u53 53),Z5223,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1919 u102 102),Z6887,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z3208 126),Z7587,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4478 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1187,Z5492,Z1187,Z1187⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z7005 u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3470,(R (R Z7728 u52 52) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z659,(R Z4916 u84 84),Z659,Z659⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5655 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2490,(R Z7244 u108 108),Z2490,Z2490⟩,⟨Z3665,(R Z7837 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4067,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R Z5108 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z6803,Z1724,Z1724⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7483 u108 108),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4327 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1083,Z5256,Z1083,Z1083⟩,⟨(R u71 Z2012 71),Z6911,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z7615,Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4531 u102 102) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5526 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2334,Z7050,Z2334,Z2334⟩,⟨Z3522,(R (R Z7752 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z692,Z4959,Z692,Z692⟩,⟨(R u126 Z1530 126),(R Z5693 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7275,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z887,(R (R Z5132 u84 84) u114 114),Z887,Z887⟩,⟨(R Z1813 u107 107),(R Z6837 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3018,(R Z7518 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4386 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,(R Z5422 u107 107),Z1116,Z1116⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6936 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3378,(R (R Z7648 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z583 76),Z4623,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5570,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u63 Z2404 63),(R (R Z7132 u28 28) u40 40),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3574,(R Z7772 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,(R Z5794 u107 107),Z1582,Z1582⟩,⟨Z2648,(R Z7316 u108 108),Z2648,Z2648⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R Z5045 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,Z6720,Z1643,Z1643⟩,⟨(R u117 Z2761 117),(R Z7389 u40 40),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5178 u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,(R Z6869 u40 40),Z1863,Z1863⟩,⟨Z3104,(R Z7560 u40 40),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z392 1),Z4440,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5457 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z6985,Z2200,Z2200⟩,⟨Z3441,(R Z7708 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z637,Z4703,Z637,Z637⟩,⟨Z1386,(R Z5620 u107 107),Z1386,Z1386⟩,⟨Z2454,Z7208,Z2454,Z2454⟩,⟨Z3632,(R Z7812 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3899,Z35,Z35⟩,⟨(R u1 Z817 1),(R (R Z5091 u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z6774 u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7448 u28 28) u40 40),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4223,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z5235,Z1054,Z1054⟩,⟨(R Z1948 u40 40),(R Z6891 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z4486,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u56 Z1197 56),Z5509,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2268 u12 12) u42 42),Z7019,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3489,(R (R Z7736 u28 28) u40 40),Z3489,Z3489⟩⟩,⟨⟨Z670,(R Z4928 u107 107),Z670,Z670⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5661 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7248 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3675,(R (R Z7846 u40 40) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z866 26),(R Z5115 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u106 Z1753 106),Z6811,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z2940 57),(R Z7496 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4339,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u30 30),(R (R Z5279 u107 107) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z6917,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,(R (R Z7625 u40 40) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z519,(R Z4547 u102 102),Z519,Z519⟩,⟨(R u57 Z1248 57),(R (R Z5536 u102 102) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,(R (R (R Z7759 u28 28) u40 40) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z702 u110 110),Z4967,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1542 126),(R (R Z5723 u102 102) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,(R (R Z7283 u40 40) u108 108),Z2613,Z2613⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4122 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5141 u84 84) u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1817 u107 107),(R (R Z6843 u28 28) u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3022 57),(R Z7522 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4394,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1123,Z5429,Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6947,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z7657,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z593 76),Z4641,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1358,(R Z5587 u102 102),Z1358,Z1358⟩,⟨(R u63 Z2411 63),Z7155,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3591,Z7779,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),Z5000,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R (R Z5802 u107 107) u114 114),Z1600,Z1600⟩,⟨Z2660,Z7334,Z2660,Z2660⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R Z5060 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1652,Z6735,Z1652,Z1652⟩,⟨(R (R u117 Z2769 117) u125 125),Z7400,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4168 u84 84) u114 114),Z268,Z268⟩,⟨Z976,Z5209,Z976,Z976⟩,⟨(R Z1869 u108 108),(R Z6877 u40 40),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3119 u122 122),(R Z7568 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z410,(R Z4446 u114 114),Z410,Z410⟩,⟨(R u71 Z1165 71),(R Z5474 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6994 u28 28),Z2210,Z2210⟩,⟨Z3447,(R Z7716 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z647,(R Z4907 u84 84),Z647,Z647⟩,⟨Z1390,Z5627,Z1390,Z1390⟩,⟨Z2467,(R Z7217 u28 28),Z2467,Z2467⟩,⟨Z3644,(R Z7824 u40 40),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),(R (R Z5096 u84 84) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R Z6788 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7458,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4231 u114 114),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u117 Z1064 117),(R Z5241 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3303 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4494,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1210,Z5514,Z1210,Z1210⟩,⟨Z2304,Z7026,Z2304,Z2304⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z678 u30 30),Z4932,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1475,(R Z5675 u107 107),Z1475,Z1475⟩,⟨(R u57 Z2509 57),(R Z7254 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4087 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z875 26),(R Z5120 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1773,Z6818,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7507 u40 40),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4347 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨Z2024,Z6923,Z2024,Z2024⟩,⟨Z3351,(R Z7630 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z531,(R Z4594 u107 107),Z531,Z531⟩,⟨(R u121 Z1276 121),(R Z5552 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),Z7084,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3550,(R (R Z7763 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z4973 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1557 63),(R Z5730 u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2635 u52 52),(R Z7289 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4134 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z935,(R (R Z5157 u84 84) u107 107),Z935,Z935⟩,⟨Z1827,(R Z6847 u28 28),Z1827,Z1827⟩,⟨(R u57 Z3032 57),(R Z7528 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4414,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1127,Z5435,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z6959,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3395,(R Z7691 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4650 u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1369,(R Z5592 u114 114),Z1369,Z1369⟩,⟨(R u63 Z2417 63),(R (R Z7165 u40 40) u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3596,(R Z7788 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z5007 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),Z5818,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2664,(R Z7355 u28 28),Z2664,Z2664⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33892 ok33892)
