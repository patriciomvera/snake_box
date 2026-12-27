import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s32056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 8043600165833586163756) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745223) (lf 972852292208558088) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 101166210138144) (lf 17114718439) (lf 17114718439))) (node (node (lf 109960827576452) (lf 981879282806915083) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488437388) (lf 9372062982216054931510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 999873891047030792) (lf 7449862223) (lf 7449862223)) (node (lf 206716307046488) (lf 999900283486847014) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1117012562409111638) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 8191029990041315360788) (lf 48934106603593) (lf 48934106603593)) (lf 3293467)) (node (node (lf 8043492070650799079562) (lf 8486484144393913319452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 1103512763743715396) (lf 175926223028272) (lf 175926223028272)) (node (lf 122060556402896) (lf 8191048005539336503318) (lf 122060556402896) (lf 122060556402896)) (lf 3293515))) (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 954857684774584364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 828753600028393480) (lf 119310502125765) (lf 119310502125765)) (node (lf 15839396016) (lf 999907975236206624) (lf 15839396016) (lf 15839396016))) (node (node (lf 95118293049477) (lf 1116992771199516683) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 105560230510656) (lf 11745452199) (lf 11745452199)) (node (lf 1712329) (lf 8191020978444014092300) (lf 1712329) (lf 1712329)) (node (lf 134156258083004) (lf 7674728336952530599984) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 237589) (lf 774704900767809564) (lf 237589) (lf 237589)) (node (lf 16644513974) (lf 134700107522068) (lf 16644513974) (lf 16644513974)) (node (lf 51133398278219) (lf 747678904554356756) (lf 51133398278219) (lf 51133398278219)) (lf 3375401)) (node (node (lf 990895282651873428) (lf 94565113888808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6644359235) (lf 8190984947447971807240) (lf 6644359235) (lf 6644359235)) (node (lf 195719646969892) (lf 828753600967917590) (lf 195719646969892) (lf 195719646969892)) (lf 3473749))) (node (node (node (lf 2483200005) (lf 981870490002604060) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331913224) (lf 1116987273641803820) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6107553867) (lf 7305703361494888349704) (lf 6107553867) (lf 6107553867)) (node (lf 2023651) (lf 882806693040783396) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 954873081494143048) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 981894675970048072) (lf 12953460911) (lf 12953460911)) (node (lf 51132995625029) (lf 765688905285763084) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260675) (lf 1071965575314260038) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 774704904928591900) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548461) (lf 675621316220600340) (lf 1548461) (lf 1548461)) (node (lf 999919527894007962) (lf 738671709728833556) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244337)) (node (node (lf 12819095707) (lf 105560230330408) (lf 12819095707) (lf 12819095707)) (node (lf 5704851525) (lf 5682272789415183171592) (lf 5704851525) (lf 5704851525)) (node (lf 131407143297191) (lf 7969876227838769135638) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 319495) (lf 126450682626059) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 8486457137089800208438) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6241689613) (lf 7305793433487435923464) (lf 6241689613) (lf 6241689613)) (node (lf 8523800631) (lf 891802893152731172) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1035944469373550603) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 1035944469373567060) (lf 20669939732) (lf 20669939732)) (node (lf 121510330671253) (lf 7674728317161321299980) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 936857581124190278) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323024916) (lf 8043681221830785957916) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953575583) (lf 134702523777060) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418639) (lf 7969876226739257507860) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 11476967587) (lf 7114244136) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 693629111553441800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047028777) (lf 6272631660065350516762) (lf 7047028777) (lf 7047028777)) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 7379562415175108132908) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 6272631650169745866760) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 108863999754272) (lf 17114718383) (lf 17114718383))) (node (node (lf 352267) (lf 94567328989228) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 8486403099391829803072) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 666609712812425228) (lf 16040730831) (lf 16040730831)) (node (lf 136905573990584) (lf 7969885243834116915238) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1144040757645852758) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 6125012668180596998164) (lf 5973401673) (lf 5973401673)) (lf 3490077)) (node (node (lf 15944730714125) (lf 1035913683316555804) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 5460866824533992112136) (lf 106115691389105) (lf 106115691389105)) (node (lf 14765719760) (lf 891795194289324054) (lf 14765719760) (lf 14765719760)) (lf 3440973))) (node (node (node (lf 1335435) (lf 774704900767711243) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 7453232278088559411208) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 774704907278172292) (lf 900825487919087680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 981890278997311552) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7969669056758351577100) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 936845486496284720) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670547) (lf 954848888546983964) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819341467) (lf 134702523547656) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825608357357895706) (lf 882786895388737556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195179)) (node (node (lf 1302559) (lf 954863182198259752) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 666607513789169672) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 855785094336987158) (lf 61029942616103) (lf 61029942616103)) (lf 3408215))) (node (node (node (lf 11074084997) (lf 1116978478823964700) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 864791189785149494) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981897982089117834) (lf 792708308187611144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 101166076461092) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 981894675969933323) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1144024264971305032) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 6272631652368769122316) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 972891881070067792) (lf 3449251) (lf 3449251))) (node (node (lf 100066162565254) (lf 7822239228152575868956) (lf 100066162565254) (lf 100066162565254)) (node (lf 12684992669) (lf 134702523645972) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 747678908983590932) (lf 6241869853) (lf 6241869853)) (lf 3391797)) (node (node (lf 14966841503) (lf 1035937872303685672) (lf 14966841503) (lf 14966841503)) (node (lf 116561655931074) (lf 6272568599774962565128) (lf 116561655931074) (lf 116561655931074)) (node (lf 1071983720075411622) (lf 7969885235038023893014) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391845))) (node (node (node (lf 1368199) (lf 136347495235595) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 981884780365398070) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495245658788495372) (lf 8191237149027105013768) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 17114800375) (lf 1071946878650482724) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 1117009265149542484) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 8486484175180238897236) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 909804097522712588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 10404098780955983101962) (lf 9371846795140289593372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 1103489672254357546) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 7969885233938512265236) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3547567)) (node (node (lf 12013854883) (lf 119853881704488) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 6493947543058389352456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000575549514) (lf 7453232287984164061210) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 9150449846254446313516) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960209) (lf 122058139484192) (lf 16040960209) (lf 16040960209))) (node (node (lf 1400971) (lf 900819990092513334) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 954868679890862144) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 6493920523659648335884) (lf 14966972615) (lf 14966972615)) (node (lf 1007709) (lf 909828291207708714) (lf 1007709) (lf 1007709))) (node (node (lf 12013723795) (lf 1117019159478976523) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9150621008329054142554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 7305604288900155785236) (lf 8120901717) (lf 8120901717)) (lf 3244321)) (node (node (lf 10477894764999764770828) (lf 9372062967922403770396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624304816) (lf 6051162634893771505672) (lf 106115624304816) (lf 106115624304816)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 1597603) (lf 900805696441352220) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 94565114232876) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 747672311913824264) (lf 119311039013001) (lf 119311039013001)) (node (lf 811091) (lf 828755800930730020) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 981890277923356683) (lf 647179) (lf 647179)) (node (lf 35737416605737) (lf 1144019866924957760) (lf 35737416605737) (lf 35737416605737)) (node (lf 102157552558725185994768402) (lf 7010456379322219577356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140204310257855) (lf 104465953521726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 116558702747794) (lf 85769020833820) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819194011) (lf 134699302060040) (lf 12819194011) (lf 12819194011)) (node (lf 121510733373595) (lf 972858889278324756) (lf 121510733373595) (lf 121510733373595)) (lf 3375405)) (node (node (lf 6375612447) (lf 100062672109608) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 828743704423596040) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 999900282413105174) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 105562176487464) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 900819986804178998) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 909828288926007304) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 855774096133701668) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 109958276907019) (lf 1433759) (lf 1433759)) (node (lf 417827) (lf 9371927884122838220872) (lf 417827) (lf 417827)) (node (lf 12544182333624451366932) (lf 7453232280287582666764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761))) (node (node (lf 5972877333) (lf 7379562406379015110684) (lf 5972877333) (lf 5972877333)) (node (lf 69823350956079) (lf 134700107366420) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810651) (lf 891813891221798932) (lf 1810651) (lf 1810651)) (lf 3522869)) (node (node (lf 1335331) (lf 116554004594728) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 7231799291609604079624) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121032807) (lf 7969930271034297679894) (lf 8121032807) (lf 8121032807)) (lf 3539301))) (node (node (node (lf 4899086345) (lf 139647305891880) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577741) (lf 1144014369366655030) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (node (lf 17114783927) (lf 7969786164642314584102) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 126450683002891) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 1035944469642133588) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 675621310113693716) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 87421711769747) (lf 954848890023739420) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 16443179112) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 8191264177221939052564) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7969687068957837836296) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 7674611231267590848538) (lf 1941677) (lf 1941677)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 8486403088396713525292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745161) (lf 8191093033839028895752) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973843152) (lf 999906875724562464) (lf 15973843152) (lf 15973843152))) (node (node (lf 3020136461) (lf 100064618528822) (lf 3020136461) (lf 3020136461)) (node (lf 11879702699) (lf 9150539929242110165056) (lf 11879702699) (lf 11879702699)) (node (lf 1513254010252492816) (lf 7305577262904345001996) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007229) (lf 909828291610361904) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 136348770959466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9372063002007264231514) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 8191048004439824875540) (lf 136903762026697) (lf 136903762026697)) (lf 3227943)) (node (node (lf 10478164982626875768844) (lf 954857684640038952) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 7010393326728413020168) (lf 4765294659) (lf 4765294659)) (node (lf 7046996005) (lf 7231862349700968775702) (lf 7046996005) (lf 7046996005)) (lf 3277139))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 981879283881033772) (lf 57727649128485) (lf 57727649128485)) (node (lf 972888033719779464) (lf 7305676339897124077576) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 7453277329477995986980) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 1116998270033264704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 8486457146985404858440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 7969687071156861091852) (lf 14698569923) (lf 14698569923)) (node (lf 140204243140798) (lf 972885284000301124) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 104466222497946) (lf 1103466580496564236) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253867210) (lf 6493992585651732906004) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506477)) (node (node (lf 4228112407) (lf 954868679756480552) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 7674512142180183867400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 8191210135125922136086) (lf 131407143526567) (lf 131407143526567)) (lf 3539291))) (node (node (node (lf 7231862348606289805445) (lf 109960491499560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 9150485880549023481910) (lf 26941055082509) (lf 26941055082509)) (node (lf 5033730061) (lf 101164197412872) (lf 5033730061) (lf 5033730061)) (node (lf 8121147479) (lf 882795693897973796) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 116557292945492) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1117002666804592712) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 7453277316283856453644) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217))) (node (node (lf 2214764553) (lf 8486367050803601473564) (lf 2214764553) (lf 2214764553)) (node (lf 96114251527134608588390430) (lf 134700241584150) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810589) (lf 101165002719252) (lf 1810589) (lf 1810589)) (lf 3522871)) (node (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 7969669054559328321544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 747682203089240090) (lf 66527500754985) (lf 66527500754985)) (lf 3359083))) (node (node (node (lf 900799099506311300) (lf 900814492802809900) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 9371927874227233570870) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 8191264170624869285896) (lf 6375989323) (lf 6375989323)) (node (lf 66528440295513) (lf 891813892429758502) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14027202705) (lf 136347495612427) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 1144030862041235540) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 828744804740546580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073)) (node (node (lf 120407060603027) (lf 1035913683047989276) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 1103496271069052996) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967087321) (lf 972858890352525332) (lf 14967087321) (lf 14967087321)) (lf 3457353)) (node (node (lf 3020234789) (lf 1144050653250650152) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 792708304429383688) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 882795691481792544) (lf 69826438324271) (lf 69826438324271)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 11544076450) (lf 819749697295401004) (lf 11544076450) (lf 11544076450)) (node (lf 48933166964745) (lf 999873890375434248) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 909818389160312864) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 1035922479140667403) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 7822320312737077985344) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1071931485487693832) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437720) (lf 101166210678822) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570207763) (lf 119853881704459) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 1144034160575987798) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 675621314945531924) (lf 66526426882133) (lf 66526426882133)) (lf 3326235)) (node (node (lf 1286173) (lf 981870487788011548) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1103496271203270726) (lf 175926223028256) (lf 175926223028256)) (node (lf 14899970264) (lf 747680004065984534) (lf 14899970264) (lf 14899970264)) (lf 3342667))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 8043735273822407524396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7010510420318724866056) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 108858631045152) (lf 1007735) (lf 1007735))) (node (node (lf 702640716170477700) (lf 1116992772475125814) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226795) (lf 1116998268757917760) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 666609717644263436) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 882802290967740464) (lf 2089087) (lf 2089087))) (node (node (lf 5704491029) (lf 819740897712603164) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 1103463281693196296) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 765693303332274196) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 990895282651873420) (lf 1116987273641295912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6644392003) (lf 630578721601978376) (lf 6644392003) (lf 6644392003)) (node (lf 195720049623076) (lf 7010510428015306260502) (lf 195720049623076) (lf 195720049623076)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1035913683047514123) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1144008871808679980) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 7453277314084833198088) (lf 6107521091) (lf 6107521091)) (node (lf 2023635) (lf 909828290805055524) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 109960223178824) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1035937872303800392) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995624981) (lf 855760899175350284) (lf 51132995624981) (lf 51132995624981)) (node (lf 3293443) (lf 936859785516154954) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 9150359765465805717532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548445) (lf 693635714730115092) (lf 1548445) (lf 1548445)) (node (lf 1810525) (lf 828753600833699860) (lf 1810525) (lf 1810525)) (lf 3309873)) (node (node (lf 14966579355) (lf 954873077803057192) (lf 14966579355) (lf 14966579355)) (node (lf 598085) (lf 675614713043927048) (lf 598085) (lf 598085)) (node (lf 135805189808295) (lf 8191237156723686408214) (lf 135805189808295) (lf 135805189808295)) (lf 3342687))) (node (node (node (lf 581639) (lf 126453166161960) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 954863183674900534) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495245659191197764) (lf 7453367386077380771848) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7986798679) (lf 7674755351953225105444) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 116555346771979) (lf 2214731785) (lf 2214731785)) (node (lf 169328146415636) (lf 116555346788436) (lf 169328146415636) (lf 169328146415636)) (node (lf 9003002018649834406084) (lf 882782499758440460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275651919880) (lf 8486403079600620503068) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114341567) (lf 101166076616740) (lf 17114341567) (lf 17114341567)) (node (lf 12913148743045081579550) (lf 882786897804951572) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 12013838499) (lf 136347495612456) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 6051225685288554807304) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 7231862351899992031258) (lf 66527500509225) (lf 66527500509225)) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 11544076420) (lf 7822284272944942678060) (lf 11544076420) (lf 11544076420)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 111063023042592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 614411) (lf 1116987274648551468) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 900825485704495168) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 7969930279830390702118) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 126450951569419) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 136347495776342) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 6272586620770541846548) (lf 8120901719) (lf 8120901719)) (lf 3522845)) (node (node (lf 51129237069837) (lf 9150620974244193681436) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557171377) (lf 5534653800828964536328) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 972859988789952534) (lf 1859683) (lf 1859683)) (lf 3457357))) (node (node (node (lf 1597579) (lf 819740897712504843) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 9371900847131911159852) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 7674593206973476683784) (lf 119311039013061) (lf 119311039013061)) (node (lf 1007715) (lf 7305658340891777351716) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 954868679756480523) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 6051225687487578062860) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902398014) (lf 882809992917844030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670533) (lf 85767678656540) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685041819) (lf 1103489669972656136) (lf 12685041819) (lf 12685041819)) (node (lf 104576584816600607743361050) (lf 891794094777696276) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244331)) (node (node (lf 2214846491) (lf 100061329932328) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 6051198663690790535176) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 891813891356016662) (lf 57731273252903) (lf 57731273252903)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 1144000075715018763) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8486367065097252634678) (lf 11745468587) (lf 11745468587)) (node (lf 113263322349706) (lf 855785093397463048) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 1071957877390688292) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 981894679258415176) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 8486484168583169130568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51132995510293) (lf 828752500785184780) (lf 51132995510293) (lf 51132995510293)) (node (lf 3514795) (lf 114361558171728) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 819740899860201500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1103486372243030036) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 7674638249566820237332) (lf 761941) (lf 761941)) (lf 3424565)) (node (node (lf 2214846493) (lf 109958276907048) (lf 2214846493) (lf 2214846493)) (node (lf 954873085387358340) (lf 6493929528659879837704) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 8191246163922941165590) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424613))) (node (node (node (lf 1630343) (lf 136348770959400) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 1035927976699150390) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495245659191148556) (lf 882780300735184904) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16712130791) (lf 828755801064947750) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 119852807929863) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 981901274113589332) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 8781559983183671934988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223)) (node (node (lf 85232590831888008332066826) (lf 954848888681562140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 108864000188486) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 8191246162823429537812) (lf 14967070927) (lf 14967070927)) (lf 3359043)) (node (node (lf 15235080355) (lf 1117012562409111592) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 7305604282303086018568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355992209000575549482) (lf 6494019610548032061466) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 7822320301741961707564) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333810761) (lf 7453223270889304653832) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960177) (lf 130854232637472) (lf 16040960177) (lf 16040960177))) (node (node (lf 1663115) (lf 954863185621057590) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8043735284817523802176) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 828743704692031500) (lf 16040714439) (lf 16040714439)) (node (lf 25502367836) (lf 972878685991010346) (lf 25502367836) (lf 25502367836))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371981937213971415130) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 7453178241490100633620) (lf 8120901705) (lf 8120901705)) (lf 3326241)) (node (node (lf 10478164982626875818004) (lf 819749693805658152) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115624272048) (lf 6124949611188743929864) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 6493992586751244533782) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 900805696709787676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1116987273641639980) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211819716) (lf 8781397851398063046664) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811059) (lf 7453250307880231714852) (lf 811059) (lf 811059))) (node (node (lf 385031) (lf 105562176831552) (lf 385031) (lf 385031)) (node (lf 26941055115281) (lf 9372062987713613070400) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698586323) (lf 7231817308207136849932) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 891820490707484740) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 116558232961156) (lf 1116978477548240924) (lf 116558232961156) (lf 116558232961156)) (node (lf 12013887643) (lf 74775045931016) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066955) (lf 999880487445200916) (lf 122610245066955) (lf 122610245066955)) (lf 3391789)) (node (node (lf 2080595991) (lf 1116992771199516712) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 101165136936982) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 105557411561483) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8043681236124437119030) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436432453) (lf 936849886690279432) (lf 5436432453) (lf 5436432453)) (node (lf 2023543) (lf 7305793448880598712356) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 1695903) (lf 1695903)) (node (lf 417811) (lf 1035937872572366920) (lf 417811) (lf 417811)) (node (lf 12544200348022960848916) (lf 828755799320117260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529))) (node (node (lf 2214780937) (lf 7822284264148849655836) (lf 2214780937) (lf 2214780937)) (node (lf 69823350956063) (lf 1103472078725873686) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 909828289731313684) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 2617548835) (lf 981901273039798312) (lf 2617548835) (lf 2617548835)) (node (lf 116561655931012) (lf 7305586267904576503816) (lf 116561655931012) (lf 116561655931012)) (node (lf 7047274569) (lf 972859989864153110) (lf 7047274569) (lf 7047274569)) (lf 3359079))) (node (node (node (lf 4899282953) (lf 819749699509993516) (lf 4899282953) (lf 4899282953)) (node (lf 103915460010125) (lf 8486484158687564480566) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 792724800862027814) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 126453166162006) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150621005030519259220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 6051207677487115059220) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 10671595675) (lf 9150539909450900865052) (lf 10671595675) (lf 10671595675)) (node (lf 17114325167) (lf 1103489673596534846) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 909808495569223700) (lf 17114587295) (lf 17114587295)) (lf 3260743)) (node (node (lf 3020202019) (lf 1144040757645852712) (lf 3020202019) (lf 3020202019)) (node (lf 44535120453701) (lf 8191047997842755108872) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 8191210137324945391642) (lf 1957999) (lf 1957999)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 900814490588217388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527523827993837576) (lf 738665112659066888) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973843120) (lf 107759119400992) (lf 15973843120) (lf 15973843120))) (node (node (lf 80999653353768227677749252) (lf 981884780365135883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 9371900858127027437632) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 7453151215494289850380) (lf 14027448521) (lf 14027448521)) (node (lf 1941725) (lf 101166881767472) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 139646433312779) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1117019159479009382) (lf 12886417590) (lf 12886417590)) (node (lf 16711885001) (lf 693635713455046676) (lf 16711885001) (lf 16711885001)) (lf 3260711)) (node (node (lf 86322065875085) (lf 94563771711528) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 7305541231908302716936) (lf 5570601027) (lf 5570601027)) (node (lf 195720049868868) (lf 7969732112650693017622) (lf 195720049868868) (lf 195720049868868)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 85767678558219) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9150566939844758159404) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211819656) (lf 7453250292487068925960) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007267) (lf 7674638258362913259556) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 1144019866924613643) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 954873079279550536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 8781343810401557757964) (lf 14698569875) (lf 14698569875)) (node (lf 140203706269886) (lf 909835988728627270) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5838725143) (lf 774704903586414620) (lf 5838725143) (lf 5838725143)) (node (lf 103366039781530) (lf 134702523580428) (lf 103366039781530) (lf 103366039781530)) (node (lf 999920078253867162) (lf 7231862348601457147924) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522861)) (node (node (lf 6375596055) (lf 105558888153128) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7969660047360073564168) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 855766399552307222) (lf 127008828350631) (lf 127008828350631)) (lf 3162463))) (node (node (node (lf 1105927) (lf 116557292929064) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 9371846809433940754486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6241738765) (lf 1071957875511640072) (lf 6241738765) (lf 6241738765)) (node (lf 8121147447) (lf 7453376408669798318116) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 116554004594699) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 1144024264971468872) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 882806691430170636) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 936856481612562500) (lf 3178765) (lf 3178765))) (node (node (lf 5972959253) (lf 9150449837458353291292) (lf 5972959253) (lf 5972959253)) (node (lf 11732696719070564040734) (lf 134701180551200) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832803997) (lf 7305793440084505690132) (lf 14832803997) (lf 14832803997)) (lf 3244351)) (node (node (lf 3422871587) (lf 1144030862041055272) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 765696601867157530) (lf 57731273269289) (lf 57731273269289)) (lf 3391851))) (node (node (node (lf 900799099506311300) (lf 954857684640038923) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 9150620988537844842550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 7969930263337716285448) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264484952) (lf 909828290939273254) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 936845489248239752) (lf 136348770959446) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091751) (lf 9372062998708729348180) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 7305586274501646270484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195163)) (node (node (lf 14698127515) (lf 85769021210652) (lf 14698127515) (lf 14698127515)) (node (lf 9371810785588483047582) (lf 1103500669115629636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967087313) (lf 999880488116797460) (lf 14967087313) (lf 14967087313)) (lf 3490121)) (node (node (lf 335909) (lf 7084369473998944649260) (lf 335909) (lf 335909)) (node (lf 48933703852103) (lf 101164196823048) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 909817289648668704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 9150404810258172526636) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 74773770272776) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 972874282441244704) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 1035922481624170540) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 900825484362317888) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 5534689831825006821388) (lf 14027448519) (lf 14027448519)) (node (lf 136905708437688) (lf 1071957877524906022) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 126450951569494) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 693635708623208468) (lf 5973401685) (lf 5973401685)) (lf 3375389)) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 134704133898320) (lf 175926222913568) (lf 175926222913568)) (node (lf 14899970256) (lf 101165136347158) (lf 14899970256) (lf 14899970256)) (lf 3375437))) (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 8486457131592242069548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013063) (lf 7231871349203642138632) (lf 119311039013063) (lf 119311039013063)) (node (lf 974947) (lf 118754235842592) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 900825487650652224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 1144019866924793920) (lf 16040452267) (lf 16040452267)) (node (lf 14027399313) (lf 8781316788803793485836) (lf 14027399313) (lf 14027399313)) (node (lf 69826438225983) (lf 7674737344151785357360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 696341) (lf 864776894657396764) (lf 696341) (lf 696341)) (node (lf 16644571321) (lf 666607519896076296) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 101165002129428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457321)) (node (node (lf 8117414155484147122316) (lf 1144008871808172072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97322144410151951708749891) (lf 5534689829625983565832) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 7969741119849947774998) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 85769020735499) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 9372062976718496792620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7181393995) (lf 7969786148149640167432) (lf 7181393995) (lf 7181393995)) (node (lf 2023603) (lf 936849888569327652) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 109960491614280) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 109958277021768) (lf 12953460909) (lf 12953460909)) (node (lf 51133264076869) (lf 909804095509102604) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 86871553228934) (lf 9371720694350722990108) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559213) (lf 1103472078591655956) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 7453232284685629177876) (lf 6241869909) (lf 6241869909)) (lf 3326257)) (node (node (lf 12819095703) (lf 109956934729768) (lf 12819095703) (lf 12819095703)) (node (lf 5704851525) (lf 6051207670890045292552) (lf 5704851525) (lf 5704851525)) (node (lf 1108016365720846534) (lf 882787997316579350) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3514795))) (node (node (node (lf 1122439) (lf 9329000488) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 9150539923744552026166) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094292082700) (lf 7674728314962298044424) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7986798647) (lf 936838889426518052) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 116557561544788) (lf 3288473609) (lf 3288473609)) (node (lf 20669825044) (lf 1117009263874195540) (lf 20669825044) (lf 20669825044)) (node (lf 9003002018649834406036) (lf 7674737324360576057356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 7969930299621600002122) (lf 3244303) (lf 3244303))) (node (node (lf 1261056276323008520) (lf 900805694495195164) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691372703) (lf 1103489671851704356) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 7453376399873705295892) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440961)) (node (node (lf 15235063971) (lf 139646433148968) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 6125012661583527231496) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757367775272) (lf 7453223280784909303834) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 864785692227010604) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 828752500516749320) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 114361557975072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 9150485886046581620800) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (node (lf 1007723) (lf 828759099868315690) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 126453166194790) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 139646433312854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 828747003763834900) (lf 66526426865737) (lf 66526426865737)) (lf 3178785)) (node (node (lf 18143888187405) (lf 1116978477548781596) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118384) (lf 5682227753418909384712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843875) (lf 999881586956828694) (lf 843875) (lf 843875)) (lf 3490125))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 981879282807259180) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 7969741112153366380552) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007699) (lf 7969741127546529169444) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 105558888153099) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 6125012663782550487052) (lf 6107603027) (lf 6107603027)) (node (lf 115457101795695841518534718) (lf 891817192172601406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85771907383428) (lf 981870486713860124) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 1103496267042521096) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825607806998102042) (lf 909808493555613716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309867)) (node (node (lf 2214846487) (lf 981884780365135912) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 6124985639985762959368) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 936849887629803542) (lf 61029808365607) (lf 61029808365607)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 864791191127326774) (lf 11611234467) (lf 11611234467)) (node (lf 119860593516682) (lf 882806691161735176) (lf 119860593516682) (lf 119860593516682)) (node (lf 1108019663920054450) (lf 7305766427282834440228) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433735) (lf 1035937874518523976) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 981894677043822664) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731908) (lf 7453223273088327909388) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3547567) (lf 118759604682840) (lf 3547567) (lf 3547567))) (node (node (lf 2214780949) (lf 819740901202378780) (lf 2214780949) (lf 2214780949)) (node (lf 35738356211743) (lf 1103490770289606676) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820701) (lf 8191147083631627206676) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 4362346525) (lf 1117002666804314152) (lf 4362346525) (lf 4362346525)) (node (lf 109964384813188) (lf 828744803935240200) (lf 109964384813188) (lf 109964384813188)) (node (lf 1108016365720617126) (lf 891795196571336726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457381))) (node (node (node (lf 1122313) (lf 139647037456424) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 100062672371766) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 119856096297046) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 9150566961834990714964) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 936825695286984716) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 10404368998033204142090) (lf 8043735265026314502172) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 134704671424600) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 891794097059708948) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 12013887651) (lf 1144034160575987752) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 7453178234893030866952) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355992209000575352874) (lf 7231889373497756303386) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 900814489246040108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 7674584199774221926408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040730801) (lf 891820483057057824) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155085) (lf 954863182198259723) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8486457142587358347328) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7010429357724455305228) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 101166479114282) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1117012562409242714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 7674539170375017906196) (lf 14564368585) (lf 14564368585)) (lf 3162407)) (node (node (lf 10478164982626875817996) (lf 864785690750451752) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115490054320) (lf 6272523563778688778248) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007331) (lf 828752501456273430) (lf 15504007331) (lf 15504007331)) (lf 3293521))) (node (node (node (lf 872488965) (lf 954848891969896476) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1144008871808516140) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 6494019600652427411464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 679987) (lf 828759099465662500) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 105560230330379) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 954873077937373256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 7305604284502109274124) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271902) (lf 909834889216999492) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 954848892909928580) (lf 1144000075715117084) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222563498) (lf 1103463281961631756) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066907) (lf 81370840039444) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 4228112411) (lf 1144014369366392872) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1071957876451164182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 105562444922920) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8486403093894271664182) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436432397) (lf 972878683709308936) (lf 5436432397) (lf 5436432397)) (node (lf 8523817079) (lf 7453367401470543560740) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 1117002668079775816) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 9150620998433449492552) (lf 1499315) (lf 1499315)) (node (lf 12544200349672429617172) (lf 7453250294686092181516) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227913) (lf 7969885260326791331908) (lf 3227913) (lf 3227913))) (node (node (lf 5972959255) (lf 864776896133988380) (lf 5972959255) (lf 5972959255)) (node (lf 69823216672815) (lf 134702523662358) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853149) (lf 936849887495585812) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 2885984291) (lf 1035944469373550632) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 7453160220494521352200) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274537) (lf 8781623039076013375510) (lf 7047274537) (lf 7047274537)) (lf 3424615))) (node (node (node (lf 79791760605864921497911300) (lf 864785690750451723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 981884781439172662) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 891787499989942280) (lf 7449747535) (lf 7449747535)) (node (lf 1144050661371723958) (lf 855785095410728998) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 11879456905) (lf 7114244107) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091763) (lf 9371981933915436531796) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 6124994653782087483412) (lf 65426780905495) (lf 65426780905495)) (lf 3326231)) (node (node (lf 120407194837147) (lf 9371900838335818137628) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 1103490773510832196) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 7969930269934786052116) (lf 140202699612319) (lf 140202699612319)) (lf 3293511)) (node (node (lf 303139) (lf 136347495776296) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 738665108095631368) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 747687700647411744) (lf 69826438324327) (lf 69826438324327)) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9150485875051465343020) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485861384) (lf 6272640657369000624136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857723101360) (lf 936857579513495584) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 86321394720901) (lf 1035927976698888203) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 981890277923536960) (lf 12819243183) (lf 12819243183)) (node (lf 14027448521) (lf 7674512144379207122956) (lf 14027448521) (lf 14027448521)) (node (lf 1941693) (lf 7305793455477668479024) (lf 1941693) (lf 1941693))) (node (node (lf 172051) (lf 1144050653250650123) (lf 172051) (lf 172051)) (node (lf 136352328261814) (lf 9372063008604333998182) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 8781343814799604269076) (lf 136354006204616) (lf 136354006204616)) (lf 3309863)) (node (node (lf 846763051944411276) (lf 981879282806915112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (node (lf 195720049868836) (lf 738672809240461334) (lf 195720049868836) (lf 195720049868836)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 85771235803164) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 9371927868729675431980) (lf 57727649128457) (lf 57727649128457)) (node (lf 972891882211803272) (lf 8191120055436793167880) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2007251) (lf 7969786163542802956324) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 954873081225707592) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 9150539933640156676168) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 738667307118886924) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 936857586492899398) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 8043555121041219354652) (lf 5838921751) (lf 5838921751)) (node (lf 104465551409306) (lf 1103489670241091596) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253801626) (lf 7453223277486374420500) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178801)) (node (node (lf 6375858207) (lf 981890277923356712) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 8191020976244990836744) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 7305793441184017317910) (lf 135805726941383) (lf 135805726941383)) (lf 3244383))) (node (node (node (lf 73735) (lf 9060401192) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 954863182332723254) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6241787973) (lf 7231979435594699227144) (lf 6241787973) (lf 6241787973)) (node (lf 8523800679) (lf 7674737337554715590692) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 981901273039798283) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 9372062992111659581512) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 909828289194442764) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 972885278631592004) (lf 3195149) (lf 3195149))) (node (node (lf 5972860937) (lf 7822320292945868685340) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 16443179040) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 6644097059) (lf 119852807929896) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 675614717875765256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032777) (lf 855768595756744730) (lf 8121032777) (lf 8121032777)) (lf 3441003))) (node (node (node (lf 109960357789828) (lf 954857688331354156) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486540) (lf 1116992771199942710) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 936823496263729160) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 936849888703545382) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1204243) (lf 139646433148935) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1035947767908483158) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 7674521155976508391444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244315)) (node (node (lf 14698143899) (lf 1116978477548617756) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 1103503967650562116) (lf 1581121) (lf 1581121)) (node (lf 14967054545) (lf 7010456384819777716246) (lf 14967054545) (lf 14967054545)) (lf 3195211)) (node (node (lf 368677) (lf 7822239236948668891180) (lf 368677) (lf 368677)) (node (lf 57729796874311) (lf 882780298318970888) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 972867685371379744) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424633))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 11074289796) (lf 9371765739143089799212) (lf 11074289796) (lf 11074289796)) (node (lf 48933703852101) (lf 6125057697579801018376) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718415) (lf 104465953177632) (lf 17114718415) (lf 17114718415))) (node (node (lf 221195) (lf 94565113888779) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8043681241621995257920) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 5682263784414951669772) (lf 14966989007) (lf 14966989007)) (node (lf 1121531563521802424) (lf 7969876236634862157862) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1117012563684425818) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 1117019159478976598) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 6051225691885624573972) (lf 66526426882121) (lf 66526426882121)) (lf 3440925)) (node (node (lf 18143888236557) (lf 9371927859933582409756) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 134704670769240) (lf 106115691421873) (lf 106115691421873)) (node (lf 14899937488) (lf 882787994900365334) (lf 14899937488) (lf 14899937488)) (lf 3391821))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 954857686116761644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931))) (node (node (lf 774704907479523466) (lf 900825483422728203) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226791) (lf 8486484164185122619456) (lf 12819226791) (lf 12819226791)) (node (lf 1712273) (lf 6051207673089068548108) (lf 1712273) (lf 1712273)) (node (lf 14093884496544902529118) (lf 891809490222497840) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704491029) (lf 900805692213231644) (lf 5704491029) (lf 5704491029)) (node (lf 12819341483) (lf 1103472077786349576) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608357357961242) (lf 855765297221861396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522857)) (node (node (lf 990895282651824268) (lf 900819985864507432) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13356277955) (lf 5682263782215928414216) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7969786155846221561878) (lf 61029942616135) (lf 61029942616135)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1116978477548142603) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 7822284278442500816950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 8191147077034557440008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 972878685588357156) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 981894678989979720) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 1117002666804428872) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 972854491231813644) (lf 51133264076821) (lf 51133264076821)) (node (lf 3350935) (lf 111063023288394) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 7379517370382741323804) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559197) (lf 1103473178103300116) (lf 12953559197) (lf 12953559197)) (node (lf 761947) (lf 7969741118750436147220) (lf 761947) (lf 761947)) (lf 3375413)) (node (node (lf 14966579351) (lf 981894675969933352) (lf 14966579351) (lf 14966579351)) (node (lf 696389) (lf 6124994647185017716744) (lf 696389) (lf 696389)) (node (lf 1108016365720846502) (lf 7674737329858134196246) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 9371900852629469298742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495245659191197708) (lf 7969876220142187741192) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7986667575) (lf 999889284209819684) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1117009263874179083) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1144030862041071700) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 891789699013197836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 972891875701358672) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 134702523793446) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357382309134366) (lf 7674737328758622568468) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522881)) (node (node (lf 11476983971) (lf 1035947767908483112) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 6272586614173472079880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 828753601236353050) (lf 61030076604459) (lf 61030076604459)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 8486367059599694495788) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933166948361) (lf 7231862342004387381256) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 118759604551712) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 9371846814931498893376) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 7453277332776530870314) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 1117019159478976519) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1035947768177016922) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 7010456383720266088468) (lf 5973385289) (lf 5973385289)) (lf 3211553)) (node (node (lf 51129505521677) (lf 1144000075715657756) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624304824) (lf 630578716770140168) (lf 106115624304824) (lf 106115624304824)) (node (lf 876643) (lf 82470351667222) (lf 876643) (lf 876643)) (lf 3539277))) (node (node (node (lf 1597587) (lf 900805692213133319) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 1035922479141011500) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 8191102041038283653128) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007667) (lf 747687705076613156) (lf 1007667) (lf 1007667))) (node (node (lf 385035) (lf 105562445103168) (lf 385035) (lf 385035)) (node (lf 26941189365801) (lf 1116998268758081600) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107619411) (lf 6272586616372495335436) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388927) (lf 909831590682116158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954848892909928580) (lf 1035913683047612444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259547) (lf 1103500665089097736) (lf 12819259547) (lf 12819259547)) (node (lf 121510733439179) (lf 936830091722489876) (lf 121510733439179) (lf 121510733439179)) (lf 3326251)) (node (node (lf 4228128799) (lf 1035927976698888232) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 6493920521460625080328) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 972878684648833046) (lf 56631493189671) (lf 56631493189671)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 7822320307239519846454) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119860392116362) (lf 891813890416492552) (lf 119860392116362) (lf 119860392116362)) (node (lf 2040053) (lf 8191210142822503530532) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1035937872303685643) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 9150566955237920948296) (lf 450611) (lf 450611)) (node (lf 12544200349672429731860) (lf 828753600296828940) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 1071975470918910040) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 9150404801462079504412) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956087) (lf 1103503964429336596) (lf 69823350956087) (lf 69823350956087)) (node (lf 761885) (lf 882806691967041556) (lf 761885) (lf 761885)) (lf 3506485)) (node (node (lf 10625612834976808796176) (lf 1144024264971190312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954873085387358340) (lf 7010438362724686807048) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870067985174806694) (lf 7969903249436533407766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533))) (node (node (node (lf 4899020805) (lf 139646432772107) (lf 4899020805) (lf 4899020805)) (node (lf 97318390243469) (lf 1116992771199778870) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 7305703377987562766374) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 126452897726550) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 9371927890719907987540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 5682272796012252938260) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 10404368998033136959498) (lf 8486457122796149047324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 122058139721822) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 7674755343157132083220) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 15235113123) (lf 126450951569448) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 7674539163777948139528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355992207350703931434) (lf 7305676349792728727578) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8043681230626878980140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 7969732104954111623176) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906513073) (lf 936856480001851424) (lf 15906513073) (lf 15906513073))) (node (node (lf 24740957921293) (lf 954863185889493046) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600047) (lf 954868681233039424) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 909820590197129258) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 136347495776267) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1144034160576118874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 7969687075554907602964) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 900814488306286632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 6493884492663606050824) (lf 1597507) (lf 1597507)) (node (lf 126459072495778) (lf 7010501420816051503126) (lf 126459072495778) (lf 126459072495778)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 954848888546885643) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 8486484153190006341676) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 828755799051681800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13651140118577370775602) (lf 7305703376888051138596) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647215) (lf 1116998268757737483) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 8043735289215570313288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 7453178237092054122508) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271870) (lf 936856486981271620) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 116558702747780) (lf 7379472334386467536924) (lf 116558702747780) (lf 116558702747780)) (node (lf 104466222563482) (lf 666609718919331852) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245001371) (lf 1071938082556870676) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 6375596059) (lf 900825483422728232) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 7305766419586253045782) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 109960223064104) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 900819988146356278) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241738821) (lf 999900281473581064) (lf 6241738821) (lf 6241738821)) (node (lf 8121147495) (lf 7674728330355460833316) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 1144024265575612488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 9371981927318366765128) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 828759097855049740) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 891820485338775620) (lf 3293449) (lf 3293449))) (node (node (lf 5972877321) (lf 8043645193033766928412) (lf 5972877321) (lf 5972877321)) (node (lf 11732417495893667069982) (lf 101165137092630) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810645) (lf 999900282278887444) (lf 1810645) (lf 1810645)) (lf 3424567)) (node (node (lf 6644080675) (lf 116555346772008) (lf 6644080675) (lf 6644080675)) (node (lf 56630687899719) (lf 7674521149379438624776) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 738675003700281370) (lf 66527500755017) (lf 66527500755017)) (lf 3309929))) (node (node (node (lf 79174032212100) (lf 900814488306286603) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 9150566945342316298294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 8781541966586139164680) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 136348502523990) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 1117009263874359380) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 6493929535256949604372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408153)) (node (node (lf 10537361555) (lf 981870486714236956) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833775) (lf 1103492972534120516) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144036915530023070) (lf 936830093333495828) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342663)) (node (node (lf 3020234789) (lf 139646433312808) (lf 3020234789) (lf 3020234789)) (node (lf 57729259987013) (lf 747672307484590088) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324303) (lf 101166075904032) (lf 69826438324303) (lf 69826438324303)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 9371846803936382615596) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 6494001586253917896712) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973613744) (lf 972886377069330464) (lf 15973613744) (lf 15973613744))) (node (node (lf 95118293082253) (lf 1035927979182309430) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1035933474257289280) (lf 16040468655) (lf 16040468655)) (node (lf 1712335) (lf 7969660049559096819724) (lf 1712335) (lf 1712335)) (node (lf 1810621) (lf 7453367408067613327408) (lf 1810621) (lf 1810621))) (node (node (lf 1946329107) (lf 1144050654123114616) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 1144050653250650218) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 738671705165398036) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 1035922479140667432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 7969624018563054534664) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648525766692) (lf 6494001593950499291158) (lf 1603338648525766692) (lf 1603338648525766692)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 981870486713761803) (lf 4630618117) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 9150620983040286703660) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 792723701350400036) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 954873077803057163) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 9371900862525073948744) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 747674506507845644) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 108864000032838) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 8486276978811053899804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581245) (lf 1103464382010146836) (lf 1581245) (lf 1581245)) (node (lf 990912328639266970) (lf 7969732111551181389844) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 10671579287) (lf 1035933474257109032) (lf 10671579287) (lf 10671579287)) (node (lf 565315) (lf 666607518621007880) (lf 565315) (lf 565315)) (node (lf 135805726941351) (lf 7674728322658879438870) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 188423) (lf 119852807553035) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 8043735279319965663286) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436383245) (lf 7453340364479616499720) (lf 5436383245) (lf 5436383245)) (node (lf 8523800663) (lf 7969885242734605287460) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 20669939748) (lf 981901273039814740) (lf 20669939748) (lf 20669939748)) (node (lf 119311307415701) (lf 7305793435686459179020) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 7969930297422576746566) (lf 3293453) (lf 3293453))) (node (node (lf 5972959241) (lf 900805693153017884) (lf 5972959241) (lf 5972959241)) (node (lf 12953575599) (lf 16442523680) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 7674728321559367811092) (lf 69825364451415) (lf 69825364451415)) (lf 3309887)) (node (node (lf 11208532131) (lf 126450683002920) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 8781325793804024987656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032745) (lf 972862187813208090) (lf 8121032745) (lf 8121032745)) (lf 3457387))) (node (node (node (lf 109960827576454) (lf 94563771711499) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709974640019669132) (lf 1144014369366818870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 972852293282758664) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 972878685722574886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 139646433148939) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 119853881704534) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 14698111123) (lf 1144000075715493916) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 134703328591940) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832836817) (lf 7969687076654419230742) (lf 14832836817) (lf 14832836817)) (lf 3260747)) (node (node (lf 303109) (lf 819749695953223724) (lf 303109) (lf 303109)) (node (lf 44535120453641) (lf 891787497707929608) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 90166933094432) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p32056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee032807a8d0b193c34246878c9e1a1a779c08f1de50606047818087d701ac1f543ed80d60fb281fc66b1ebd3c761d78f1c9e2701247894ee980d23ba281ecbb703122e727d1c0671f4540ee0438101030a05a2696c74d0e6f1fb439b419f868a09e20cec19f0d3e0672662ccc5030e061464d4cc5998a0624696503984560ada1f7c06b07dd3f7e377875a8ebf1f043af471d9fbe1c723c1c7610f0540de01783d0a06b023c0e1901ca06707ec781503183be0812817c0bf205b030c2bb4fbf87fa3efa815c6610d9d40a6152860ea04f0194024807a8dcf121c30e40b98dce02e27d2c04500ca3e92812c0491e75408e0228f3aa04303e424280d6a03f12bc784501d81f2406e24380d680ef008c00d80768103012c0405019892a161280bc445138d40560448f96a0273eac36846c580ba022c3628ffaa0231bec3b7500f891216127f8c39d1fe11c5638a80b89f330a347cc500d81f2402a404c76f0efb20243be500b81220a6406b46e180ba02e437088070da201d40018ff2a0130b1c06b500781e24012228c09308a14016034829b01ad400e1bf8950a003121c2bb4fff85d63e5a374c0b90dd21f043f485fc9ff711bc02e839d1ff53ff602e8ffb87fe0f6a372c0b90dca1b5403a46eb8dd602e27fcc6a506b53fc62f38446814702fc06280a28edb3fc43b64ff78dc202e27fac41709313fce10582168fe3203c3f886369fe3201c3c884989fdf014c0964fed858a0e427f5c37f05753fa635285fc8e2b1c5410c475d8fce1d72396c7c10e593f9e0838fe4828f019c0a34fe580ce071c0a24fe383c209f27f0c1071f391dde3b087769fbf1f043804fdd83c20802371c6e301713ea605c8fa902d13c4605c84991e221b827d8c1df1f613f6e33b83208287019c0e281429fb319dc1924f9380d23e4a122c08904893f5e15883849e7301940238f389fab0b1410043e780d612141d383e68dbf1cb43e086de9fa71ff43b24fd1824204944b84fcf853608827e6c67d1f971a4c3fd880f10191c963f687249f93019c08381468d971b2c3d14f9385363e4a7e3c6550cf91ec640787b08ffb1ffc3fe4fc58dd202e27e1c4a10b111e76407879c9f7716347c4c5d11e05206640d88191f113ede24480d69f3b019c0e28f9c8e331fdc38c4fb5838a0bf40a446d58fee1b520a4c06702913e5e02f80b91f6e04fa226c09308993e1616f8f850cf9029604680a48dbb202436e4f059f2e0ada367c6370d263c143f746ab8d9e1aaa7d9c7170e53202439447159f6a1c62363c0611f751b163bb80b90d8e1baa35ec7150e3a1af436286d10eea3eca7e0c6e501713ece7d980749f7f02e41ed86e50ee31fdc3b84fbd8e3a1f043ba4fbb83b2085a39fc39d09e60f8215ac09b056a1b74404873e9f73011c03b46ef8fee1bba7dbc6ef1f6b1fdc37247438d8a1d0a7d9c00507b53ec61538faf80d20bec11046ff8fce1bfa7d6c08d01453e867d087148df7202437d4fab900e1db27d4c6fb10121b8a7d3c0bf05953e9607780769f47041c0a146f18de21f9c38d4fa1900e1b427cfc6c50e391f6e40787da9f3b0bf40a1420b8e3a02e436286e88407080c00d820a9f3710bc03e4f9983b208527cbc0b90e7a201c3704f9580d20a9c7c9c1df044101f6032807c9f23137c0994f8f80d60e9c1f54079809601e277dc6a90d9f2064367880b90161a4a3acc6551df51b3630086b683d71b343ac41e983d207ac32646838c9e14643414f8d899e3e2e3d1867f0d971b2c4014f898caa1d2a7c3c2e11f0b1fec3a4c80f0e913e0e3fd867e9f030ab41c04f7f8cda193c18c86849efb19b432783190d0d3dee0f08f79809e08127bbc6610d551d4e40d87528e971a2c35546c98e960e0c36487649eeb206440d87469e3f0b843498f1f0e953dce24b86189ee304f417847f38fe618da7b7c7070f3f1ffc3cf47af8f5e206c3824f6d8cd21ada7b5c5711ea53da63a781650df31b2c37c4f678712187a7b2c79b1ec7206c3d74f618d3a0e427afc64f0d053d76364875705e11e9e40d87a69eb70cdc19c82db049d3d667a8864c9eaf1c1c7aac7ff0e953d4e16482c101ad3d46016802f0b2d3d3e0f782a5049d3d3609e84f89e970d1c3504f498542093a7a3c661069e0bba7a2c5011e8712ac2664f41803200bc1e541e383c6078419d4f3f866e0cec04881e10546093a79ec363066d3cee0328f3981ea01da79bc10b02593cd6049848b075e1142799cf3318f60ff46384f339e5631f42008c6e9e6304b401682069e5f0d0419d4f2d868a1a82795c41307f631d2794c06b07cd3c9e3b98f258fce1bc2791c0c9019e00ca790c6930f963c7e3ff881083cb078c0f2864c9e3b01ac24583e69e37125406b4f1980ca01da3ddc8070f751a2628d86889e2f193c3444f158c9e19a43434f1380ca03d403d4f11900e1e42224c09307521122787c065090a109c1f4407980ca03dc21680788893120c2244f0d890a109c1f34f0b8d260e04406880f0ec53c262a3868f088a3c1e29286930f5e3c1640d880a8bdb1a3c22285ec9e0719f42ce8f018ff61f2640787c89dff1a4c39b87ed10253bf63478547088a14aa24dc49b0946035a77dc67d0d523be63fc8ef79036206277ac6590a1619fa779c11703013bc632d867e9ddf12d425b80329ddb19fc775c62905bd3ba60f382a10451) (ReplayFast.packedGroup 6 0x43f6167834f05e143ee3cc87df0bdd43e63ec8730a1ef153c42150f58a5a157c47850f39dea23c2878c63505c13e362818f8ca1df0d2c19b50ed8aaa43923c2c7d90f0943ae1dd84e2a1d3021c04590bb095a1ecc3cf84cea1bb195433f5009896614e2232c4650f6a1f7c85f490b8c8614e244ec2bf201120961a086a088cb021c23284a91216209477e8900904b437423286430d6a181c8698825010612e444e844b0a79227632186b50c0e182435c81c121c11196043808b113a238485d84651201439e87186baa177151485d446588ca210c86e90d321cb05ec29d50e38c12181c870c0d72193129c2c24465913a238404580850a9a432424b84a1119e0f0423290d58f121e7c7a288f0a19f182406b50c9a1a643742c2489da1ba434c44e85849fa73f4c1c1489da192210c86e889d0d6a181c30486b921a6209404184a701ae07042a7853b21aa2402864d0dd0ca2227435a90d30b0a1844867489d8cd22444338889d11e2437486990c91086161425090e1119e1e2428387fd1de143860458085092e153c23350df88ce125c2c250c98ca2021404483430d4217c485f90c911054376043808b0aba15b448088f1095e14b286dc127032d436639d8260a1af140c86250d5810e022c29584af11e1434e043808b0a8615442ab890121762382868c6930c4619fa867c3430d4143360f0824ea197022c04490bca1931f8c39d886184c207e443050c78ffa1f72862cfcb0cfd430e3588336a183121c25380d6a17f022c044890b217b163c2f750bb895a14aa85cc0610eea1dc47cf8fc10012085a85bc08b08f61da26f9c019040136e61d384211e5136060288fac9afb35f40d98db89afb36046be81bb1be536060dc81b5037a36026dcc1b7036a36e2809c3db202601d285ac05f09e61cfc793813e86af0a241bf8356a16700e4072823d082201d2858c28906fe42be7e2875f06ad42b62ac81a6a15714d477950a983ca0822853c05101494296218807ea147184c350509b884a051c84d90628b6f16dc2de864ca1431a7430c509f8ab61a8284ec51b0649426e17c830307670ecc1d8864c9f5302241478fa89f433e8410b50998266156c0d150978c0e1ad284ac067038a035a849c02d025942463cb8498a11f0134052508d9f3a006478c507f86f60d0c83f508b853e0b2a844c6170d41421e2c685a0a10b147c0b75083809a3eb2840c37b20ff0b5419d507d869217c413f507b86c2035a83cc29d0392407278dc1c91e3541de0a2802f1e5141d62a58692a0e7085c00883daa0e312441f7506f850e16a42fd4f1b85563c6a836c49107d941ae0e28314a0d30e9c833c4911e514196255904aa0c71214794427585be1d243b1838084e709d413986a0a0c30e9c794505f8c9e1a8282ec69d0c41416e279813ea0b30e9c1f750578dbe026a82ac0230401414e2a783aca0a316941f7504f8d6615da826c04f1f59412e3618746a093012478c50478b5641161cc83daa04312141f74ffd8942188213dc2ab0926035a13bc27b0d3a09da7fbc6b305560dea7f9cf210b413fc67b185249fd707140a44fe9809e3ef60798fac9f7303cc0524f77874e0f3a798c04d01510eb6349876707050eae1d683ab0c993cae0db876890370b7c17787530e8d205e0238f18856b0a1c11580df007a096415a4315820e0512186c30d0c8a0c5240acfbd07b5204e2408fe8856b021415a481180c23fca38ac0610e291aae34586aa8d8b11dc36246bd80c61af2407c473093120361448fea900f022c7f8473f88f21cfa3acc68b0eb11ffe0298f308fef01ac81047f388e23ff23f7c05304011fb63458f768fd7105479546898c9e1a2203ac05d00e917be34685ee8bd71a342f545e98d1a17a2296c68f0a5914a634785288a4b1a3c2924169810e05a210ac0610429091e044824682d7021c0b5416f810e05ba1eec06307b90f6e03183da8137021404d43d980c60f621f0c06307c10f7e03183de82db021c0b6421b80c2086a10bc061042d08660308218827f017c09f424981120922223c08b088d1a9e34586a68a571a3c29545278d1e149a354c68b0d511ab634586ac8fd3019c7dc47e78ffe1fca3eac7ff0fa91eae3ff87aa8eaf1ffc3ab47cb8ffe1f2a3e2c80f0fdd1e1e40787868e67203c39946bf8fee1afa3b4c8071fed1d9e3b487668ea31da43a8473b8ed21cea393c7690e4d1c2e3b4870a8f6f1f143db47ad8f8a1eb23d1c7c50f451e363e2878c8ef71f143bd47098f8a1c223efc7ed0fbd1e2e3f6878a8ef31fb43bc47cd8fda1f32361c81b0d850e9640d83a48fb3206c3ec47d390361f4a3b0c7610fd51f0e3b087c28f2f1d843cb47c18f821fa23ebc7c10fad12c63f384b08f7f1f9c3df4693902e1a4a3fac8150d251fbe40686928f33204c349476b90221a4a31bc7f50c6d1b0e3f7863689631e6425843a58ed60e92009c6c300251b0636080128d7f1afc0095043836a0a3c1ab4f9980c23e6281dc1ab20753f3e0348fcea08319ac3414f4f81223d3a7a4c0911e913c360358f0c81530234054422180d20882225c0930895113e049844e845301a4114422580d20892111c0690445089e0348226849f024412744e58ca213921f4c06b07d1052e033814a80ff019403f40a7811a029a0a2c067028913ae32884ea89cf194427344e38ca2138a274c65109d1)) (q (ReplayFast.packedGroup 6 0x33e2904cd25029e3612903c21b0de204fa902cbd7029a2ee2901c021002a04ca708c1531c21300e033806517b6300c0a68bbca4030e043b38822989308ac62451ff8aaa05ec0d051fd8e920b8267ec15302b233f28fdc233181547e61b191f7867e0e428fac06900ca34d4690823517513826034806706e20b5418b4dab80d6019c0328dab189e054c70451f3846208b471a51f180d601a430085cca3df1a647ae4357835e0d5a8f6c28710211af635e8216a3d7093c8f4c2d523cf0d0419b51e5837e05128f1c555034d47860e991df852a085a8eec55b09c50ace02282b29f37012c7cd51db81860304359860ea3b30ea422851d7820206240b551d58ce21ada8e9c1e904414746291816e9ff306f414b8ff88dbf0a1436f51cf8366041409f51cd80be06ec7e251cb876e19328e4c0bd01760ea402a8032a38f14dc79a5171851a086a397c055079a0f4426f843a856703bc03d42478116179c0ec8247042e45c438f42478566091c39791718ec217ea159c2b322e217ea8e2c64d2387123c1db844aa3831e643ef85e8a37f1f7c3da51bd828a0c5a85fc33f217d20d60908125106946ee3fd87c90b351ebe3d78194a37319a47af51b7867e1a828dac6010cde1ad2810c6570cf510e621c9021087946ce023807c88cb0f1423284d10c6218d42d0917705c111963d087a50f9a1d4423251b1878a46be2c7859aa2bf189c314915ea35b15642c251ab8ce20d9c35c51a9878617742cd508f8d3a1a6c0d1908f0341469e2e9858d0b36118c3c687cea06f006481b51a583f20ac413151a380a202a28d0cf5505bd3e867d08074a33f1e6c8cec7a709f1466e2a6812322c546661a586cd8cde1b32669c25919a5465e0fc85a2a32b024c04785550a79464e3348684a32319ac342518f827a36c28c6c0c7231700a41105189878e18de31b91878f4613328c2c08d004e005c0479183826606928c0c54b2189342e2a88d0aa2ff0b843a888050cfd45f60468017012200a47ae517b8a2a138a8bcc59d22ef1f343a64ddb868a023404882c51bb545d6167812105c145ce16782e08dd311ec37451718f823f128b7cd1f030e322a280c5010d25348e2c7859c9a17024c047856d0a7933060488d0b1982061c0c48d229983342c0468091191e0614660516d868e42628b5c4450a4945a6049808f0aa645628b3c121024a20e28b2c6671ee1458e2558505099d458622285eea2bf133c8aec2e122b71d443d25099811a009c00b808f213206728acc4b30a7d455e2578efca2ab0314013814a9ebb081c13f4ddb8be209f2693c7990f9a166a685c08d0122023c6578ddb031a342a661c7df0bd532c665891551a4e06246614ddd9eba207a658ccb11bb91b2e36584ce9a1f443c2664cb19a1e06346585155830a061c64a51538312331a8a8c2a103ce088a8a7c3c3138507b60f681ef0c99453632681ef0675452e04482851f8945260ef8222a28f3ee41a48fac901311dc1ce83e11012111a8a2c47b073a16c41f05143847a3a0a8a0c0df01d22e3a89fc65d0d5144f6224857f0a7544ee24983eca2730a64127420584a2081240cc8190ff144de780867ca26b163c2d05133a242035c047833aa2631154897c453192d44b67e58ef0a257327c0ab8c84a2530c6c34346df84aa1b7a893c41508163702892c05302651b7e04d86df0489448e0d9810502d1448604882a301ad447e153822081ff03fc0828c86a23b17c4052511b80ae00ca88cc1d504ae0912888c5930ce61932886c47f0b4e0f6a885c0d50186088c00d807aa1ef06fc087814a919f122c46750f58bd60d2c121833484e309c407880a4a1e71a7434d81a0a1a73d543b250bf86ba0b5419a4911872a41e42c449018b1a1672470c7d30f8d21862ab86a09087155c27141378cda1a12098c137003204c21e9c9010f6e210c1e990d31f85210e85f8709010a21844218087032e218442190f31222145c09388e0a17f43dc430c86112031f8485f48618ab2442c4308901010e022c042878d0f6e42ec47090f509c60eec2a38468a21743cc4888861120213fc28b88e10a8a0494874510985460dea478c56b089521861a1855510c1220e28b910690c343cc488864f0d4217c485f88830fc61cec43048cf875e0fa2280c70b032d0f4e28083d31105140646788f10a0243cc48884e18c9e24521e9c8cf11e20f4c885811b22121384470510989c643d43da873710c113861e284e091e3155c88688e08a030f4c885811b119e1a7c884864309c623c447084ab0a02152c88884cea22f1f2c3ee44e1810a02240fe82610e6a3d543e5846585c618cc2d043d3a2160f4c27084db08ca151c2a789011086445c4418055011602141e681fd00620ea4104853f0336333288bd0f31222445632790d5869224562f886a090c30214044886088cb0eec042808b08d21e2c23289150d161e621e9c3bb119e022c04288e10a9643521e4c3c9003a0f4a889c2cf0ea20b7a888c465122a1a2c887c7a30fe9442e467910b11c2022c2a580850782435686a8468a21b150c86985510ab21ecc48088430f3e0f04256812709a5442e2ab84e50c8644268798f5f1221441e2a984b309c943ce88387fb21e5441e3ed90bea20b1e743e4859b0c621332881c54b078e11a287ac465122a021c04584a9096643d448051018abe14b287fc4b309d1) (ReplayFast.packedGroup 6 0x3b442f38e949bbf0f1c89a44dd89ba454c6ef52378aae139291ac6630cb2197c58e501f81f2161a79fc55f203d3cce1ff840285db0bb47994e1f8676099479f47eb85da31f43f58c7e85db387c1765229878e2bca904c3c71271480e2a891df896614ea8ddc59500653d261bd833f067538ae0f38f4890bb38ac118885ca1ab07ec0fe8920a0ab17c41654ed78ab24352769c5cd0b8a0c2c0a54e178536088a6e6c28901da3c426e2c07f00fa030c6c4c01d1e5131ce32b858d237619f2174c2cf0d9d016e2d891de801f016c174800f18e6101403381591b1d31ce02d8c7305d133462918bd498e70fc4915920280b7003c0a78c73001e0ba40a6805a9973151425684cc98e70fc49154ba38d4e3be433f4b2383a631ca48ac537030123de2bf86a0874317f41c483a091df02140458cd089bb06340c28cb888073b4c20584111dc109b613684dc85d3003c201811b1b120ba242ec22d1c6d137600a905488070ba40ac800e87431a8c1bd42e980ca01ac007806717a605345ff42478c2a1732007cdc510ba01ac032800f17fe016e0328bfd00ca0fdc602400f9b8a21740358065001e0e84627400f9dae371442e840305d201ac03284dd11ee003c6308bb518ea0194035840918de06c402d8dcd0d41016e066806b00ca016c01186170be218449148c41049e31dc6368287187212042d48246801f100c42e8dc511ee0ba476b855d00d601a45918585001e480c2d584f311de18442e6400f8806371426e885d11ee0ba42ae8585122a385c0d8806700ca2f745d180dd001d23de01080150afe155c2ac812f11ed2cce1fe9236964721746e2840309ba385c35048f780ca48245dc44dd80ca008400a865102662c8a007c085080621746e282e909e648d423e8ed709fe019402d8b31177e2ccc63584dd07e631f435088f7001e1844641523580ca145c63583c111b1480e033806517a20fdc5ee4e17a46a01941fb8bb31b9b385c6e69202a46b01945df83431c2d3b5e6e2885d00d601a40328c27184a0fdc6184e17804200540964dcd8a2e48d226ec021002a13742ac812e9b8b385c2088dc51b993b4e76984171dad385e035885d1b8a019c70b4e1990021a026e2c40507f221740338dc502a6386a42ec40305d20fc40338025002a38641e584df10ba101468181531a69217603283f1004a00541e584df00ce2e945df84f30a2e23dc2f1885c9c33100c70c806b00ca019c5da8cfb02a634aa91ec34303013b8e3a882e488073b8c1f88025004200542ac85570796100c09a923c9ab7196433f44038042005409a806b00ca100c5da840f1ab5100e20183f5176548f60358065177635a41fc8d60a4773e1c33e522f880210346305221977610045df5147880a100c6bc4ee385d23b562ae85829c4b389476a84191dad389620784111dc538261fc840508063b72640c1d910210ba61748c811c12100c20280671c4a054c6e94f91804200541a4812c9dbf0a3488c4e21a2ee168a70fc403080a0ffc7734e0985d2320403580671c1237240a98e1e8d8f0a343634e09990210646e6c06b00ce388c0a98dcc99030ba4035806700ca3204704840117a605545ff4e099902019c0328bdd02aa30126e3c023049d370e63a83f518d53206032806b18e20fc463f922b07ee319a48ac0bd002a451c48a8fb898e708ac8f642e985d201ac0328dc31b8e15f46398c8107ee38646344dc785d2370c6e38e091c420fcc01080151f2201946354e2185d2370c6e38e0900ca31f270ec17b05aa0cda704c06507fa0fdc70c8c649b8f370c174806b00ca31bc6e384091c3231826e5c6711c11371e6e1806500d631d26e1c06b00ce370c20583f91b96371c0a98e1c9b9701ac033857d1b96054c7104dc39b860ba270cc4df2405370e01080151f2201ac0338dc307fe385e9178dbc9b87370c6df81531c2d370e2be8dc302a638621d0cc5907ee31321cfc62905c10bb61768415082e3b8a176cedf08323b82174c06b00ca0ba45da82ed1ace105c6b642ed85d201940358bb51ad635b420c857d1ad10ba617483ff080a100c6bc8d770afa35ea174c065177a01940338ba5175205545dd857d24422ee20eec53723b1076e0ee81db0d85003e2d882951f821dc41f0800f07420e7c7cb82ed05d219ec36187f8a4731d34392823ea46f0fdc6324c49989230c291ac347064948ce2c6859aa4631d2417245cd8b9a19042e44eb787f23ada917c1531c29362603580671b12053c695522d8caa1a9a915c025002a0f328f8c66f23e148a606780250895222e0fe888aa44f1fec5f0c74905bd2e3e5c78ba91712061c5d34b8fa44e2e3c0c48be0a44f06340c28b8ca44b07f42d15223a436313a910c06b00ca487e5df83fd1769404e0088003202547fe1a191fea43b0d141628394a41301ac90483ff0816356a904c06b00ca2ed41f98bb291bf019c032920890b7237c42d521b87fe102c7595219824a135290bc66d1ebd39be034806702ae057c6c14275859e09d26c8c4f11b2138ae71582371cdd485682582dea42708ac1168c44a42345dc16f520f9b36305c0a98dfc975b01a40338065175a2f1c0ae8cf4975b01a4032815702a22eb246fc8df0426224a44cc8ef1132084c42e520d98aa05545e6520999f248245d8806700ca482e0a68bcca413019c67c806517f533e6904815302b2))) (q (q (ReplayFast.packedGroup 6 0x443c26a529ba2be4a6a4bdc98d12f6263c32c868b21894b1e1e38d0ea58b0ebc245844aa4e315540bd9270a10306048405267a4ce1ae2961c1670a514b0616a836f06694afe346858f1e421672913c2cf244d4706346858f23814af6943867ea577024c77784e309ca0ea40948032a573197c2af86aa996b024c019812d19694ade069837aa1d713fc87552b5821204b2469c00f11a5229600788a49fa70d3c7e952b3805e007409952b182360b82957c34b05dd4ab609282e093ef177c4fb52ab864a2d82954c63505bd4a9e330834f0d514a961db8450a547227430e52a18f461f3a87dd1bf0a5533a640590fb1ec633a28f7d1ef103d4a7e188929d837e043c0c0529b8cfe1fec94cc7490f3a133a94bd2270d011b263649172a34f1a2c8d352958a0625ea1cfc7c50ed61fec7aa839f0cf94a4e0938988a523443c269528f8cd61712946cf5505c94a2e3a382dea513164487d5287a4621fea3f5c669212d0bb617687ea9ecb12b47b290baa50b177c4924f659eca1332941c127130549de93b9096a50307ec4fa527f86ea49e2819c5df20653e362558f8ca4fb3d543d9527b803a081a8c7c55f231d49e635c92778c721a8293ac48f0c39206640c867ea4e7146c2c04f8d824e3e32938c53b0c7a20927c6c6591f1949ae3a882e0a4c71d448b94fd39fa63bc28f7c7fd1f8d479627f84d5099a049c255897aa3bf3d5417051d18ed63d548b951a78f8a1fec7e350fb8d1a43ea8bdc6551e053d5e7ab82e49063003c418514189aa44768ad82e4a203003c45e50f9854a186a874c6690d7143960848134a1b31a3486c44cfa1e2133a86cc58f21f514060938500a16b1a2c855c65521893f2e7e586809fef19648624fab863a2db27d4c1b51f5131ce2e88c729e7b1a548f746df81be1b7a799c3c3234d3a5e07682ba9d1f06ec85a46c581ce1b12712c4971e652cce2028b329c1338247124e33836e4742701c0f3223937ee25791009be30a3c122480f81d6203a406c0e91019201e23b88068e7f018c39f4def8aae45ea66ac55519a937b62a991de922b070c48a4deb821e4792072c0e5228137a61a787ec9bcb07247fb4d458a8a43a269ec33f1e7933260e190aa83df02a404280890be2153c65781ef199217c4054854f195e07bc043808918861234226844b0a6e00741d48ded1f7211746f841ef8d3a1a6c66c85c903de1234226844b0a6e00c41db83af24e532be0428089108a496c41445c98156336405241e383c63de2054ccaf0152021404585f10b92080c66645c98be2172265dc44d089612cc65ac3a909d107be04380851c5633ac06a848f0916093c01881ef089e05ec29d8cad197632d4321927099d7113422583b521c902a60548caf010a02242f88cc9840617246644cd980360074138c24f01aa112a054c0a90be238ac1388ceb01aa0a9422583af19b133ae715824f0062112c247848b19b31a3404580890b9a49d41e94cb78d361ad435d8643066214ea657c0a9196e32bc66c4ce98c6214aa66cc5f1014a013402780450b92022c6098d3d02b237ea66ac17b0a7932de0548c43988632be07986d0988717c4052801d0896120c36848ef8d3a1a6c43bc17b0e7314ec325833a8da31a6c2c245c983f632ba138c08b010a022493581fd04c21ce43c6846908ce0f1c1e1849711c6234434d925e81570304061824f0062112a054c69b010e022c04280890aba02a493581fd04c21cd439887391eaa3d8c3c6852908d2240c1dd83c711c612cc93140a98aba0214044868d015602a413881f10d26436443b4271811602240428cd50be238cc2e482711d2e011461d823b195d1726044808b1c66021466a85f11d1e1b4407785c88da30214044808b19aa029402285c9987608dc65740a9815617c404580851c561724060824f0036078405480f119d223bc666822f195d02a6045808519b2021c04580ef0152310c0cd86d08b9317c471580ab1a8a17241018de48b93021c042808b196e070c71588ef0c260a646748ceb049e16a401181ef07a6402c24885c89bcb02140458cd9999a23bc66c822b195d378624a82a501ad351671580a500360114027804d049e0a643684c439bd237946218cae8da3022c04280890da2310c42690f9195f07f44264c439886304c1188e38988708ac1168c428da335147018159185102ae2f8868d0d3a02ac00580010162021c045808501121234225844d006200741d483b7075e14dc1049273195e37846f68def014a3ee413880ef1be237ac5f383f3046e01d43688fab07b649d62c890faa4e7021c0428e2b049e030415182a5014a0cdc65d8cb5195a1914938c5b10b9e0f4a937c4911b7149b67ab82e090ef1a6c043808b010a17c486587dd0fc21ff43c687b708d214a41dd83c70786220443d88770966138c28c887f1dea2232935c5f1110d49a6345868f1211499e3228334a4cb07f4130526389d2498608d82e4a4bf14542c051df82f6477a92ec1df0441496e86581fd21b21f8a87cc26121f2432a92cc2d5061d495e0929162a4ab07ec42652538f6e14b2928c5152499493e3218f5ea49b12cc421524b86ce4752924c5d503f22402923c29b044d08fe2ea81f9047e2404922c7c90e45490e0168019040d49060ef8224a47f19242e5517187320f72809c0f3014d1af680986bca2a707648b84e959d8e) (ReplayFast.packedGroup 6 0x43e42a58e4d127207f44ba8f5d0a864b144a98e4f12e6193c82f9271089600c400e83b5076e082429d896b06520cac326866d1b2e2522727c58f0caa3c0c2ee92cf12b939362a790f89b2f43dc1a78d971c9e13cc72652cf8942161287cc5c910ee14bc87c92cf12ea24e421f89710d161e643ef918312de1dac3e592c50b1e07f48e0859d0be64b9496f8972a59f14bc87c92cf144e026457c843f03fa1a2c34987f50e761e344bdc26312f6119a984c4ff08654b3e87c852f087e4c349679308a60f026413152cf887e1a343cc87df23064c1c962843f145228948e0866b0be6186496785c4a61b4c2498693118d1a4c1e3fa878d0d261cec983530f8be649fa986c68d26171f143fd86550cfa177c4cc53098d1a1fd43c686930e7628ac983c09903fa4704982c46704c64a562f9849724ff0ab430f50f98b9221dc297927f21f2263c4a0868b03fa48261e39209131a1fd43b587a30f961684318858d099a262427f903ea4131a2c3fa876b0f461f2c2d08631252a133287cc52f0b9221dc93f920921f140ae167902aa4131a3421f92faa1f310fc90490f8a60707f4980c2cf05bd4bfe34692faa5fb132489a52fb878e1fd43b590d90f1a1f2c23482571bbd21de2aa834310ed49fe297927f024e10fc97b92f9813207f41e3929308d20b8c3c5862f0f31472e1da91caa5ef290c1e3868b0fea1e8c26984ab14613b8e7718692a5e71e643ef9182a4e71284939478f867e417a3c4c12708d21e243c7879f0e16134c86d84a902ce14ea96fd28f0c324b3e1db92d6a4ff10fc889527983fa0b9293ac3c709a549c606a80c324e1460e2c885f50bd1444e1e390f98d1a1fd48e0878d0be63dcc2314eeda142186c14d8b4d81f20b2a590c4a10c311726297843f04862c842a18b4d0a9e09c4776897084e309c466c85c923053bb649c81fd217a1f743f187cb0e7644d42308260969b152c590463d868605ec29d863d0d412c865908eed169a2be44b8868b0aaa0d0c82f8ae315ee196496790c49ddb2c842978243169a3bb2857c1fd01320982776ca271dda2be25a7d1130d252c8687c8b4f164214bc121843f169a263c4a0868b03fa0f1c34987f50e761e3412e846312f70ab44bd4b4f8aaa05ec8db863d0a752d36121843f21b12c8687c852f04e233640c18135024e172471592c50aa22c825a3c33f05aa0d7419b4b2186fa46dc31e8b21169a2d1c5a78b350a761a4c031847d010a059c198870b0ea2064c5a591730362037414990aea3070d0c0bd9182a1f314bc0559275089600c4127829921f149d606a9271859649d27f4c4830b093bb60fe868b013222ce77f826084e300b401782708a5f14bc2a18341116649e493f83731dd922ce93883410a5e150c82f843f11664bdc2a58f5d23ca3e041a0854f12ea4b7c31f83350696163c7f48fc725cb177c4944fe98ff620143ed87670bd20e042f982ad0c3a09e47f4827c916749c4297843f04860d042a1905f0a963d7445991e58a9e25ca7c0c54f12a53d762a789709167150c2a789750caa163c85e87dd0ffa1f2c33f91a909fe257425085808a5f0d0404992710a5e4be4459905f0a620ce419d82db05aa3d747c087eb0896009444e80d725e609f27c0d2f925ee0dea7aec0bf01a6112c00e8fad1eb922ce1a092710a5e4be47c088b323ca2be457b868b0caa43149678ae2a3cb49c445983410a5e4bdc962843f23ca2a6c96f86390c7647042f985f50b8a2a528f2c68d068210fc2a892df0c7e0cd41a587f51e161e34156827d012a437a8e2c2ad0c3543868bb82e2a0431f3c3e887510f464bac17148b3868249c429792f911663e0693383751ddb024c2a89277089600948704ab18ba24082459c52f24e24b944598f81131a263c34592951dd922ce93883410a5e4bdc049843f156222cc34585510e7205f41e387f5238a1e8c44e91e5090616027c0d27106824be421f855125be1ce431f817d066a0d2c09392fb163e0f1c3458693238a1d9c7c052e58a5e10fc34683410fea1e643c687cd078e4b9297dd29b09fe140c28685810906128425388c322654be606080d5057e112c13e801d1f594bde16292f584f209f40278fad25e703cc31052f18caa19644bf46c9869e1b22977c3c7024e4bb63fa929305c21e8c975c63509a54ba62f98f729ddb1a4c3fa87c5218a1d443d187fb0c4e1a04776859909994b9e3d184d4a5cb377c23481f1012a09fa971c5f523814b86241848f0c3134de3a982ee9a3b347469b818719494b7e2a88824a4eb120c93a52dd897605fc29d52db83f6240296cc36324f21ae42988d3d8c8a34f296bc48308954b562e8867ca38b1fd43c6846312f7125c310452f848649c41a0843f12f64b4429791c4a5a70f1c63951c5a36a43648e28af715e2163432b85d11e0607ec4eb51c5a1b20f1c8e2898d14fa049c8b992938e9e1d443d186930c5a134a8e2d0d9236a4b2c86c929b18e64a4a297c64f0cd243a482f86b5065a14bc8e252d186e24b3633886b892f7090c1a0843f12f6436457c8ae325a24b34967c4ff0a0e4b3c55d52d18cbe1a2c86292cda59a2bda967c4a10aa216024bdc34112f64b362a8905e92f7090c938843f21b225ec9658b1f131a2c2c3458127078e12ac94852cb89fe140c28685510b021284562497ba1b225ec093929b163e1a2c964c3c7221f)) (q (ReplayFast.packedGroup 6 0x4a369468734a34318cc8d053438d161a3c58b534182ce4cfe16a8371066d4cf616a837106694cee0fb93009ebb1a3c7ae5339866e0cd40b981771c5646f299bc12105c94cd612c82e4a6670b7c998c7490f511eae3d587b2a65f195432d8a7ea3bf477c311862f22fd4cb67e38be19e061fec3198be0a65718a49085281a5024c02994d2870d014c9e09092bca64b153c86253238be22092990c7070e163d54349862f05c14bde5208ad9163629f40fe85d3260245dc4805105895e149265ac1fd25ed1b2609081cd0d9107be0f78cb50aae441298fca3b260629da5a7c1fd169d4c760fe81fb13454c6e2578b06a63338ac19a531786760cdc98ac2a3049d4c4e09e81fd1b294c461a0820ca61717744e3530583fa267297cc65916054bde3b592e39eaa1f2c17192cb0b4149b6167812124da065a49ac5df12694b86780867aa5bb40cc4c952d58aa612cc271910707524b4e02a83cca59f046c8b951dfa18a1dac31491de9fd34b7c89a4cb583de37b4259855325ba3fa42258031004a007465a52cb8776046c27452bfa2f20b92957c2d506da0cd2877c16721dd4a561588f0aa51f151c5775289895e2882904c61920aa187a8c3c2d5067909d61a78274a26f44dc8d75183895e2b928aed1870f9d444e2558b008da31b4430c499583fa07ec4ca43299e4246ba0f7c1ef06521a6c882cfe90899437e3e087749dd71d4477550818f961d927ddc16704860cea7c1c5f50cba1a9a7aec4ad1a1d33ae1678cd98fe23e0a65bc3c72209310e0fc8f0295e3049494d49fb8062093a4a2ca07027a28d23f5c09903310ede0fe92be865307bc970844c84e318e431d85c4841b0604840833883df10fc19486950d3617c40f7820d236a4b443f588ef076e09c449c896f129225cc0fe858f259d0ede5138af114c62bdc0fe832b8cca3eea138d2d50d1a46d42a79311144a444c4fe420d83de0ca42f8869b087e09c41068af91eba1a2c4b88a270132437a106c3290be209c40f7820d12ea0cac4b9843f0be224e40fe858f142225741e185a10f8e1f443ec8751230617a4980896f0be60eda195c58f0be224e40fe865506550ede1db894892831cdc3c587df04c6119c94a85e88f1317cc30f420d8f121a3419481ef087e250434692c50be21a7421f8a2b1452153c3e290d923824b8c3aa82430be64a3c2e683b70c9208344fe8335059e1984957478983de0ca4346843f0f1225060fe854f01321e648e087370f164c1249fc4a10c3d1e262f8868d1456153c98541ef865217c434d8695087e25048da87eb11de07bc3c4898d25a626223c4d2cb0f1229020f7c32912821a6c34a87eb03de24fc21f906491df1a6c4778ceb091e32da49fd1b50be210fc49f8943147e152c4778243251124fe8da85f1087e152c1e390d918e6090c43b893e8fd719a487487eb0d6a112c8e183b50a760cbc3264739848642f20f7c54d03061a341948941188607bc2f8869d0d3610fc3fa870919b2049c2a692d1236a43648e082430be61ce493386b502ce0d8c3348193039a27ea4a0c3290be210fc138894522ba263c4a0868b03fa152c904515d8be245723c4c54d0f1145768ae81270a9a4be28aec1270a9a4bda86fc7990f16437a4a2c43f0d1a25142a592fa89ab457426a52ed859e435416f4cd98132049c2a5868d25ba10fc3cc87f50a021cdc3c5870902ce119c0cc853b0e7206ac07583b5048638ac66c844b2512097c130813508da2c8c6465057848642fa4a2c3290be209c49768945087e415a973d2e70f9d415e1e3854b0d1a47043cc90d90bf21f343c58ddf08d2118c0ff911901c2415a976c127078e152c34692eca5ff0b5485f835d0cda0c64715830ea4e707ec4d250c780363f3a832c54b25fd09c634d827111dd284634d9272876f4b142f885cd076e38ac85f43b78ce64b142f885c50b9a0edc10f844b0186120c165861e82fb05f41ba853b0c861ae2507d0c70bd127ee093868d1422283c4fd8a0d22e6196c2c882cf20c94c3627f91b89f13163432b8f88a5d30b3c33286c2a5cb07ec4cc52e3a5c6289296fd17705c94b6616a8673062549de8e287f4a4e307f4913d2271de1132e33f87fb0f921d2489a84cb05c9434e86982e4a38b1e8c92b4e4da2ba495a4bdc2e505c218d431484d30b3219f2297c4ff21890ca6297843f065246d496892771c9a25ec49c897112de25240fe859126021d343e687df0b3a17a42e885f312e6365e33486b492f714bc19492771c9a4b4421f8d97144e3d7453181fd01324c043a687370f1625ea6cbd2771b2e4b4421f91c51f02282c52381fd01320b3c938874d05bd471621f91c4a5ab153c96a52718b1e1e2c3ef927108cd4b5634691c10ed617cc7aa86b50cd229949818a28a38b1a342a791c10be61aec1a591c51e154b3e3328f88a22719942e88fcc9c9b14bc194927725a246d47269113128226244a683c703fa163416792110b41444e21f854b222549de2aa834324ee33aa726c32925a214bc72681270a9a10fc1e3929322e64be450152cb824e15349654789878e02643c452cba5964a6a726c43f1c9949c697485e8a1f319a4727c51b1ebd39362a691129b2f0cfc96c45c98cae4b52194c5c910ee393429790f90a9625d449c8f5d0a86163c0fe8329217e0cfc82f894912e61984195d2e51e050ca629785c910ee) (ReplayFast.packedGroup 6 0x4ff65758a2314be2adc9efc1fd059e4e561e19422a32f17848cb531f86e6182435b528994ee4ff498f4f658ae21aea53aca751eca460c34783432312163c3b5873923061a3c57287e726be4d045325189a58e2bda7b2c68f06864e5c7b2928923124b1c5135189a5121a3c2c7873913fa4ffc5104f65a72e1a3c1a186930ea23d948c484ad258d46269818a6294eb18f453a936915da343e6878b0094eb18f49cb8a7514724f7c5008a23145a163c16786670956462253ad397272a2bfc5758a7526060f1c3a787a31e854e560fe93970d1a163c3cc87cd2372168428d83c327294d8e2ac90e30d694a262569288a30712b48c14cd59e9e1ada477c37326c60cd231ec5590ada3354477863ca86b156c27253578abe4d5aa19c073183517ae2c885eaa80f0d0c1b193650d6e05cca03543194ea49c451c50d1a1a21d4416f81fd27be50aa870c1fd21c244d2a17c655206740cc4cc541f9ea60e5251ac4af1335281e51a84af140d46fea0f8a2a99b312b466c45298bd246fc294535f8d1a151c9af52cb8bba144c89b92cb22fd4cae995859ca377164c8dd5357895e1fd495c87b706964d5c293540d8d1a07f43b58f550f96503297ec76b1eaa1f2c97e542d83fa13129a9c3bb26a550ae8968a02a853504c7fb8a30a84f1e5c38954258d1e504c4ff93191fee28d24ffc68f1fee44b44ff44cb83f2132a621c58f1885206632a88189c3338642ce52159446280451684ab098d46768ce87f8a1d707f490a84a903fa196c16782df0e9a1d443e688050b4243ac33f5423a42244d29f8c1fd0ed64b8e3e58f5505ca0b7c08d863327e213a2825c1fd059e412a3f8c81d103e4b8c3f854218cb2196c534541da6865072a0fca3d095a281e2638a06a83b177c4da8b4f1349506e0fc89da9887177c62154198bbe2692a0bc7330ec5501e3039406a5fb07f493c92fd26cd50569ef912d1401504e0fe9366a82318048da861b20f2186270cc7cd1c31502e2ef89a899d703b41458f048997177ca0544c78cb633aa262c4cb098a131c7f4540f8cce18daa06d13509920b92a05c67b1e02348a9e8c66727a150268ad84d2a7a304f49e854079ea60e4274fc3c300e6395474f902518c54f469e88526a80b4a8489a4ff19fe21f1a8aed15d1bbd4cc6170933109f1500e0398240a5f71a3497d5215859e48529b7c343005a4dba9cec3432739412e333904b2601500636187c71a454ffe3f3876aa7fb199c167904aa7f70c6c8c952ad859e4ab2939c1fd24e54b8e25492e2a60b07ec98247e7859e199c3f353a7a74e4c5a7ddc5e100e63eec8cb53f9a1ee051c01682dd262d4fde0fe93f5878644d29f9c34b02ce0b3419b52fb888a4bea9f8c3bb0b414fbe3e49134a7db197c35353eb9bd23dd67ba93009ee319847b853e98b1e17aa946c1fd251a09829f1c1fb27c545368a6931686531a3419453e783fa489413093e58e761f429caca53159a2adc167868d27294f8e98093e1a2ee348a9efc68f0d1a28e29eec1fd27b748446915245a48a09029ecc213047d4f5e1528f6c99871e642c78cc2a7ab084c2da53d39eda125487453d18f5613e29e7d1bf0bd14f3626992a1235d4f2e2e98900a74745dc2d051598ab605ec8ac4463888a118a7ddc7cf0ef610727b2c4450d1e202c86c8fbb27451ce622283c719723d943d081670fbe1ce419d53c987560f329e3c6692251343e1e38d0ea78b07f49e053c3878e3d729d1cf630fb24e8a9e0c68d1e42377a9d3c01b005a4e9a9dfc1a103464ef60268132a7770aa48e9519f8956467a9dcc68d0fe94ede33f8ef90d514ed62f9855d1b2d4ece0898146a763123422653af82ce4e229d6cf630a4d4eae00d802d02654ea6225801d274f04cc0d053a594d228b499d89dca747111477e85290c6215742f485f31b2d4e86715939f85f60cd29ced109017e423a884c33b22120cda9cdc65d15854e660168031097939360928e4ca72f0dc49a25395824a3c7a353c7c5103a1a9a9b2c36326c94e4e1bd8f5aa7231a2c3468b1ea71f12342254f4587823d129c6c0c1211d07560ea86bf0e5609129c5c1e122712bc62888af0a1af196486b52c38aba4b0a0b4c10102d13e2e7c58cb882d305a437f86c0a71312b477e53438d1a4d0a9b3d0d10ea24d9c16f53878d1e1a3457553858cb6195c530403d9d323374748803d0dbd4e0e1588380a69303149a44d0f8956343a9c0c08f003e4dd27b2c5451ec94dfe9b68334a6fb023c014931698ab36bc62a81531c1d4dee87b814b01a23d6a9bcc44d091a123c6cb5377814a069a9bac337067202449b65373811e024419c537186864db4019936f82ee4c5a98cc343267e05dc1a1933f263205cc0a2536d85b60b74019536586720cdc048864526c934f669e9360a6d70d8c1c753698d1e1a3458a50d1900a43429b3c62f0c5243129b2c3631eb60ce49b1c2a50d6d4c6616a83710ce24c6418b4f4f866a3d3c326536186c61ae29afc80b1ec63bf29aec54722594d6e1d4844aa6b319548bf50f58b2217d487a913ea68f12a431a9346a6af059c19b51bd86ba0b548de535583ee0b7a9a9c4a909c54d462af922ca69f172c2e3934d89263ca29a5c41308c54d2606881c91eb54806953834f24014d1e95884e8a68b19b416a933986864ce212fc3430e6a1d941c0834b066a069c121809504bd)))) (q (q (q (ReplayFast.packedGroup 6 0x371c75d8c511d323ad474883f904a628726fbce311c96179c72146df8686145428b931911a64fdc1b98b170c7a194418f93f90256136426f91ad0ae21ac46f2844d2152453457c8331033637da01ece7b03a600f201fce291c6a332c7188e4103b200fc36f4df79d2a33646ca8dc7888a4c126cacccb1c8a117c7204cd99c86166475a4b17893e129c8994af9948229f49898b0a8bd3163c2f44a9b981a36540a98df694f315640d3804f144f15640d38fb9014a1f9e8168584876f128421d425f84be0edc16a8af8876f097c39c8a79076e1f9c9978a2728620f1c7c54a79a5ca3b924a0c55f12811ce62ac83430e7218fc322902b0d410ede2c7868d04be1f9c2ac8343076e0b3431f864505ba0b54350902b25122a6c53c91bf0caa33646e34a7994f2151497d4a9b8ab20d0c31f86a10c8a40ac16a858f153627f432d9032876f163c346825f0fce3b9439c8af9076e46fc32a8b171b8e4b74256858f0d1a131a6e3c58f0d1a485258bc6550b1e40ca1dbc7391dca1a3454d8a790a8a42ac7728739153629e42a2941d076d29e634692f924e229e257cd36f0ab20d0c85f835d07220b04164824f003604cc9bb4a9b95361954265927113512a6e9388a668e7345b41a183630e720cd41c886390582371ca0349ff8956277239cd16d0ab20d0c9fb8363066a0e441609089049e46b40118f6a84bf1ce412f82d5059a1f9c972943121a215147a647398e72097c16a87e725ca27fc0fe93c30a9650524ffc54b26cd1ce612f82d50fce1ce4972912d14451ce634693eb26ba27f212fc7e713fe097c39c8ee51536152c85a4a9b962e4d5a39ccaf91dca3d3485a425f93fe0d0c3f3825f1dca2a6c39c8a3d0caa42d498284c495371f9c12f868d1536151497e4a9b8fce27fc12f8ee50d1a2a6c97cc655285a42aa54dc1fd26ce4be4262425f8b1e27fc3f38ee51536097ca178a2a84bf1f9c12f93eb83fa151c9b3425f8b1e156457781fd0caa42d433f92bd1c321fec3fe811b0bba1f243ed825f156e44d415684a10c3e17cc22b85e895373b9454d8a93278b151c85a53a78aba46b2896d27114bd27fe3f3863d244e44b44ff94310d1e1514a09942a93ff489c31e93a70a8a27fc2a2868d25f94e9e2c7868d242a504c0fe9421098944b691387e7225a289e513927114c544b689692278ce20dc499c512d8fce18f42c792270a8e1f9c31e858f0686489c9c3912ca44f288c0fe8e19244e174452f8ae925870dc4366512da25a4ee43b587990f6e1ff43ef8445156242f45308243236a4b0c19d529783fa4a5c3198e18a6af504c5214f4d8a8e2baa53ac34f070125062578f4c8fcf25043f38a74a51315641a1915b82f64efa815c3630722184c35b4a7585aa0b34325928927224b94a1c935722b6163c9d384ad14ea29148158a04a74f4f1451d535794522d3c53252899a1e4da4a1c93a72512456e5208b1514fa0f1c8ad52898b1e4a242568a7514664d5c5024a7583fa0f1c53a53c181820292944cb0109564a229d3d36915ca28a457b8a6515da4e9625793fe8fcf19141a185591c9e0f2416a82dd0c7e4e9c9e093bf0406059c197817b274a0e449a190890fce46b42a284ad0aba149c3d9879f078e32e29e0c2d50c8a4ea618d8684a74f0d0c2ac905f286e0b549fd5357878e503a972c2dd0c9615641a1817b21da14fc2b593a8a31307f4972515ba606456c65c4d0f8ada43b253ad4051971250653a894127220d0c9ab8ee52872343c8c193910e7246229abd39106862b9457d8ee528724d5c5764ee5868615640bd93a6928315644a092ff288a059c0bd934304064aa41e493a50fce151425693c1078e506ca1e8cb90f363d8c293855d0abe46b45188ee513c14f061a187389423127c2c447e794221f9c5108a5d27be2ad23f3c4af2782157c2a384af0fcd4f065158abf14ce276c2f0866728011f9e29387e70f654e969fe83c7274a27a456681fb27d54e969e08a2d03fa377c8bb93a4a7830f1c255854b099a1e843e6930522694aa628d8fc292830d0ca22817b2686250495493c1278715149e1541b878e290c65c81fd0f421e943e687510b4218cc09282e2a7832be457193458a8e4d5a954d34315fe4d145754a1195f2151ca1d4941a88a05ec9a18167068628444a087391442151c0fe869326be1d449544941a88a059c9e08940a7df19b472753c18abe12bc2a385270f6e4ee24a0c4af288a05ec0b383430e722502508ca1115be28b40fe8fbb8a964f02508d3431f764d1450853eb8bc239629a2c4ab22bb152c9634a118686156482f8a23152607f4508866d268a274c727834b05622adc1c083c327de1d8a508ca2303fa297c9fe8a1127d53eee51e8aef078e152c25581fd22b93b9624b8fba9423157450849418b1e28ac947941b088a3bf43d987b50f9644d41dd83c3157e250428d84a108be10cc79a8ee4a88b0d0c2ac93a6a6930d0c0b99348a75b4eb44055443a7ca098aa20c65f0cc229ba58bcb170a8a2be2a1fc66b1c9d50f6562943d14ad50ee571943b14c550062c781fd059e5002a1ec55f27a150ee2af84af27a14e5e40e86a894eb18f453a93972873151c2a58aeca72f18f49cb543786c60e443098f6ca72f151c2a586691c9e4e5c9fe53ff8b1e412a9fbc34306ea05cc19b47e78b1e1f2c3f389fd27ee293a8cbc3c3232d) (ReplayFast.packedGroup 6 0x163c0fe87f10f121ab23d5c2b50f5621cc43c88891502294c31a82cf0fce29ba540ca33007e2812529c1fd27292226563803f14b121e65228a8127be2b72439ca3b14ee4f7c56747ab94822c5453e8b1f161607f433082cf0c274ccc4a0403f8cce12bc22285470abe25043d58524807b097c3288559068600f433b803f0c960b3432282db05aa294c27284e302560c7c1048e4703fa21e41e68873004a0ea42f786a11bee4c7c30993492182162243cc55914a63f0a439c87310f2222432d92ca94a700fc16a82cd0c9600f412f86510ab20d0c28a86a114a63364a18854721a1336666c85dd0d023c044454a53868605ec8b48ded1a1e4d249c69392807f294c01f825f056a0ee2529c03f04be00f49138677063e0ad476685590bba3f0c66c403f84be00f428a8a53007d2be632c85dd25c246a201fc2b526862be434087fb007e1f142a39297147139062a38acc807f1a043fd87c90b1e348c0fe803f23524f1450b4af9856a2be42ef930a9bef4d0c66c85dd0d021fec3fe87c9111650c46e3c5470ed533664788af98a8e2be262ad41314352be685a942495370f0c9124a53953600f412f9227056a294c34087fb0f92222ca18868f0a8e50a254dc03d0bba294e91386a304be145415a803d11e2151ca1248f1942e49c4529488b8b1e46a23f3c55f1e111b7e0fe932c8c7b46a450c403fa352287a01ec25f0ab200f401f864b059a191416d82d509ca138c08d812b077644a4104831f1c8e222c95d8ec50bde18f40fe8a408c7b11148708a3a8bdf05ec29f403f807e097c15a803d077315642c185892692400215ac343096605ec98b8031056900f601f825f0ab20d0c28b9391007a0b541dc86df02ce05ec62a858f0c7a23c419a93390486190c33984e925c60eec3ee881f284617bc31a87e721ea111458848f184be00f416a83b90dbe0db41a58343007e145c9c8817b18aa18f40b981670a2a15644698b17034e289c2c280510aba13a425487e726be2c04567865f11e11f9e9af8b18877300f416a834304be00fc28b93910ab2046c26c83b902f631542c7863d0fce0cd412192e31fd21f742f784570ed51f9e1a1803f04be145c9c8803d05aa0ee40bd8c5502e6136408d85150ab20db43f349fb8cba2c1a478c74b103a1f249fa47e78696234c58b85850aee125431e92e31fd21d9430f82ad07020f0c54643b989b20d0c16a85590ca21a8419b931706de0db40118031162e0ad42ac87e7211d0ad62ac8ded034b23c429f403d8ab2097c32883430d4200fc28b93910a2a00f432582cd056a0ee427483bb14f206940b389fb2846290458a854727e127ee0fe8a3314762914502855f095e151c9e841a58ab20d0c19c89fb034929e60bd90f287730ad401e82db04be145c18f834327f2145446985590ca21a8401f812b04122be433a90991c1605cc19983b914f207f466c8a3a877315dc2468491077129e60f785850c2237da33ac17b22d2382a15ac03d04be0d0c2ac86510d4200fc6ca832f211d00f612f8517063e0d0c9fc803f272214542ac803d0dbe05cc0bd863d034e29e41598a9a807b097c28b831f007e4e4428a8559068604ac26c803d066e0cd40b9817b033618f497187dd18aa38ac121834327f2097c32882b527d215dc2f980d509221734127867503d90ad612f86510ab20d0c0c181ef0b0a129c844807b04062a6c6e382b4807b097c28b831f0686156432886a1007e4e740b9817b06620dec06a829d05560a9c226803d18a9382e2ac834303464f047ad4d95818202fc1bd4cd9946629148c78a0499ab07f451f4c55a7222c5458f9345161518f60fe8a3314764d14522403d8306066c1018df71b8e00f201fc25f0ca215641a186a1007e18f462a864519a931562ac865106861a8431e91b926fa4dbc913937b19b2190c271831f0b1201e462a4cd98ab2335635b86110b1118f6328855906861a841b88375278e18f4325864505ba0cb46878613029615c46f2844d19a918f61ba83730ab20d0c9be863d0b0616247e1922b2181335618f8daf1d9e3b1474985e714fa04f458546df8ab20d0c0d0463d8ab20dc41ba834326fa0dcc32886a109c6190c30991290b123f0c46990c08c27160430886b4807f156412f83430a2a145c98c93f911a60c7c31e864b0c8a0b6c687931f049e00fc36686b906724bdc8368571011e11341dc81a705663de454d8dc71aa631440ac8e0a87731924325812b09be0ee49b6403f8c7a15641a1832f034218f4197837505b6191498f824f04be194428b855926320c7c28a88d306861a8409584df041200fc2be8de5211e068c078861e807f060c8da93630d6a08a4046888f0c2607f401f463d84be145c2ac9319063e1454469834327f24df431e93f70dbe0cdc366833502ce4bdc1218e410aba33540d382b313f613a47bd8cd893f7014485383cd018227ea66cc4a90c861adc2f993e915361f849828dc724a5335631e865106864df49fb8e410ae2113428a86cd20da15f419a83370256136426f819b19aa19041dc937103c236546e38cd91d8d0ad67218cdd1d323abc73d8e0b06fe0ad2720c55921cd1b7e9fb863d0686097c32885150a2e156498c88d327f20dcc58b86df034246b40d383310ae21ac46f282b3226602740788e41279213a2720c44d0a2e0c7c28a84b509ae3ca41018af91bee)) (q (ReplayFast.packedGroup 6 0x2e9a686ccf91bd6343297fc5570b1213fc0c790b4a5fb070c04792ff079a009401792fca5ff070c047801500324bf60c0856b0586453607d87e707213e9e0e38148975f45347d38baea5f71d0c4064cef99de054c5d352f78aae012c97b80f70b12145403e52f9829a324a97bc557009601e403d842f0b11429607b90a4a5cb012410352dd83ce0a8411052cb844e03440a452bf808e04ca95dc48b075e0fba94bd0b907b64a3e005801110214a2602f806105e5067e2f8819ea0bb41741c852718aa215b429d52538552089a8fec12523f92f865f0862526552f865f0867ca46b049c2a6929a80af015c10450fd8aae43f2777ceef09c53fb61a28feca44f015c75d52158be246da6eec5b10b523afa3f6c6611bba1fb2372c05d0dc9406e07b80650392406a834c477073a0f6220fc41f20d1482e08081ab02d524560878914a0b706ec82d514d82b2054c67b50c382a6366a6c6c34b229934ce70181a69807019c6018d8d1a66054c6804d8d829e05646c64e118c8a190c0bd90ed0686430a6d8cdb11c22315a8f9c17b23df0d0c19b51c9801e230a8dfc34b103146a6093917289ef12ac27b519da33a356a8c7c3f91db53d2e2ad8f4aa307053c0a68c0499eb33d403380651a0608d45d246cb8d9619ea8c0c5f1058a186a8a6c06b00d2019c3398f750c920c5a0f6c2a503da47aa74bc28b1d2d204e14b88128dd3022c37450b1835e42c240ac5b1102a016a899c7c50ed61d8c7aa933507090b0e16182bd01ad42a62a890a8a25b164c79451138cd21ad415590e8a1fb14542c1460d8cde183435b4f458a963d12879c5730b09433e35b82a511de0ce408a81808c0f181c86750eb8c0e035a873c571212d43461b5836901ad42a62b68584a14f0cfc9b5508fa17e0d741328390a117023c049853e9347382463389a318fd41ee3218645023140ce84482eca05b0d0c0478091018a031c83f9380a05703bc0524a938a8e152c5494f5d8a8a3d727d3c159029a2f2a7c5c50b0a2623124fdc65513f53e0e2df864c9ef70d1c8564f79895a134a7bac6730b953dc60d381a3021244927b5c03302ee4dd2286c1a524050b6e16d85030a1a2a1267cccf917f6482c5d84e8d811e024419d4e3186964e0a669ce8d19a638c27adca790c3d3aee0498eba9e9b072419b4f23809201f2780c0bb018e0b2a763c0d51d8d3b96025807c9d9f03447d34ecd94f2422a763c0c305953b161a388729be700b46f94ebb875200ca6c5cd8b1a622eec0a98cfe9d5f0b141404d8b98022f640ac8d8a980305340a78c009d3f2d1c1904e998642487274ac49f1c953a4e1a188729d23191c29f49fba46a27ea725c2ab0c1d391e33090fc93470fdc63841798aaa12ec0bc81a50aaa268c29d844b02f23c8a722d18322262bb20bac1750a75382e33982d70c99289e5138c0d23e638a26fbc3131b7b044c32642d785ae36f26dfc0511f7129e606080c30c1d289e53c8a269b7b0b640194cd98c1e187a5d1c00f10ad2be6154822295cb19549db4a9b8caa2e8a540c627099905c60b881a094ff29342fa8a4a94f308dc1158c208c7b3d7c78b866d063517be31e85ee94a7316474d82311d05290e2ad8eef006604a42724a279cda47cc61f4a0780aa04ca502c55920bd22264448e6d046a30fa4d1c5550a7125167ba92a69283151c95c48f1813e068a444c233047a308243cc503230121ce2ac86a08fe347bc91647e786be41ea3d5ca2d0a12285a39cc7ab0a1e1ce23d5ca910a122a0a3c4c54b251d17be2f78a988c7b144431e46138a22184a39cc50515091ab625c844a8ceb07f495f4653892210ea1dcc511077118f62858a908c27142c56f425f84be143c2828ac68bdf141455145078cb643aa1dcc50b15c50b6e541850715210ad625685452759097e5728509157900f62ac834304be194401e86130e720b6c16a90bf168e0d749b782b5048638ac0b98391077246f415682c92112145432186530ce6080c03f91ad0aba1ab42f7867f0ff620043fc87c90e4a3bdc31e89a11436177c0fd94028c7b163c7c1863c8bdf49cc4d28a1f283250ca16dc2db0e720ee428a85ef0caa19fc3fc87a70cea50c43c48a571406177436f47898caa49c43d546758caa19fc3fd87c911164f1447845efa68617bc53f8a4315b60f0c16781fd0bba388416f45ef8b1e17bc5388af914b517be2c79271140e28f216dc7390ab219441a186a1096605ec6f682b50bde068484781a30aba4d2416682db05ba4b148e4811b0256129c07781451bde19d41a588190f120b843f3874d15b61f342ee8a9a8fcf4f7493885dd14b51e264a28a1f07861e223d5c9411461184e2ac825f0ca20d0c01e87390c260b5485f8b4706ba4bfc15a824302e60e4415682c12112093c2c4801b0062145451383cd089e13643568a3b143a268c0fd8e9f088a2902356c1fd25c61cd412e4613807a156412f865106861a8439c86130b12129c847817b0771184e39c85150a2e1eac32582cd0d5a1f9c5208b1514fa2c7c58581fd0cc2184a3f3c87310f222245298a808d5b0d0c28b873927224fe428a85590ca21a848b6817b1bda29e42f7908f034615742be812b09be4b1416480ef1c160d2c3f381fd05be1d1c3a986ad14fa2c7c7b88b0a8d5b21e4a2086ac8fcf28cc50e83c30f1204f450247899b7e2f441ff8dbc8d5b) (ReplayFast.packedGroup 6 0x8c00d834326fd2e9e6ff8d9d02a6306a36fc6550dbd2e9632885530d412c966cb90791ed92a6e2a88559030125862ad8eee808b0114815487d8a8a12b42c783c70b3611147f8482f80aa138a3ddc4af22d50436084810d0a751eb60c6818519591e9e75685ab1ce91de606d80748e2712141f647118e22392474d822b1d051c463888239045e39b2388ce35046638a2387d0d10d711b161e1859a8bb315343e245678a2e3d7a22dc45b191913f66488c8d190e322464c8c9b00c23e640d580e908ee3e7c8a544f9803a01ea26bcc9f1a2e061c698445b9a12061c69043f5992e323464c847f03a60e641fa8814888707f443e4387a316035a180d20d02be054c6d742af855e057c0a98da6855f0abc5e541f383e6057c86142af82aa31120f9cc1702aa2f120eec22704460c040f4405780ae2fc20e5c557236d015e0e5855700ae137c2c4858300aa194434e9089072207241af922b218200ac1e641cb80ae137c2ab8fc2823b0d1c0d14057a5ee155c157815b00ae16242c1852f1b15015e15792f7039605341c380570afa116c1be8bd7023a06ac5e081dd08aa2f520eec48d03b9047606e81cf0e1e1bec22a8bd5091a476428f853723ae2f0202bc4d70a2a0abc06e92f7039600ec1be814d070e02142ab86510b0a0f9c02b8bdb17a633e40d8806308fa073c387870d0df61b743b4809b023a2f040f98bc906622f3c1448cb1175d07ce1478255179e0e245d7411d97b6059c905913d19a1015e28a85570b0a0f9c26b82af01ba072c1be8deb227a015c0d581cf0e1e1bec81d405781ba4bdc6f582af070e00ec0e5808506fa2fcc5f58bed0362018c1ce81cf0e221c3c36e809b04a2047435f81d103e6015c5f1438782b20abe97b81cb0aae0abc2c485150a2e0e1c22185850b1249bc362845b9bd62d1c7d344438aae4bdc0e582af0b12145428b83870b0a2ee4937921e870f16142c4926f09fe157404a8f7b01ba0df44af8967070e2ee45da847108862e940d681cf21221c4a221c0dd1bd63f945d380fd0356073c38786fb02d6147c22a8bb7088312348ec43878cb220bc06e8085006a054c1c381cf0e221c343b886d500ea116c4b490a912c212bc2a384f90f521eb43d88803220a19ec22a8441088617641ed8d6688b7196440c8a9b21ba0a5c3fc87690f4e11fc27e43878cb206bc40c896921522584257919c855f4bdc04a8f7b03960e1c22d8567055e06ac0d8914d1bd63462157c0dd25ee072c04a8f7b070e116c2ab80350ace160c28a895f07ce135c1be815300ba021432881cf0e221c3c38686d50dba01d404d87791bd6480c89e89610f76355c6b88cb10882353415787688f77157c69e89688ef3340467d8cf908fa32c43b482af19ed159e0a9857d0a5e057c67f445b88b615f42978d7e88b7155c2c18bbd0a2a135c1f3895f176a13cc5d28deb174e480c89e8d1b12c10e1e24b80dd25ee02547bd81cb06fa0eec1c38deb164a13fc28b857d08b645340e78d110e221c345d28bbd0ee21eec23e84f30ace25f42b186550a3e19fc2248801176e1de439f85d70839344622d84051bd6340e0a98d0288b737ac1f883e7176a054c67d438787e20f9c06e92f7012a3dec0e5837d0aae0e1c0d581cf0e1e1c3437d87bb1a2235cc2c192031ad613fc28b84491aca11e422d4d738a5e448c67d4d1186fa03740e592f7070e06ac0e7870f0df635cc6884d7f977635ee0aa8ba49a2335ec082816b0a3e1124688857d228e48826bdcfe1174935ce1be80dd03964bdc1c381ab039e1c3c37d852f240611240b68d119a2210145de8d1b8a462eda688cd7b0a4635ca297c5570afa071c27284b70289116e291845b130a42d42b2438787e20f9c68d41cb9afe072c29783f1070e0f9c0c3818d227234428a6c1b1035a340289cc18d1bd60fc41f3815319f63f862028d029aff072c297838725ee35fc0c3818d174e003c047849f094e1f9a592c55722710e1e6bf92f7030e14bc1f881cb0aae194426f858303920e1c19f835f072a48ac592808f21812c967f08b24870f0e1c8444d7f9afe0cfc1c74d1b974e344668884051a3544e62c18cc909c935fe3288557039632c48fb4d0d879a00bc0964cb1871642225a1cfc3245514be29784df00aa060c97b92b500aa2d0a5f8c5570ca246da5a1c187030604b40838b25964a057c0aa8bc0964b2fc40a98d7e8a5f155c32891b7039632c491b857d0a2a13fc97b8b43031a063c0c38b250be242d429791ab218a33be32d865914a132c697b818d030e060c2ab84d70b0633245d3815f1a2d2d0e0c6818703064bdc2ab8b430a2e3df42c184e51f4e33246774b4189064d6a0e5c5570ca2162428a8517039646dc5a08b438be2026450e4b41a5ee155c2c4858524de137c0c3818d261637ac3628bb517720ff45df46c582a633f41ff8cfa8397155c32881cb236d14be04c8a1e83974bfc2ab858909be135c28a8585031a063c0c3818325ee02543288b250a5e42a42b98571039606040109138839734340e5926f1a2234545d38cef1fca3e9c016802f02220d9c33882ff0c9a4a946588d090b2e344c14985a50d8914be2ab858909be14542978659159227942f18073177d14be2ab852f0b112c965928b4302a637ac5a051398ae215cc854869d03020d8c97e802d05ba0cd4047913922994c2e6888d1507fe))) (q (q (ReplayFast.packedGroup 6 0x2e541e78b9104a62e5a1e7c25504ae302a123c645247d08266458599192d03862a8853e812f038404b416d9fe223a2072d0550c31038605d80171e310376048808f06e2461a04bc0dd012e024404782d51e5e038442c85ab002e00a410480970baa031c0148223109e07f460340e1802e00a4048808f05aa3cbc10490bf018e02ec44281fd0446218c16580dfa3f6301a06ec09710b2031401380170052037406f85ab113e052c431820701ca04f41178bc481bf031c064860f018e00a411480931852024406f40dd818e00a41148093012203740708c2901bf037c61985a71219038635180c50126009c04885ab113e03940a580e1027a2f245ea8bdf051a11dc1ce85e70bfe437c88640e58b5623ca06ec0dd0b5623cc2d5889f018a024c04680270122052c070813d17162f245ea8477073a0f6c3ba8f9f0d8e08cc0b68bca81bb031c0148229018a009c06e889f11e6052c09e8bc681c3178443140dd804e03140638029045203740a58bc681bb031c0148229012630a423b808d1726023c5f28091183a1a8c031810501ca30bc3598c2301ba13c4616857d18562fdc07081871f5103760488c1d011e2f94611828f0366024c6148477011a2e4c0318083048e0fc483487711f8203745fb42478ba62312072c08f17ca06cc0498c29073a11dc015801709e6148c2b487bd0ee20f641f883f7079a309206fcc1d0bce30ca04bc0c7018a02440478b9b012e037c32286731e91037e1e7842b01be025c1a58b9b0b4a216406380c50176005c0488029011e091c3248f492686111c7bf8685040e41fc61c8f2f0596039434184f3115e20f447681cd0a920eb2341c0930106023c63c8bf3183230bc623847703662c8a223c093120e246447d84f3088a31e2123c097018e00a42e58bf10b96025c5cd8246879f025c5cd8093011e154429f86430c8e192c2e5824798723f84342886b0bc2235206fc093011a00ac00b80df048e2e2c5ea842b22d211645e88fe1079d10ae5cd8c6c848f025c5cd80c9018a024c013808f029615dc18485511d223dd206fc0970126024404780df17ce30ec5e48c3d0a4610aa06fc24701bd10ae06280270296024c047867305fa0c247ba86470a821a144834247818a009c0a240df90b22f6c06f8291050a2f7c5e5809317aa02345c5816d88aa18545eb40df81262f541ce808f178211f4291808d1716020c0b6844708b2037c8158bd082db06dc23e80630f061bac06e8bc281bf19ac0498bd5011a2e2c015801708b22f441e6868307a1025e5cd85a510b2018c049808d010600ac00b8091011e22e461b91551732091c6be80df17822e2c5e48bdb17aa148c147847d073a2e345eb8097100e2f7c22c8e9b17a210ac1e64097851e148c3c0877f0f061cb437f86eb1c6605b404b800d1be12e3603180e11f7d1cfe3b883da848f31b40498091011e154429f864b0679037e61b91551732169404680270122023c06f8ba117e630f414782470ede1ca437d9119224630640c181891fde2ef2123c09318f20e7423b802b002e0f6c1f883f7079a31a206fc66b0b4a024c0158017012211f427980df18760a3c12383e107be0e641f88c630ace0f3a123c08f01262fb40488c3b011a2e743b787290df644648918c1303061ffc81e40df8b4a0234047873f0ede1bec12380df171a041471942478122023c5f3810517f1037e2d2873f0ee211f40dc80630106023c1478c511f82037c0708be917de46341234b998126317c0468b990cd600ac00b943f0ace0f3c22c8c5c98a304145f548b9917230de0478091230d22e645c8c35063922e65cd891f0122023c8c388a3186e30d445c4c37869e312a61ac091011e30225cdcb9b0d99302619f833897372e6c8c989190126024461b8c510c02179c62d4bf98122023c5f38bc9187a2fae39f90111c6503960468beb01ca2e5a5f5c0df01ba2fe25cdc601018e00a47d785cc972b2e5460482591869216642c8b9b17d62462636c0c9018a15da61cc0c7018a024404782fb1e912fae0498c6d1fc240ac46a83c318c12e6e0478beb011a2e6c06380bb002e02440148edf1efe081c6088c3904ee415413f8bff0692061c0fd8826987302345cd80911872095c780884f0472310276fc5a5018e00a41108c27002e3bbc0488c39045e3b7c7d986c69dbf024461c808d1dbe2e6a42ccf4d0baa174c7f08858a05700ac00b83d1088a3fc68b489069fc300ac00b84a108762ed421b4f4d90c6031c00b80290446309c1178eef840e304274dc0c9018e46e481f860e9ce748e41714e2f8bbe07ec9438fc69bef1a342a787c48c5346bc89b87d10c5249aa6d7d2e1235d369e2ef8bd29ad70d246b54d7f81e23eb26b9c1fb126535c631982de9ad70b0c1c84d658b1a4ba26a6c6511eed348609289729a37193c328812715e517b633983168a5314a422285ed0c6243ea294c4450a8e14a268cc66527a9345e7418db305d63ac2688c33319923d3a684c2cf0cca084c9aa85b50fa61d1a680c09f050133ee2a68f1e99ef1a342c782e899a319441a4909e996307e46914cad854e474a624c30f062607146fb8144988b07f45f045cf8c9a173c0f482a717e30c141104be3854e0bec8e94bd383f62f825e7c1c31e992ede5db8c4918352ede5db8231045a38fa5dbce2f046e39ca5dac3d10a2a0f325d7c0310052) (ReplayFast.packedGroup 6 0x383c5fd81571b0922e60ab815d02be33c2432c34110c9228e54c812712b5225e0908125127105d62aa8174911f12bc10646dda262357a369c2671ade116464e426788be114c64d40db8c9e0b141928b5d01b60b1445782670ca24afc16286dd0da62d540a68b488da71b4c06d8267058a223c45746d3858e1b4c34b8fc300fd223e34b8fe5214a161236ec64f06491b4e06d82c5115d09be23883fb093108ee00e83e881b7193c162832501b6099c32882c5277a2d740ac888481b709bc44b80370c9e19441628251064a228c06d8b7104761de436986dd0136060c098888f1109228e3278325167504d60268134913f193c9554897858a225c13382c50c9e4aac3288159224a221244bc64f112d204e14a82350dc1099e40981090d2e18fc34c86510262068c1338f2e90e3054c5ae481390260b143278870911f0b14327832502b22d72444c64f1f55221632783251691204e00c82c7058a204a43cc49307dd210658385df13bd204e78c88ae84df0b1c1f88885117209bc4098b8516f22e0c20280811659204e45c826f10262dfc5ba8401080a2dec8528b2a90270fc443c426f84de22e444283f10ca20f245bc426f918a223c45c83f10c9e1854409826704de22245b48b6516562e0478e823b16ee179c2ee89f49027223c45c83f110260f9c5954813890a22e41f883e71e3a3ca459e8b771082204c4514841918a0afc00f8485058e0b1484a889e902709944628419057e185445c83f110260f9c5c048138c721adc06d808500ba007c3fb81a90ca211ec46586eb0ec20f245bd8b6516e615f411d8b7d10261a9442048cb852e0f9c5b948c591720fc432883c916fd22e632782c5064a22e42088b7091730b1444788af8c9e0c9459448a38062007479e489f8c9e227c1928b54913f193c0a98897864a2d72447c3f109b922161f888850812102c26e8b30911301446a6488587e219441e483f116fe105c26e8b2a90f319441e44871864a2d740ac8b4890d721ac7248e83045a3162435c86b046a08bc606486b9c5208ec61048659e5e070419a4859824a25ba42ac88914a5213e85280de9083174c4e7483d907a37d411a8bf4907b08ec1178bf681bf2edc41e885901bd20f65db8239047608bc60f48398cbe4e6a419c3ff07e631aa413c4dd0c411a9e07a808089bb03d403f44d7824e4bac78f44bd8cb221e2221c12719f50e1e26e84d6803f02340138017011e110c2a1801f070e12f40ce87bd026512f62a7854710810e1e046808f22d20e1c0ce854f0a9620e200fc443011a023c00f854711960e1c0ce854f1065007e221801f004e005c2f184bd109e04b225ec08d011e06742a788268887110c25e883d02421a9a41ec01f09fe155c7e18f8a897b007c25e883d109f0d0c84c483d8a1620f225ec08d011e12f40ce811b0d4d1ef628a8fc28d4f477c00f44bd803e177c4134443803e02340138017011e04cc0ce9167088620e4288929a8887005c0138133011a023c0ce9167003e12f4353868d0f8a1fd478f876b0ff61e8c1678f5512f6225c1728599088512f6047808d002e009c099819d22ce135c00b802702660234047819d22ce12f400f867700562ed428e84a1226202340478d2f1a2a061c64e46a78a22239225ec093011a023c6628d1288cf04848ef4403811a024483e4387a2d2009c00b8132841b11149e7852482db00ac01384bc818f105c2088d5e803f007c064802b018e3ca4a1f83ee818f007c064802b0d4e031c483855121163ca432584a121423a32063c3870f7a223c353840302da024448c80c7018a00ac01380170a3e1114427902d08ce083446a84a12141213e48c868d01ba23ec9d288a28807031c014808f168e2124322864908051a9e0b686a690930cfc746416d8a96151c0b646a7870e18042f986a71231119e0158017205a212404c93b90f1a119c20484688d4f247c34688fb0cbe1a9c79f89068d4f024c04785510a7a157435347bd870e2464346801f0126023c6ed85f10f7a247c42785f310aa45a42a8853d11d223ec2ae854b27d9215606380c50056009c00b8091205a4c42427c5f1003e00ac30c84a120c51ef6064802b0c0218642508f28880708842e34387803e032401583ee848f191432485c48317381c0a98da8812f1014201401f812e1ef40c582470cda007c1c38684903745bc68344fd997a375c0c48d1e870f1664048808f070e0bec8c3418b848e0b9c00f80c70176024c0468027002e023c42a881b026e0bec17a8e8d068603742cc8827025a21c4165884f039a0484660868b09fa34140c5913290c723dc310481b986e091e123801f06350e1e06380bb002e00a4165820110b1091e06280c7003e0244047919306f61a14322833c803f007c06280c90176031c7bf8387011a009c00b80910052023c61a8363067e3d2432282470d0a0e243079099025a206c100885910ca21c443188270bea048468e4859846a08f411d8e269037023400b80910052081c13b47bd812e21ac11d823d046a031c05d8017012200a404787bd1036461c2cc82cb0402389c17d8e349037025c435823504761ef406480c7018a007c05d801700520e1c18e82071c511ef60478b47186a0d8c451834b123e0b3c330881a8f0312bc293477f85aa3a32341c5ab18ed1666048808f05aa3cba223c189197d10ae2a59276879f)) (q (ReplayFast.packedGroup 6 0x3224075847117f2323403081a9017e054c5c4842d192a0704643808711aa23ec7e0877107be0fc403f48fb91aa0f7464e8c8908e203ac5fc8c8d050e324461e83f111f530f6644815309ba2e2246acbf916fa3232216c3dd193a322423880eb17f232341498b7d00190f9e0aa8c8887bb2fe464683e71712328c1ee8c9111aa322461e8c9f085a0554642442d87ba32441f38b89085a328c5fc8c8d017e07148128c9519163c6414981d3003a318c10b4c3d87ba32441f38b8908621372216c3dd19220f9c5c4871f0eee137465183e717122fe464683f10862109c2168c9f1932325c2d5917109da13c46288ca087bb328c1f38b8919122fe464681a904660a1c0748c5f07e210c4213842d193e326464b85ab07324a5c61e847d0e3e32843bb81c707ba13c46424c638b4a16ac7878c9898bf328c1f38b89017e01e4813820898a3071c6424c47817e01fa1f3cca307ce038c64443e7988e2fe4646823503520f9c64c85ab080a4a5c212c29318be32521f3cbf9191a08d462381a9166a314464d808b084a0f9c60f8ca518be32546318c85269a00bc84d8c9298c70a4c17587150b4a44ea62fc1c5183131766dc8c9698a33c74212c425183d000611a82950001311e0698c47194211f423c8c9919360ebc2254c47838e306660c8c84987b02dc5fc8c8d0b5611f410c8ca1038e072464282eb192930ee842845098734aec64d4c2f8d3618825fccc2f01a22fe46494c2b817e30aa61bc7e5192930be64280bf184630ae6518f190092012c1044c2981a602fc2148d8900f530962508586984730645c44c1f993e057c64443e7994632240af8c93193e307406883e7191a30646428bf985fe2fe260ec47f08ea11ec64c8c9d1936109478e43e7846a0a540d48c8901c600041f884050822105c64c8c9707ce327260cc1531911303627983de9817002c64783e10b4a4542603c2e7044109ee035801f01ae448414182a7053a323c6468c9103b209ec10b871f0ec241bc5fdc5e717934b1464d40e781ce1b923dfc49d2009158e78c8b8883cf079c64780310052008c1488ca50ac63c6c65084f319321dce2e088788ac70a145e48c90889f1234650407781ea3c646428c8917ca00740258bfb192e328c64e840901ea01fc5f78429193211c41cc80770ee61efc369938f089e328428f84f30ac52fee64490a517d92fe6110802d028d2fd621384f91e1d2fce1758f990e3e1ddc278917084f7007c2d585a9193209ec6524bf18b4a03fc64e82a1191e0a6c64882a9194a017c141914b0f8217f43528ca10afa2fbe6448bed82aa327a07fc2a1191e022414d8c910552329402f828301aa034407684750dd61b8c3b086fb0bf617f42f386a30d4a326c65085770a3e14dc64380ff02dd00360dc805f05d6001c7e08f970e32003410d4007800e00249034be985060a6c14e8c8d192a07641758be784361bc48e74be5835a06bc642830919292f7e12982b697b7054c6424bd78612052c5eac1111b792f2664480f502a62e225e0c3891bc92ef61568497173603ea5dbc4731e212e8664e80f7084a32245c4815f193d2e7623a8c9c81c303842bb4b9b81ee03d421486210d363f0a5cccf0d19392e5e00f8ca2972b019407a80d6922b24541a190ac972706bc1448768972302241478fc0971b0a1c1468c91201a323a5c2c3af1e190eae1d5911a80ef0f6c88685a50b563294646807715f12e0e1f98c9700960fc403e4b8187b62df62d58ca296f307c40618b79084608246514b7980623ca25bbcf29018601ea596c47d165a328203ac0e700e92da607684988a630a94247844b089a00c42989323049d2cae129903892df0bfc6494815a18e01ea3f2c2fb19250d4e19683271c3d0aee0448c80800703dc00183f1204d000e5298ca3052a11fc2d88b7516d21f942fe874101ee01941569297057606a41a98c9512de000c6508815090e0e748908b2b19352dd61198ca296d316c423f87710e320f6c008805a96573244647828d03b216c410b87190e82328c5958b3d992a20346444b2b88fe2cac6508c89167703a40d888f29657120c5958c890356321c29b844c965b11dc2388c9b193a024c80d4b2b8b5608cc044847f0eda294e0748c8892f70cc464786c70e3e1d842fd85e7238e326a4b7c48111e6247e0d88c88800716a4119801f050e01840e880090006076464782a3049e094419882b7190e1d0436a80751712247c6508481036e1db248fc2a32036327423a8ceb121b06ac64448f38b5208cc3b68089010e323c409c331190d1db6143806110223c140e881d904a24c5464740018b52204c00080091f411d1678e8c9a8573328c002c47100c60ff43a280051d2e08cc11c8c93191a322c7d88c89192a06bc15c910d0016373215cc745000a3a5c11c8c8b192632241198c8d1f6232540d780ed05160ae4128847100c61dc47e0808911e5001600282330472324c6468c8b1f6232241bf8c94800b169c1fe80ed08e200143b683da91f71db41ef400581da0ff423880050f261262002c399192e0044002828b01da1d1415b82510b4e0ff436a871900ea085c5c48c8d009640c4645825311e738ac647474587fa03b423890910e8923b623f91c3194923a60d4814891cb328c46ac22f204a322a465c5b1073211fc1f048c58692027c0d346e781ae181c373909682af) (q (ReplayFast.packedGroup 6 0x1b5c3a18205056d03860308a53036e02cc0878c87010e02bc7e287431f3e2cf406a80c10546323c0ec805b01c232620dbc10f121a321a070c03904f6328a059cc89087e32640db8ca5004e008401c82fd01ae00bc0598475193a129483140b3821e321c0d580e11936009c010803905fa035c06c80b3191a018404380af01fa00bc05c86ff1875150628f8450887f06dc6528c63004e008401c82fd01ae03644b78c95016632340878c87015e16c423f88e881c306dc6528c63004e008401c82fd01ae03644b78c95016632340878c87015e11ec0708c990b6223a2070c0e10d4606dc6528027004200e417e80d701b202cc6468061021e321c057802f07de169448686e881c306dc652847b087e009c010803905fa035c06c80b3191a043c6438113015e03f42a080e1194106de0db82fd12de32540898111005e2cd472585a50b6e3264634844b193531a66318027004200e417e80d701b225bc64a80b3191a043c64380af08ee23a648680870e2a0b9c7f5454180c2021c47441b7804e008401c82fd01ae03644b78c9501663234030810f190e021c05780fd005e1acc65081b70896326c23c854098c7009c17e80b3191a314611a8ca291d306dc2a0c0b90dfe38ca17ec2fd018625bc64a80b3191a043c089842d186e327424384830a8223a4643842d193a120c64d84871942148c2428ca50b9a32342168c9d090a32642d889e691d3233c5c4908d19250bf64b78c9518a2324c17e88e898a3314424681ee98a3043c6438087015e11b40598c8d00c202e437f8c51194a3f043b880c301fa006464d8e33194212442438c99193a16c41ce8ffb07b62e241f8807a98a303f424a848f18a232820dac1b5015e03f401782bb18bf05bc23b851f18bb114464d4235807208cc11a8c91172a2e22628ce331935311e43c8c98986f0084013803901b210b406b84891939307e2d48ca292df043c1a58111005a25bc19e4b8d9e6a326a4b7d1e7049d02ce4b780b28b8716ec2e1864c861700e40a44297993a07b607b8c22816f00b411140b3805a0882057c0af050600b411080af0166329414b8c36816702bc14180fd005a02cc2448493092a123c64e8c991942326c05b822905ce2e040f68c8509e6416c793906883db00b40578283016e08a459a810f02260c2c1848c9503da307a5c0c3ff17062e2205bc0b3092632642478c9b073a12546508489193a02bc05b80fd005e00640108027166a169465183fd07b61dbc37d936d1c660a5408b8c868167009c1418021015e00bc00c802d166a4db4059832784460a562dc8f82816700bc013802100324db4057828301fa00b401c81130976045c6428451190e326c05985a50b8232641468beb209e3282146d1e71c560cf2059c2290c1e0dc48f59186815f0a0c0108027005a00e46468287051a324464780af113a093a057cc8d052a32942478c9b092632641ce8495194200845c68c9d051a323c1438c910526325405b80b3015e03f40178019004e4db41988327190e38cc37e87711c3e322c0e986bf006e2e245c18b80971b0a54652803909122e3261ec145190930e60d88bb698572e5461145fd86f61a8c2fe4c29835a32225f3c29509e616c45f34c1f851e323a5fccc9917f2169c6514bf999320e6423883f117db0f6c3b88793101d16f664b8c99073211c4031809307e210b401c848d0b7a32946448bed00ca03d45ca900520160a746468c8f192a16c40d7873f17212fb624b84368b7b123424b8039053e2e5421b4533875e0fc427f8497166a10f45b48475194a3cd45f68533191621e42de81e525c92fb65f68ca303e2108c1044bed82be2e225cbc49300720a7c5cb8b948e8b0a1c07481d3042e3e7c5f68ca108e64734045874497db3c7493786e497b70aac032803901ea0e245cb90eb06f52f2614f8fb691f703dc03f46e1a0ce0ebc1d38c970da6419c07b84f8884b00e4141828b172a32421f3cf9f22a50f7626e8c90807300e46158b88807300e41ee8c9d07ce326406984150816317464f41a988523c7201cc3dd193a00e41f38c9908de2f2201cc3dd193a10b401c8c89084a2e2447d8c95038a321437083dd193a10b41f38c9917f232340d480bf02aa327c214902709ba322c5918c9091f70f7464e842d007210945c486e119122fe4646806103520a4c47d8c85038e2edc65048fb87ce32646148bec8dc30f7464e842d07ce32645fc8c8d01a6022c04380af1936321c1d781bf0382070c6428c95194200342778f290852327a212cc89084a021c64381bf17b510961ee8c9d085a00e45fc8c8d0352328c11a84250dc1233e11a8ca2885b03ac64440398b4a0f9c64c8039171210b42118c9707ce326495d83dd0da510b61f38c9901a60fb201cc5a507ce32641ee8c9d01a610b401c83e9119e0e9c372d131193510b65fc8425191900e62d28c1f07ce32645fc8c8d035210846518c97046a00e4372808b18710f9e1ee8c9d17f2323403081a907ce32140e281bf038e32546438ca119120a4c04380eb085a2e241ff8bb6885b311c1ee8c9d07ce32140df8c87010e06a45fc8c8d00c2322407581c5192a0a4c0e38ca107e22eda1f3c3dd193a11c45fc8c8d00c206a41f38c9f191203ac21684f3194207240e18c95190e0a4c0438fc10ee2054c5c48c4711ab0fc42178ca3208e325a216c3dd193a) (ReplayFast.packedGroup 6 0x32140108027007209ea070ca5300b6329405b8c8d016632140d98001193202bc07e802f01aa0aac1528c95191e0bac0708c5f0369016e05b8c8d016632140d980870002326405785b108fe016c17f8c9114a608140ed8b8905d613bc64a42ff80b6000464c80b7191a16c40598c8505320a746478c9503b22fa41758be709e2076c6508c9f023310b42be8c9c80b7000464c80b7191a16c40598c8501fa0084013803900b6036421680d7193a121c2418ca117d6326a02dc001193211fc05b8c8d0b6202cc64281b3010e017c0578fc50dd63e7c3bb81db023232445ba805b002204f41f041198166321405b8c8d03b6324c1758c950002326423f81b3015e021c02f8fc50f8204642d880390741076e0008c9908fe02cc64281b3015e021c02f86eb0eee3f147cf80b7191a16c438a821b16ea00440e98c9107b6322c1f880731e262e2208cc001193211fc05b8c8d0b6202cc0b38c850366021c02f80af01fa00840138039166e0b9c16c8119095203fc7e286eb1f2e1c547cf877709e613d45ba821b1942324400881d303b640741ed8721193a01cc1fe824081ff000464c80b3190a03f401080270072036421680d7193a121c2418ca11d1e326a05bc02d01fe02dc5298e17192102de07f8353005a02dc153829b192a324417f81b4816f03fc05b4353800232640598c850042009c01c846d08fe11c46528c9d055207b60f680d681ff00b407f82a70fca088214bc6b3205d06d60598c85010e017c8588c8881ff32540b38001193202cc6428021004e00e407f82a9036a09ee2368471052e035a0dac0b30002059c07f82a9186e16e464281b3010e326402f80af01fa00bc00c8021004e00b401c8b351f8a02e43af8f2504f6416c650849506b61a8c2bb84bb1c16088207fd07b048e17143238118800302cc6428c29036a323407f8b89119e009c0598c8508520bac64a80af0002169421f80ff171213bc01c856319221fdc64e842d0576323c1988c87010e20440e983531915158e0578a53087e00042d280ff171208c415d8c8f0166321421482eb192a1db4043881289df0a741518c91191e294c11882ba836b10a4173802d1f9e4b741108c91191e0a9c52981b5192903fe00085a508520b9c0598c85005a32240d68563192a0bac64684ef0442109c07f8c9c8ac713bc0598c85191206b421f80010042009c01c83e5084e2e6c64e8ca301ae10b4155829d054e329464888f3191913be017801916ed11ee0618f28887f10fc23d8c94887f10fc5c480b50002169421482e701663214017802d05d6323411080ff173111ee21f8b8908da00bc0108027007211ec06b82ab194a3c345ce447b973603dc3708c9d08e6328221fc0b3183108560598c850042009c01c8214800300bc00083ee842b41e407c8c95200a0bac646400188520b9c0598c85005e00b406a846d092212142498229194232746528c8d037610b41f58c8507e208540008b88885302cc64280af01fa00bc214846d0922122c2428ca1193632740dd808b085a3e5c2778c9f087e0fac210912e887f10a42488ca10166321423681bb090a327421680af0916326c045805f0dd61e5c061801907ca01ec5c48ff5194510a60178f2901663214611821588522fba0dbc6f122a506d60598c85004e00e40da8c91036e323414d82151855107e14d827b805a301a10ac1b5192206dc646829b016632140dc808900be02bc016846d0922122c24980b91f8a328464d8ca50eba1f042f38ff90d4a0b9c2ff85a5045106de0598c850372022402f80af05d606dc2368491092602e46508ca50eba3fe20dbc0b3190a0bac0ec81b5192206e4044805f015e00bc0db872b0eb63f04124835b0bee32945cb8c22836b02cc64281b900be00bc0da8c8d05d6107c23684910926452c650827b194906d60da8c87022e04540598c850372017c0168b350b86085406a846d0922124c114914b19423294173827b8ebe3fe210acb35036a321c08a81170b8609ea0dbc71920a2454a0dac0fd016632140dc81b502de147c10a81b7191a0bac017841f87de16948a9871b0eba0d5c64442158922122c6508523193506de05780b3190a06e402f81b722961f040178215194a09ec2d28f351936179c2fd430b9f2e0bfe1738224836f00bc23681b7042b17041f741b7994a11ec5c641b5816632140dc808900be02bc37f80b901c232340da82a9194a11d464e8c1d016600bc786912b171106d6236802f0042009c01c80d707de1704652847517423ca2070c7010ebe1cb437e871903b20bac6f882150562410a059c02f01c232940da8c470166038465282a9191a06dc1528c8f0032030414f8c9105fa3e64173830a85fb08c42b141b78166038465282a9191a01840878c87053e324452981b701aa021c05780fd005e1c5c38c86fb18be3f020dac0b301c232941548c8d054a323c0ec829f1922294c1558c9501aa043c6438113022202bc59a85a50b6e32646518233036a1c7410b40e181660384648810f053a0a64088833c84f700bc1f740e181c2323464982ff061503865ba81b70166043c6438087015e03846508481183e32240308a531f8a1d0c15d8c8f0546203464a420594a616c45918c8b0572000c64e40018002328a070ca53015e006401680e108ea11fc23d8c9d1932326c20f8b85192e2e2465190b30412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e45e44001805e000464c805b190e001c236847d08ee06dc6504007991200340088ca501c2001c65080ff00ee32340008c990166321402f80af003206b40a98fc1171205543b881da802302cc64280190022324464481531e762e22008c001193201dc64685b1000e328400680ff002202cc64280af16ea30a405b400d802201dc6468001193202cc64280af004e02b408b8ca50b62003464a829d054632446478b7505721b1c64e871f0eee45144658c9b0892325a056c0d5002201dc64680071942000464c80b3190a03f4056842d14a632746488215053e0a6409f8ca5191e1bcc2d883e6822f004403b8c8d0166321405780fd05560a9464a8c8f03720bac80a4027802201dc64680071942016c64380b3190a02bc07e85371936022c0138117194a0aac64a81b91ffd045e013805b190e001c65085371936147c0088077191a000464c80b3190a02bc2d8800d101232542f382a3191d009e06a8011000e32840598c8501fa02b42168a53193a324410a829f053204fc6528c8f0dda1df408b4011800e32840008c99016632142788c9f023202cc6428c2900ee32340008c99004e3254008829d05460aac6488c8f194a02240ec85b116ea47b2008c2050166321403b8c8d0022324c1738027192a000464c80071942017c05780390dd61d845be81b316ea32445e083890bfa32920d9c077191a016c64380af057606d2008c001193201dc646800700223282013c001193202cc6428077191a001c65082eb002306cc0088ca501c212545be80af00ee32340138c510e2900460d98077191a001c650805b190e000464c80b3190a017c05780210b6208147e087150ee21c645ba821b192200440e9903507b6322c64e83ff204a2e220d9c0071942016c643802f01aa06cc04581b7836e326a0d9c1b31922030403b8c8d0166321402f80af00323f0438c820b194a0a9464782fd1f31082e0008c99015e16c45ba8218836701dc6468001193202cc642805f015e0a7c14c8ca5191e16c4044820b22a501de03b81b30536324452980b3190a0a9c64a81b917e106ce0038ca100ee0a8464782a9194a0224057829b1922294c0598c8500be0a9c64a81b90dd61e0c08b8fc50ebe035407e802d007232241bf830b037215dc351813d06b1045e02d8c870002326428f8537100e326a03bc1b30166321408b8ca500ee308a08bc05b190e045c08a802d166a0c9a03bc001193202cc0168221194601dc0028c90840b001c650805b190e00bc0458c9b03db12340dbc53708a106ce0038ca10166321401080270072327424381ec81ff0084013803901b210b406b84871939001e0168007191a06cc1538c07000e32340d982a7016632140dd8001193213cc02d8c87015e03f407f8f97011206d61988c8e81ff00b407f41b3800e32340168c95036606d45298c91053603fe07f85a5044506d664a81b50002326407e80b3190a06cc82d86f50eee1bbc0038c8d037613cc02d8c87022a017c057802d1f2e2e440058c8f07c20a842d280e10452329418886710d4a23fa0dac001193203f40598c850366416c37a87770dde001c64681bb09e6017c05781b51f2e2e4460541b580b6321c08b8b3514a6324414d81dd0b4a03fa0d9c007191a107c6488a5305ce02cc64281bb005a08945f88220800f02cc642800705d6081464a4007836632440008c99036a32942d881b7016632140dd84f3015e03f407f80071f2d08160d98c91000232640da8ca50b6206dc2ae803905ce324c1c4837b1b2e0c8a0dbc001193202cc64280fd05320a746478c9505d606dc82d41b581c206d464440e180b6321c017808b01c2326a0dac1b319220a7c61b80b3190a06ec0008c9909e602bc07e8f9702a64be417382eb17122f6c64a41b3816632140dd80011932017c057801914a606cc5c48c89036a1bac0aa877703b7327c46a807c836b0224647805b190e000464c80b3190a03f41988c9505d6416c7ef83568367294c0598c850376000464c84f3015e08c45be80b681c3123c0bf8450816f42e494783e080b7000464c80b3190a017c0578087036602dc646827b1922076c52985a500b63284279847d0dd61ddc60683e107e200441cc8811192e08c47728b8880b709ec0ed80b70166059c83d80011932016c23b8c9b11da172a02dc05b194a06d464a86b3004e09ec64880e1004200e4529820501ae02cc64281b3010e017c05780fd0dc61bec0b7851f205d06d613d8c91016e32340598c8505d606d213dc05b194a02cc642802700720a7c61b8c2b040b016c65280b3190a06cc04380011932017c057846d091e125424486eb1936328464e877704f5076e02d8ca5016632140d980870002326402f80af1922294c10286eb0eee076c24784950912326c6508c9d04f70e742798b8107b1076e0008c990166321401c805b194a324407081db016e32341758c9504f6328427980270042035c52981b3015e021c02f82050dd61f0c0178a790d4615a428f852318b909ee013802123b6035a102c0b3190a02dc64681db05d6325464880e100b632940008c990042009c01c846d08fa035c8ed8ca083b732440708001193202cc64281b5192a076c5968c2283b732440da8c9514a6016c65280b3190a06cc0438001193202bc07e8021004e3e5c2798ca123b63c6a0dac0e114a606d40008c990166) (ReplayFast.packedGroup 6 0xc42057c30102ad02b62598655220e13a427f83bb1b5d01de04c854f116501d612d8d2d05bd01860748f0480bf163c26340398a0600e202dc0a5033900e625583c70a961332013c5f1174900461a18651213d002e34782b4801304c467c4003868e0e42000c00100720514001400587fe01d2001cc85184600e40328ca3003e000c652800900160014648829f0c06035a002c00b001216940028c9900063294651801f00ca000401c8011193a122403c80d7192e0aa415282ab07ee32346478c95214a08cc64f8bf31879004600580090b4a001464c8003194a328c00f8065007211c41fe80110552035c247802719361e4c1ce873e801700240018ca51946007c0328001166a030407a80f71922327402f8c8d0b7e002c11c8c8b1926012492e81df05ee00cc14a83ab076a1b92005c0090006329402f8c8d0b7e16e465180f5192203dc64e800519320ff42388c8900722cd40058c8516d21e543a1880d17ae3252005c05f191a328c07a8c9101ee32740028c9907fa11c406c80090b4a018c6448065000206b45b487930f2a1e443b8874307b6016c1ef880d00160e7464b8c950ed2326c02581e71d75017e0028c99194603dc64e80f51922030c060801f046a02b2004c0051932328c00f8009191a017c06080c301ea03dc11a8c91015a327202fc0051932328c0048c8d0b56000c652801f1912019401c80111922001c14f8077193a035c64d847107fa12541ce8bed19410046646800500063294651801f00ca00e4119805f01ae12240088c9c80bf328c1198005193216ac0018ca519120a941558c8f192a017c363400d80963c62004c003194a3224154925322a22be48a48be5191e006c6458f190112001464c80631946036407a80f7192232741428253047211c478240058012000c652800509262e6c1f640099946000c6528b971922001407b8c9d003e019400085a50b823234143823300121d0438c821703a2074c6458049001900260308c8f000632945cb8c91194617046468233050e169400280f7193a294c64480af056e32141288bbd0162322c3a28009193d02c60248fdc80c3000c6528b971922328c2e08c8d04660a1c2d2800514a61b1c38c87411656322c0248b9b00f900160018ca5172e32442498ca3003e3224032803901ae0a0c15482a5055632346478c950466076400285a5042e017e38c8741101900166448003194a0aac64a81af054a323c0448b971922328c1548c8d046601841418a53000a3274406873d0ed211bc64d83af10f1000e651801f00ca000400185a50b52169c6468c99000a327402f8c8b0092077c006c00d0065017e65180030b4e32642d48c8d0b4a017c0608b790445017e65180030b4a169c64c8005193a11d421685a9191a45446478291003e00e402f83f10846325c24c82670f2a122c3a19005192208e45ef405f80f6442c11d400581ee2fd2001cca30162001464e8079214a327c0598c8d0006322c11783f48007001464e80b1193211fc6518079192e0fdc1cc83db0eea3e7c02f80b3191a03dc03280390006324405b8c8f11ca1b1a05bc49d201502ce05983d300be02c464c847f1946001464e8079192e0fdc1cc83db0eee03dc031801f191200e48a88c8f052202dc5f286eb14a61efc64840b7a2a2323c65192472482324413b8c8b0472094c4cf40b38162326423f8ca3000a327403c8c9707ee0e641ed877100c617cc00f8c8900ca000401c85cd016601240ef80330b2617147698673190a3e4c96e8f95035a32446478c9514a62e42059cca3000a327403c820880bf001447d8c9c800b02c464c8ca3000a324426e805f193e02c464c8ca3000a3244644842f192e2fe465085bd04cd017e05983d30162326465183fd085a11fc031801f04de1e4c3cb877107b60f7c1ce84ed09e2326c6508c8500be123421286ea816702c464c8ca3000a324407a83fd085a11fc2f9801f0072173480280b3016e325c2178c9f04de1e4c3b883db07be0e74276844f193502de0588c990be617340598ca3003e00e40028c9101ea40146448bf91942123413340b3994600141ee40b18be602c424884850da102c665180b1016632441198239191a322c05ac1df25c902ce0588ca3003e00e407a900511ca3232058cca3003e00e40588c8d0166324407a900481674c3c07b842700fd02c6651801f084a322405a8ca1036202dc64a80b11922294c059880c816f1204651801f191200e459d8c91053a2e5205acca3003e109464480b7016a06bc0d58c9512f6321a05bcca3003e109464480b11922294c059880d192a23cc23a8c9d084e1b82059c0611946007c03280010e821cf438c90b7042e478464d81d119160ebc02480328163328c00f842500ca00e407a900b191e1b1c38b872903b22fec12440af991200044068c951f3a324a056c28708e20ff42d58b690f261dc438c90728013002464481ad050e01846518a53003e01942098bb719421b845cd8423015a11d42378ca519363c6c2998c9525f61e52056c28700c23c42004c2871946022c058800919360ebc24580ad193e104c5b487930e32414410b40ad811606a464d4077891e0a7c5ca405f991206c40d58ca1122a321a02dc47107e64112013c47117062da2008cc99191a0a1c216846d0572329424a8ca11702247c5be9296801b0e9c1d786e4800f)) (q (ReplayFast.packedGroup 6 0x157c42b812d1805215e0118347235a1a8430b8002804b033c012844b0bcd20f61ae8022906b4404288851d00ce01940108015087704cc6c543b78c2e2152165c12124750a4e09e82cf266109b642d88d904da224a141c069175a351a136c06900ce04f46d2806900ce019409e8e6f178d03362ea923280d7019403584a1086e0edc0128015176902f62a990fe815f08b46cf402380460054057828300d2019405e80cd0596080406f412f8ace145c3219236815f09b442b80db0be221cc13685f107ce02bc1418021002a04bc41a91f484db02bc42b828300d2019c0328f9104da47d441e8292815f02bc21d81cd10b21a7c1a4883125520c9242cc43b039a215c06d85f1015e21cc418909d076d215e141806900ca0054011820701bd21461a18e1c90370d2c8f94283801e215c40d82830a36219a141c851001e0a0c8f8885885072144430886d10a2003c1db88d3119a0a0c034806b0b9a17cc007843b0e7a2b946c6889090c3003c81f8859876e2332428c851237221b406680cb10a246e47af866d06f6003c21d806b00d2019c1db889111860d3c09e8da31b6e16ac6dd48519036219a419c2cf1c99206e7ec80ae902b1a3c6e347a78b1a06ca1dbc06b00ca0eda057c7a700ce01944068515015d20360338065004200540998cf88f4f1e9c46988df0236003c034806700ca02bc1a98dab09fe230c32c917f059e224418692d91b960d2c46688d70b622b923d3c1370d120334065919306f610ec8c9806b00d2003c44888d7069e2034342866b0f4e233221dc43b102700540118206887710ec034806510d62142408c55724bd203603480671a2d202611b8c2c88770c9445284a100ca146c21d47bd8aae1ef2087c10f21ee06fc8de4807866619323fbc7f70baa178456a47f7939a174c4f846d18da231f48c78ee08fcb1924322864b0b964eec12346d19c4a1b4463a47d5a2a249623e0d29305c218bc31a92908f7f156c27547bba35e1e5688b85e889fb13f440d47838d2a186227ec4fd031a0614655407b817601ea129c253199511ee1d3842308f51df64c889850abe25f23bcc34106691dde5518ab30abe2aaa370c6590dc11dd62f88ffc8edb145425dc55709d512e63268033897612e401947618d6e15da23ac47509311d7e253861c8ebb15340938ee2827f04fc19e475b891e112a3a2c0911bc11d0e0438f2a8e830d8c39fc33f06691cf67788ef9254d1cae0f785e68e431c8449985d1125d1c862ea85df13151c7e2a7854b12b91c767688ddd1d051c6e2a591e48e331c64282851114dd1c6652e850b14c91c5e94982e08e2b0d8c00141d3856207e40e947018c8a19242e346fb81fe32ea37ac56d23691bce2e9858d0d8918de1e286368de3023413b46ef824a04844ba443b80d610ec45246ed82ca01cc4f543dd8a9a049c99083dc8dd7048469046e99dee44fa372cd350527460c6c7428f85260a3c73546e3a38614e20a1c11102850c1632486450b8e0c1435b46e18cb6195453841b985b206e2137c0eb04dd1b461fe88328d8f151c3dd4179805a05e22b1c5630d99182e2a690da8bff08c48a1446f8aae11ba2fec0f5102917ee0469006833f0b140cf45f7806a1de22f5c6a313f514ce0158532874317c41d045e78aa640222e1c0f31b0116fe1b990ce8b7b1a3c674459f8ab2438a2bac3431ed514062a6850082f300640bc4569868a423a2b1d1f1282114de0a88c008a67005c81643a1868a3aba12fc3a104bd148e19f936482fb15d40be44e9874e0ec427444f5867e4dd2277c12d0262015492644eda4463af2266c5570a2e160224ec2a7044d107e2c685d10a06107a249c5f119a10bbe3ab82ee891b1804925448b8be20b141508eae883f107c7a1447d887a416421d4477a49242047eb446f8a2e1392236c7c90b16166a227c559068e244405b4449861e0c4494e828c887f19c499f82d506e24a7a216c54b196d10a62ac8582884f1aec30a8390884b174c2c68f210d89107e950859a87eb15347c643e78ca221821f0c58d0ba616ca1efc56d1b2d02ce1a280b287bb049c2a681928317062c62543db9c2636d40a98c5a87b302642a78eff04c50ed6250851c8757144457343a18a26142c2888ab4873b015426f8f4102650e661a1817b262d0d6e96f890086b319b42b343578ab216221a9ce011b42054c61043278a2e3c5a185c1fb05f90c063ea8d1885fb1e6434987cd0ea20bf217fc1fd0f921d2417ecd710b390bae2f089ba857717d42f542b989664b8a15bc343034d0ad67a980028543080c10385f11fc50a1e2a586aa8507142c461423b83921acc2ac823b092a09ee0bd857684cf1254725424982a605545cf423b8686068a11cc121024a254a11ac66f0ae2182c35a42338ba2195c7c2422f812a0954669422987663ca210dc3c7229d08660908858842f2a0433f42158cde1ae2105c48308a108260d1804d034108163b5862b0b35079e1e393cc83bf40a47258334804f0d1401341db809a3ef20ecc5df139d05d62b78174836707ec0d982e483a7510c2ce41d186c64f4a0dccb47217e0d740879151062d06de2f882c50c41045e6d38116836b073482941b3a2ee167a0d4c1fb13d9055e71585ec827f48f419a41198be2188208bc65913b903fe017801d02590386092812112d902de1a3838e81670b141c640b19bd6) (ReplayFast.packedGroup 6 0x15cc6f58145067a00b48f54a939bd60c5a546c68b1df52a1e08383869503041c18949478a9e251a49bc54f126d1aae76a86aa94f3155c2c14a718d36186a52ec585076a160a227d16d089e10a2365c6cb12b91bee37d938e94b304f411e816294a70b540e381c3051a0c5a46ad29d062d033606688d5148719a42b348d5819a235439549fb86c60cfc33891ab2496344485f48e983f23e2246ac363186a0cfc32885570d4223a446a8f6091d30d8c19f85730d76428c1c848d78be20f9a449c3671fd920c63288f4a8e5720c406688930a92235c3958ace91af03343288557264620c444985490e56285c08b88e903fa4c9a395c56d0e55224e0668557106219449918893151a287446b81cd02420b943a787090fd5224e4498a851412142c32c81fd02420b943a888050cf6177c4db47af8f5e14aa449c065039a1f141d687fb06963bd42e486cd158520c641889fb1126259a4fdc0cd0ca2239443b854711d1141e2c785069063019441882e71486259c4af8cef13f5290e066865110ee194476b8065059e290c2858a1d26061d1c3a991650696239436688e912c22b52521c065169e2852418c0651062259c4af865913f7142c8624831819a19441a1887709fe25ec33880dd267e4c7c0b9883092f729642858a50906320c4460c85706ad126e1b18c350b0615cc1b1849b0b11224e6d3892689370cfc1c880f90936224c46085be92df1f1c3ec93e892c312bc6b24953821a13ba48fc91f08aa114c66d491f9d6a117c66e49158ae61ae2488cfb90b1124361dd87be91e74b548ac48ed87764d1c26348e9959e142c56048e58966343a46fc1fd132d0abe1578e048527199c14948d783fa2872066c0cd067e0d8c61a88d721d223662b9839111ab0b2446a48d7819a429c1b186cd11ae0c840dcc0330ce22d1c8d581b90ae6060246bc363186a0cfc1c882c10a3a05f246ac41f0c0e3d92460c6450e811b2e4b3850312bd0f7e664818105ba3d3a0bec42906ae15cc24d40338ada00ca066c17d09fe46e406686cb157905f60be864f10ee03344e1864f1576163c460856d0aa20f7c8da92d1264617cc55c8a4f1426175468448c1819a257455d89c303f62a0c33490e7156e113422288c11426080c04c82b1199a38e407880a69183033446083410be2158c55c89c303f61d142ea93db0f8e4f8c31a8f63149e4d0477e417d819a2af446a87fd0ff6230403287c5102a1c7c0be8ab691ab3bc45588a4f25862ae23a2c5d525b5003e00787448973003c25c44f5801e13d2227c00f089d234e00791ba856b003c15a48cf801e489a003c00f000d1b9e00786e6919b003c6b548cb801e382a387c00f0e1d231e0078b249187003c4b048bd801e4dfa161c00f058522ce00790d08c0f003c3034575801e15d23f3c00f0fcd22a60078a42914b003c9b1489d801e2c5a16bc00f05ad2266007941e9127003c8054891801e448242cc00f1139167e007859e90af003c8604813801e3c6a363c00f2069126e007901c883f003c7a940d7801e035a16dc00f093509b62f88562842f15340329276819b107c10b82db02620f24093854d078e1b1c1b892d10d9a15b49bc885704da35742558859019a134a363c1270a9a19a4032912909fe443a20fc21705b6152c4af812510c207ec493426d959609b456940cda542033216dc64f261a21da10bc217151a0b6c4a8854d078e2a14409841f0f362a247b1866f0c0246d4035855d150e1b1c54542db91522a340be8a93078e2a1416d841f10ee2a2434a856290ef3b5c01e4217842e15641a1918502fa152c4368acf024a12b40328067252121b62a58af082fb003c2ac856d1c2205f49b142178a9601943fa876b0e121e8c3fe821700ce259c09181cd09a6064c25484ad02ce49c456742178a9614441e3821690cf15b49684861a23a495a42dc1cd0709216680b89ca90af2b141368ac0907b07f43ae46ad8ada49c4356853c906b242c0354831801e19c435c837926c5204e01c8a84901b07ec2c687bb859e4ba494546cb9b4e270a316c00f21ce430495145318bbe17444e4443b888a1eea136c4450a8e0f1c25691b909fe32e43d0879b0fbe3d8c2f493b50a490196345868d15b601943468abb0d2218bc7268ac480cf0f1c55e406580ca019c88385170d1a2b64032855300ce441c27f86510d224c8c62a406780ca09b4033428382fe13ba136c5530a2e0092033c11b00ca154c25980670d2209b478e856d24e24b446f5858309fe0c7c5b58b6f16ae13cc8ef8ac684db01942b685e6849b29444af91a9156901ae2b686b480cf1a3434780670ada2b32034c3630d99019e01980658d1a1a3c5664033a6c218e432183630d760cfc9338d3d0aa214c429c40258ada160a011c00f10ee43b4126803280431a3c783401597aa0512007c00f004600940358319004200547af866b00ce04cc1368065113204941414067804a003c7af86430aae2d0c4214065801e019c0328021002a12fc282843a801f01ac0078023004a0c6403480670042005428d8517117a2e8c8e488910266049409e8cf480d7203401285171e2e0096012806b1745033e311862d0d95032e1a38394804b01ac469802500d20194190881310d500966e5806b106a003c46b88c3019e032c41e80250aee214441881211c5d00962ab8651001e008400a8025118e))) (q (q (ReplayFast.packedGroup 6 0xb3c09383c70e2d01a6034872e849b1bec01c824d08cf1cf42338922849b1a343b587cb1eaa00e427f940d0e42177c12648118676059c9af424d8d1a248c0fe858f00ee0b7c2d082e504860b341dd811b067e0cec19a84e7249a093239ec1fb26cd011680980448e5f1a2c34689f68e4300e4a0546fb8072177c4d846e38cb2196c53546ab8cfe37dc3fd45bb8aa216ea29ac53504f119062a6812709a916ee32085ba8b8b19dc74c405f8b8a017c33cc5f10bf70d041f345c58bba019402f80390cee155c2fd872109fe19e42e288f312f61aac72085070a8e285a355c0cd00ca1a4c37d87510d564c0c50f46ab869e1aaa2fdc05f0aae194400f91b70e4213fc2e285fb0c2e0d5a2e2c5dd0b8a177c371854f124d1c8601e85dd0e42196c33f87fb0bbe249c6fb89ca8e4300e4066806514b6251c85546fb80ca2d3c50446e380ca2d3c4cb45c58bbe1712030c73d069e018440c45238ada148a307d02f0b09148e19786b887bf0cfc33783630a4600cc9b086b703860f7a04bc097166631842048c6e8c1314fc2b586fa8bf30d3c4e7450386ae36fc7bd43658a8e297a126c1c11de5017e02f85dd0199017e281805e83b30d042f8886504f209f431f8ed7209901862fc806080bf177c2ee89c303b20d9430480390bba177c4d385f10dc219fc3fd8749049a017c39e85f31dae036c30d405f8bba01945658a8b0956017a126c5dd00720194126871f1fed18261b2921d0c0b00e47ed45fb800610a41ab835f06c2215a1b2c5dd0bbe00f401c86e100ca270c1b289270a9a435a136c01f04d9018677888050ece1cf42408fd314ea06c403045c5807217744d345bb8c8e15b4371806a8587152c2a38a2280a70b0c1a28390809f013c02981a686ef0ddc30491d48b73153c49444bd938226e425e89ba8b2b37ac5434535a09a09f2298c671267a38ac19e44bd8d1a12f221bc67106f22452022d1a3008a10f2210c44525e500e601c843706e24b448ea855d0ada17cc2e885df084227bc4f385470b1e223a245c5510d4110de01c848b07c6128421b85310b2a14d443b45958f06016406d8ecc8a6319dc39085310a6b142c21045318caa1a2c992443786ba2d1c85f8039003e0f8c25084370a6246b40b98495056914c685f8039168e0f8c8a88437054a12840db853101a61254247824f005a2a6c0c0890b237914c601c90bf07c610dc25082d5067e14c45e78811099510de25081b71642187c34d82c10592093c00d80311e321ef42c283d120e210da298c1b7217e0a945a3801f083e01644fd860e899717442ef89d50a2219dc390854f08cd122e2e885df13e5108633b85d110810f8e2ee853086cb285456284cb138900e601c867305aa0d745a390bf06ca2d1c85f835d05aa19cc0db83e286cb129c24f836507c738ac5494365803e460430280d706ca3fb2189c34723c50c462a5854f0a8e25b2187c3450915055e16a835d168e42fc94e815686131944259864c851b007c42c811880730a343de8038852f177c4ed41a586ee035a089c69d0c35016634a862080730a3402c86050c0619cc33b8325022608742dc8039003e0b540d283090392204c14b830f172a17ec11d8008861f12843ba8621049e1a5434e864d0a6a0cea01cc01f00b2180c302828d094246b408985b9043a19dc19286010be619cc16a81a500720dbc34d869f0d2e154406b8ffd0c9a0b1c779931680730d2c25080390b01069616a8b4282270b5433b832500b2181430186010be619cc00f830f062637ac0e29095028a00bc0898311052e15440d2431186962b4c01cc4ff15ca00e2182c5df137500e631d8d5b0bbe1fec4ed879d007101661468b210be2128430f8ec71d9e19cc33b801f064a165410f8b9500b2171421b8593206e1cbc0a28cf880b30a34590869b09421e0c2f8861f1d9e165410f85851f8613fc00f8ec7172a17ec10e8203214219cc1f185bb08420c44166830505ae016408d935922fe196431dc5df13c90c4676780150cee0c94326831106e23b1c76785770a6a4c5a2cac28d164217c433b83250942428433987010b8e0c4c2ca8deb262d0e9e1d3934c851b19dc52983250c760b5430081d909fe17cc572834b0ce60c3c188860103b213fc2f98ae5069637ac146463b85aa294c53c857d0ce618ec30c85f1214238ac2ae84ff15e12c966d6815318a52bc699e8335237e076253cc6730c76087c53c80c3093e482253ccaf10aae1944339863b043e4c8c7158b25165a4b02529caf116d62cd4529860103b1294e5788b6b16de2cd430185f314f215742ab801f0d4648b440e874914a6192c16692b109c9294e3288673052a12cc81785771026294a5b7c673269e2dbc7ba4b358ce618ec10f85c5166a2dbe25a83a710852dae2ab86470b2620bc1e6884296af0b5492c8b4381620a3259ec0d71536432259dc5cd0b8e124489645038bba177c4e2850313852cde24f80d6966b418c59a8f288c77173438085c70c76164c114906301aa2cd6061920895e319dc12f851d15e12cb634e8eec83b317740ec4b2b81b63b3a592c01f2192035a58bc69b0afe186257ccdf7102a25b2578c3c90cee0c9475c85df043520be41784e495a7407c2538c2f0b050eae28583aa959b15647e14acb8bba2a12242c48504512ace0e480d6956346ac24a924a867b0b541b892d1062e) (ReplayFast.packedGroup 6 0x2e3a206c6e502b2340a176c2ed1eee10543918419081a104c63246299346382491786288da71b4c36e8d5c882b1c8c20a840f080e31f220acc6b082a3b6a3f2cdd1224e2f62124cca90492331a391c7230fca10242058c7e8fcb31ec2088ee68f2b11349d8909689fb460c5ee44279166109a223c4fd045a111a186cdeb06191cb62ab8f2c8b4f169c2d485ab1d81169e73c85a71d091a0e3418c270b4e30ca392ce891d0e0fcc74547239dba3b6420b8c668e333f3c88f83908e2f1c5c9098c17046238f238bce71101238b22e0c5c122751a0e2d4868284cb09949c546e1982230541f98c0e8da31e546914097812e1b42314ce091b8513b627686291d6e314a360d06d2276365a356c07302c519ee4d4813d13a1196e2a886ac8c770f1497391b08c6f15342a289848c631a342c786368c53486c1f98c4c84831c8c12045ef925a151449445218ce201aa216cfd7056210b2165c4b305960ea429f450da222234c46543658a960d92102c67d0ff61ff43e48204804b154401244d38c62134a13fc091011a09fa265c5910bea3462233c5f122f9100e22281d48523100c42c8d0101ad075686585e9217a0a440ea443b895e4ba2183c3070c990e6e346858f0b364d4c36142cb89661432009c01305960e6c2858a6c8737004c288850b0596196c27f80450cee2b8c1fa867d0ff61d2418f917302a236ca165c39b0026142c16580451492142c4a581cd0a9e1a347e683ad09964664370439b80260b2c33b871900260b2c285868d09fe01141cd854714d2441c926811b077618a21cdc467073e0eec08d87be8597004c32d82cb0736142c2888a21188627421c2c3c708750b2e1c28013008a0e6c28585110cb60b2c4b5439b802613fc02285570cb619f43fd8749226e0eec96784ea85970b3c1654385808a004c1cd84930a22142c32d867d100a1d9c3fc87530ff61d24167930122e605440ad82f3070a08ac4e8439b802619dc24985ee802701140098521136229341cd84c714050e6e02280130a4226c45268681100a1d9c40186f90ff61d2431d839b129918ee0098521092621b453145218a42004c022865b0cf61fec3a49175260207ec4984521807a011432d867b0ff61d2495680130926275c221c1fb260110b60c781f704c50e6e0e6885b024210b417240138736004c22144c78d0220143b388010e4a0ac47eb81f70482056499444b189623f5a221c0450d021fec3e4844303f6348a25ec2b11fae0b94258c1590481110e6228992873719e4022839b00261a342218fca885b08dc0b2439b802601141cd86810ff61f24445842d134e26a428a84b08737163c0fd8e1883eb05e48ad4103856646cc0d340618aae2092009c04500260e6c022865b0cf61fec3a487c91a4607ec08191751251004e0fa8045097a196c33d87fb0f92348c8d787db2196163c3fc87530e921a3416790c503f64c0c263810300264a2403084a9095e276c68789d283eb011432d867b0ff61d240fa84bd047245ca25ec04507370e6c2a18716873701143468fca83eb011432d867b0ff61f240fa839a8963222476b439b932a348a0fac65b0be20d24022867b0ff61f2469183e703f612f2081cef10ff21a3432d82cf0c764312009c0432196163c346865b059e45cc0fa84c725120e6c08180130d821cb425885210bd242f414882448f5b0f142684523819a2afa02dc14921ee3f2405f805a82e3051c0b88148804746540114475868a23c21f1c3e30fed03b60768474839f03ac0e743078c8a148a0bcc02f02f1050e183814289af153426b45bf81a216fa3bac68d198508be156822e8e7b03a45c9420d8a8e0832294c5470a51073e0d881ce8e5f4dcc45e4721859e4f7238bc6810ff61d243e4868d0b1e23b48d740cf808a3f2c06793868a47192c291927087a301541e8463b8b1e44dc26086c28c4f053c6e945c592d6152456f45b98a9e151c4c144678ed63f343e586250b35116e0bd910887eb051c7e484b7246d08561b18214852f153c2a3892c8233153c2a5897080bf0b3c3204045808a0d0446b8045052e17c402f80db1d25017e02281190942017a14bc039008a17c400f82970ac6017c3ba80db0b7220942a1855108b6189a182c2c50ee90a5e02285f100be00e433b85c5052e1dd459082ad01b620942f98551060a17bc9008718860b437457287fb0ff23bdc182834f08cd0c16942830526a237dc5544297926a0a5c1fa863a8b8b00e42e2804488cf1c8491a84668a7b07bc29e46e38c7e1f9222dc68f0d1a1744587444788b61eb42238dd88c4f431431392c727091aae2b986ba8d231acc46c44cb8cae1b8a022c0450f7a017a022c4cb008a00f42dcc5d10bbe14444ea44cb80be01143de84ca871b0c841c64045808a017c2ac85079f8613fc01e44c58a963e02233c0390bbe248a221c54b0a9e2522126c54b0b710116022824d0bbe153c490424d8bbe0934221865b0a861a440fe8507098a16e2221c54f1261093601c854f1245011602285df049a196c49089a119ee0b3c34686ab08863c7c27f846680d30b3c0344467823626648838a351339093601c85df132501a60908f1e808b00e40348677063a017c12684ff008a1c5c1018467169d1c5e10180390bbe248c0fe809919950936101824d0cb64314233c1fd16c5093601c846680d309340348b4e8df7)) (q (ReplayFast.packedGroup 6 0x32c00944f183f6237a26bc9a507ee10445ff419f878e377c0f881b72302067c1d084970be6090c04a93e90f0a11aa210c3c709ad08de2a38420846307f4843422b828e052400c80bf1e3102be0578231046e08ac44484f1178d08de60884f1178908c642e82370462364229bcd8b117225fc29b815b178525fe45c8d7b1751116e22d8576815f25fc2788d93015e2f2a316c2b10c59269670a840517f9268630a88c6931f472c96b4447a0da1c4c2c3415d888e05440ae8bdc931301fc07b8588849f093c0c0931693070a747b6497f911238da27cc3ed07d6030c27c46878cda1a1a274c4e907d50b5e07f812d05ae2a024a9d06d22761ad216cc2d91eb1191e32186468b2327c44fa859112a525c615883d88bd715742f549618a962af24a9c9e313f227ac0ff89f4929b2b545838f4515e508362c8820c81630b540588336924324cc2ea898a86234b0c18848fd931a049c57b48ed95e6049c4c54899824e2762445ca29024e250a430c0cd151d20664dc83c5136d1dce0fe89a089d303fc274474b802a3d440a245eb8bd61d2a31dc1250c75191e323864b18911db61e480968e57394c72b83ff0dc11bc607c8b368dd30b5428646258c7e21ca311c35d24b1024604886f08b7705dc19d42bd9e52418c24891ac82fb1c5415e817c8b7300c493d40cb8cee11b416280cb060d11b610180b688071a3c4b040b3864202ca1dfd30517c10c2648086e90f8d0c1e022803703e22f82130c551264507fe2af888a823f07e413040cf8132469201bc0370c46047c1b880cf0a8e19c401c8307022e47542dc83bf0cfa17cc2c78457141d033e01b8623023e00e405b8677040a0eec1e1872b073e046c3b640378c46047c0678623007231146d3811f0d4608141dd83c71032266416a83710ef2092c8f380dd0ce200e421b886705b606048ea8037119600bc3b99308823f188c16a8039023e153c2a3894d03fe0c241dfc5b9022e44da184cc73007216ec01c898f13123f1c33987fb08da0c220ffc623007231142a3854f07760f0c0ff86510a864c8a0ffc93d24a224da08fc6250c4600e48d38c4517c20e7c10281ff02360eec1df80bd26863f3440586590fb225fc47e8b0d1606047c20146258c4600e48d38da7040a0f1c4ed45bba5e244da183c651096616ec1834623816e004a102c2050c4a188c69346fb8a9e1bea417c2d506111ebe345876a8d230b3c3458f1e873f0e7c311862f24751396272882f1a1a138a24dc12510c10b2e2a982ca88431a34210408f811e2cf20e8c1d10935014e05d805283b302fc0ec44278a921eba056c553015903ae0758c3882fb45b40be42b5830603820dcc55312a6441a05bc0b7037245b42138367156210dc15a4427816e06e433b889922da0d1c3488426913345b4476836b068e109c2b883211131109e8b68347235a129c213490d8132090c93248ed8d760e362b88573083e044c1c641b98cee06e405b488b895e08320dcc33f06c61b340dc8321071d20c627f890c816f02dc33b921d064217b61ae8fec81970c84065432d865a227205bc0b70bda00e46228da7134917b605b85ed00721b7c7e387fb0f92369c3de8997111626822f6c0b70072369c47640a7a346404c79880a7017a17b205bc045106225c44c18677064202dc490497191da276c4d289b5078e25c44d1d177244923b63458fc70ff61b7c4cc854b0f8920c633b81fb11d920661e383c30a45113e00d8718816f113c05b80cb09fe0d2c40c855d1062185c8d64983988a2692490cfc70ff61d2417f892122ea264a4bdd17525d925c698189a4901f509c407432b83f60caa4b7c1fd112d25366d3824c928f07f44cf49359a1615b4452491585aa2a4c19b47d58aa620920bfc55302fe0b2a188c67106820dc43ea933c819f219c18840378d0200dc0678fcb0d1e1a349419386921748dc41792b491e30b5419f835d217e38ac18645ed8aae183a087ce2b021e17b2476c3211c91109e24f842691c3049ca0491a891b315cc06b48d58d3e0a02469c54f08d1232e46a91e6917b45449cf471190d63cec38845978132329a0f4d39903d1128e25191b2805300a4015859686f3180459041a586f20692459cfa5204a09f2447d0130b11222642e8c2704563102316c25d282e4e0a306c96f1a4514d62f886b10d6618b2148c5f105210da62228af6857f0da430642a38be2030415f82a30a6921b62a78547130907561df81d490cb12b44ff46659fd63fb2331c66514de198c53d46658cca199c58345ef8bde15242a689d28947128c78c485795ee15344c646539ede466a23ec65308f921062a7898a80cf0f0c03345bd888a16f2404ccfd2409076e0ed858887df420c0ed80c307dd04660a68bd0806f04642a587fb0ffa2be2002c037000920162a78424861b0c3419b4803839a064a157c68b0d1e2c62127c0d1049e0aba27ecad9088a2b3a157c33503820cea124c249241e0964157440d881a13f45df4801a2761c4c30c4723a04e3c4c39147f7878e2572391c4a70c41128e25185888d5315142a689768b67035495b44b98b1a16cc470859c81270074018809309721132177c6610d520bbc40f43e191c20f8231bc68b0d1e2bba21ac63715da15244b943ef87de10d20f3c4ad03cd1b961058f3508651b761fc8e5c8c4f42242c444479af2189c63f4415888e) (q (ReplayFast.packedGroup 6 0x59c8f44021812a27c451f8021131602cc55682b110b628fc0fb80b3155a0ac4010898b0ec61ccc983404189fe21da010c021163a08441338b11263602cc556834306960d3c53d82d500810086108826716221a3c1a18b07095e07bc010933f25a2059c2ae93ac804308441338b1106962c1c25783430042010619b816726be2c6a010c21101662ab453d834d0696198c1338b11160e12bc0c1890f07a6191435c855d03de0b3c34782e90d26202c78f802107461d447b182df0a4e075c020816884cf0d2c0598aad23e621443258a7b1a1e0d3c58e421184ce2c441088095147e07f426986930ea249848ff426784221a3c349876b0ea21f2c04a8cd505be18cc2d0922907861ef456a42118422151c5884211812a156466a81ef163a152c1088af30572207a108c5470a962c4457985eb1bd907be2a3854b1622239457940958be202cc55681ef069602542f9834107ce2bcc1088b1d069e29ec16a8b1b066a090c2a587748423084453d8b1b0be20d041f38af303de0d2c13386b90c8a18e419b8ed70916059c4c58b11271249f48d44267960e17c41a083e715e612ac58d855d0ada3c245884211812a2c6c1a085f303de0d2c43391e9259a4cf458881670aba090c29441ef812a19e457982a9131615340f782110d664b4458d8a7b024e1a348e8421183de099c58e82a913160d042f885f30cf211ac27f82110b0d11ae579846b09162c449148f5c88d71a2c2a68d1b22be17649cb42a9868217c40f78679122618941548b1d08d646b4108c4a1042111ae1a0849503bd0aa635993f70b3d07be2f881ef0bf62bca0f7c2a915aa07bc4c584bf024e11ac0988b4a88d70d04093854d0be2122c58884ad078223847bc8a7b0f3647a47b193af16350aa60f7898b0f7a2bcc2a680b3155a17c47fe82ad01b60d042458b110d1e3c2a0f7c1ef15aa3b5c32883c907862dca0f7c5f11ffa036c76b40958be202cc1a083e715e60254061849f0c3a036c350848b10e6150c588898b095a11ac58e90e70ae22c6c33881ef11da111453d831d11c23b0c6a983bb2106247a04ac5f106820f9c5798913012a036c42c848b162212b41548b1d08d72c6c784855f160d0aa61ba86aa812b17c41a083e715e6244c30e875f092e128456a854b0782084458e894d0f421e943c5875108d6025413e8281049607c406b9301086e29ea108c68b15e6152c3b5879f129902ce05982a906c606dc74a918081670aa410880b289a71a3458d42e385c640843a785a106071e8c26940eb850a03aa154ca3f16361a34154821114f6210418142a9842229ec1678347147e2c6c15487b30a0e046c17087470ea62c1c1088a7b059e45941a584d902ce05ec26d45078ab206848ff8b0702ce136e8ab8b10855308441548a7a86071dac154cf55267627c2108c35d168e084431c82a9060627c419f85071dae156428684db04060f8c0818ba68a0f059c4c588410242141c3838f550a1a0b92283c1970132141a154d0bf22a20aa2108d0bf06ba4544108450d83ee141e7f68a3e89b73a4c34d850689b3000c2ac8347034603c410482c5014911960928464899717e44d3447f824a04844ae4189929e049c53240af815e1c5a080c1890202021c031847f051602e437f854102d5121e2438ab2897b0fc427c8f8f07d61c4c01781470fc912e600d9092879f00e4065831e811b204c046823a861b001c80c42118422188a154c35d067e0b54186429583922242132c6931dd63f32122c55f01a908f609e8ed50fd9087e09e80d484230cfc107c2d5117a245206ac0d5019a2b2441c8ac30b1a2b142fa89c503f617542ce860d0da212e43e387d1048641a43e987670e4e1d443b784cb0b6a1ca45288211041e42fc12284bd1509035611e80cd159203542f98ac5043e2b1c32a80450f0a1d6433e834b0ff61f6c9f4824305aa1de210fc0d5158a08f42f885f30c9e19ac10f91c1088a2b044e281fb1f761f5455a423d819a2b2406a85f300ca28540fe823d14a2251454280cb158e19ac81f84ff007a257c090821f23a108f611e89c4848f00e436f423d942a0334564823d150a099436f824684cb177c123cf7f158d08f650a81fd1b4e0ac4563903f09fe00f44af812121a6216a10fc54b0ace2ad2072c045234d03564e2823d158a163c0fd80cd15920994563864f0ce6091c7bf821f0b8e173438085931e52371424280d50186039406f4265808a45ea10fc23d043e19cc3278f7f207e1a1417b82fb0552099430d811305290aa68508619052b0cd42f88e2a84cb2d3458b9322848f08f433982030b7217c46d38ac70c361864342826520c6091c2e68fb10ef108f63c28ac70cd640fc9d484ff14a207ec56282cf23022854101930327ba1d3439b803d12be4c1c156823d0c3e404c42790a525ba0f3a10ec3710d6d01ee00b807a81f7129c07d41e5863619b419241158c9a079408a88ce83bb0aa40ee829505ee1b8a102c1a70346042495f41759ebe19a466c4129808a1e1433980ad892604a45f0821d0d1a08142a39305096602b40ba893524e5081610288311f9508766d3877282530d0c094812b0f0a194410e84db0dd108763c2867709b2087405b8493040508762ad84e3096a04ac32883250c8e087484c88a889b34264095878509b204a4328850d059a13fc08d8f870d011ba63bf86e88f0b) (ReplayFast.packedGroup 6 0x15442418489106900ee12a85510ada0434854808f00d6122401d865a811f42a42b685510c8614e407f92d6807715b435c803b011d095670890a900d6122401d856d0d7215440868255011f07040474255a15201ac244865a848b4474268423b860e1baa105ce231c360fe460242098a061efa0f6ce4f03ca1a220efcfeb0721073e0988536838b28a444587c0837b049c3e041bb85f2051a0d7c1470a6d06b62a5916324320f0406a41ab959e091456e418d95da143c567418785aa232a0c2c73502e33d5499b416b8afa46e20a1cb4d0c3104fe53089d52676289209ac36123ed04762d3871c822b07ec0fe8992821726344a793e31265041e98e8b60820b3f240b84101868e09f4198811c81fb467c92b40ef88122eca076c1a30412380a075c1c904f5039e159820481b3011489b40bb86e20b5409f40ab92fa0f5c4b3409b8cd64ea2049c34b1229018e48087d10ea20b7c31782fc809b156401b403b8ada01ac15586b8806b175454f40159eae0642002ce01000a005461080351b42053440b8d42806b005461080351a86056c73f8f9b1cee00ec2188e7d08be3e94667403b800a01fa01ac015184200143f44015802a01b40af8e7f03be05646a18353020e00d401d80630262137c9018e77025a03fc0268ccf08b2117c73d820b1cf9018e0e291ee807701b419d403580da37ac1a9401580da05646a1835305aa3f22002c0bb017e00143228e01002a333c0778c2100c6060c0ac82a91a86013416b4015894e39f422f8e77002a129c73e80c308aa476473d401580c600d46f38015199e061c7004015802a001401a92031bce018c0c18e01030a350c0858134806b001405f82d5006a333c07782a8806b03ac002806303060ccc7358089065e39d414780151d0206f41568035184200ec7004035894e39f400a8e8108e6001432486450c960fec5b3806d006a039c22a8a271cf6117c08a8e7680c738040318ccf094e39f400280931cea050c6d0845f1cee05346a1835302aa05ac73f4093802a3a042538e7d000a02fc04981cf06fe39b407a835302220512049c0151d02129c73e83fb101d018e2538e7d002a3a04239800501b203bc0788c211cda380402e8063028639d41bf8289039e11ac386406381de0d4a00ac015015500ee0c68d43008e3cda00ac015012639da00ac0051c0203f41fd84a71cfa03642698c2101ea03bc0258e6d199e021400a8e7f24de10bc73c806308e20404082816b1a86067401d80ed01361b6c13487691cea0a2c11d8e8482d710bc8d941059c02134c610804b01de333c00a8e7f020210bc93780f5000a192432283fb020a3a0c2e5896323b6169a082ce6d1c0239d41c990028203060c0c3818d1bce350c26f90e481fb06bc0d68e750286368200ace01000a192432280bf16ce055400a8da081db001432486450c962d9c12a88071cd500167008005184203b40af8e7e800b129c73e80ef199e0404002847b1cf100160778ccf1c0203b473f8005094e39f40498e7708aa39ec1d4844103da147c6f38187035606ec0b580fd020a3f946d041bb8e061e5c137409381de024c66740ed894e39f41358ccf01da040622f8e7681db0a1470080f51cda09ac66784a71cfa06ec73c800501b2030c025842f08aa39ec1d481ed0796379c26f81ab1a8604040768e84850b077c002426b800a03bc0ef426986960dfc39e8393114d077e700834d184106ee00283fb094e39f49378e771d0606ec66780ef01e2308442a8e6d21661b5c22987d71cf64aec2d280450bc906ee002926f1cee024e253845f1cf9001674083a31cf200140498cce81db117c07640938126129c73e845508be39ec076ce7707521d6a049ce85012603ae73680f50157308470080bf0675024e0428063094e39f423983fb01b20a2c07687910ed21d0c0dd82b8800b0e8c73c8e8101263a0473d808b1c0203c47368063094e39f41fd800501d639aa002c0f101de129c73e80c10156001413490cc800b308451380051c5102ae36c87970155024e2538e7d08e60fec06c8093093102ae1fd84a71cfa11cc06c8498812703bc03184a71cfa11cc06c87930f221dc421180f11cda03bc61084a71cfa030c5b3828905160a1473a8e851cd6112c05591c3072e024c13587f30d5e16940ef43a39d02101c24a8e7b075e134c61080f5074639b2269ce0109a605646a143a385160e8a269c06d017e136224ac4a71cfa11cc24a87930daa134c73680f108aa333a26cc31506a5134e1fd84a71cfa0a2473a84d3199e114c73b84d908f6308226cc5ff0bed134e0778c211c0205641a9906b1a8512561fd84a71cfa115466780f116d239b2203c4a71cfa3a042398407199e03bc0788e6d092a308402e84a71cfa11cc06c879108471d0c2118352892b0fec2538b691cf9101e2038e0088d71d0c211cdeb1bcd101e2538e7d0186117c22a8e771cf636e478e8e7f0846057c61043fb894e39f406183f108d639fc20383fb1cee418473c446b894e39f4061846b1d0610246dc8e7688d7129c73e8e7907fa3a0a1d1c75b1d090d361a981591fce350a19dc35302b20c546a142b99bce37ac6d042a99c0230841a981591f46350a133cb510d4108b61a182d502f6214419d834b048618b2108c6a51ccd07be335851c83af048449441699a822efc1168d48816722440078760812b))))) (q (q (q (ReplayFast.packedGroup 6 0xc3a0cfc5371f4a003465483131b8211643728dce827305f47be805b207e06bc09c8a07079214dc7af819f001904e607c8f7d00a2016c81f81390ab6124c10182091b36046c0dd92a901c506ee1658946835f05f407c8f7d00b637040d7924f23b906be81f8133043614dc7af8f19033f19a4176417d9efa016c81f80f9068e42640168019005e22a481b8dc104363d7c334843905da3c6202dc1470cca016a09cc0f91efa09bc09c4175a1ee06ec19b4139840604546cd814700b7006402d40f9868e426407c8203027202fc06188cd0ab210a40be80eb08e904e607c9243040604e482485370926449207cc0511efa156450880f902ea3fb41a390990fcd03e62ac8a1106ae10a4028813d02720d1c7be80f901e603dc1c882490346264c0be80ea82eb04f409c8115241e37f440b814d01c905463038f6c81cb080c67f8d3f027a0452028c05102a227447be89ab13c20b3c1e3812521c2266c2a580e5033d05764d1930282a305442ad80511efa26ac167903f13be27843de80e3222a266c2e993dc82a301447be89ab125604847af866913ca153c34840d9a2ee48ca028d03f1efa074402880d92486051c3ff853681b30364101405180a205440e88f171efa05d40ae811b035e25e453591730a9e07ec3a7870923720e841768a2f102e02640f98198835f057408d81fb0baa0d6a0aecf7d1e2e07440ba81af12f204840ae41af9efa3c5c0e8805102ea14dc036815d06a60484109823f074224ea0aec1fb02b905d67da90f7028e006401784f480a307440d785c300a236046bf80c1018605d20d7cfa502a207447be8333035e10e20efc14703be00646bf41af805e06ba199c0ff07dd057e5d58d3f02be347a113c121024a25220aecd1f1a7e0554679415181aa0ccc2ed81d11efa01cc1a6835304260574772807f09f208ac47d80c1044e1c940ad81511b05057608d8f7d06aa0894016814702b90d56616815b17ed0d4e090894a869b035419985db069a3df453681fb27c20b921a6c333059e03542ed8073042607ec739433b9dca46cc27541d1a07e07447be8a6b059e0cec570833d824a0b8e2a581fb078e0b8a19dcf5f0c8640fc0e88f7d14d60b3c2ad84e303f60eeca118b0486673df4535810d01a90c3e95983d1087107462ac81d085db030406184a5059233620e8d2a90b4a0bb418782ed003a01f42d28031005603547c7871311860742187c01d00fa3df4018822501aa0d1c327830f0b7240cc06f430f803a01f42ad83c90c510bb62d280d507d615641a38103222a18a41e492d304110b2e09e83d70a1212f46e48fc91ad107569219124825b0d1427040e5a4c61f4206ccfa500920c3a021c0d901ca010c27f804506520eec17684ba81cb039402180450c261a3c7e6830b0cb214444e840e5825a00941d5804301c904b627f9107249a0b2c0848055025a13fc15440d98772144c3de81d480870ccc27f8045008600941d58fc70ff61f6c32a867704be0ee406c83bb08ae118422e85e90be6128449f843d204633b2199c04309fe0aa418341d58a160352021c547008a045c199833b01b219f43fd87c91a46010c27f85430ff20e6c3ed850b11d63114169845703a90cee2858afe8667151c309431f8d521712181d10713090a7e14f89828233202420b840902322eca0a7cd8717fa053c69442f98d263fcc3a88d7085e704943e042ed82360e7a16bc06d27b10ae62c6844303f617548bc42ab83f6080c73041b3824e07ec17281b306061d3a154c17b0179075e09281d683ff26d44d689af0b1a26c42fa81fe85230e2c313428f89ca190c2b3428b86ee44a2144c64f1d250a1696f82308417135c10542838a9649d2135c54708c50996328872c837704440dd4047808e128a10bc5730a6907461f882ec839719c419e4033806607420b1c349052103f617b88bc80a702fc02940e3819a035410b89a70cce04f41678065139e072c4e181250a9612ac92b850523fa03f43cd86f70eaa1ea42b086c302c2058c8b282f309f6038c1aa85af0d79072e4e782650396156410b89a7059e035428b826b136e132c11e421784ca085c1b889cf06960b5433681cb01aa01942ac8941138e0a0c8ac842b13850a0e0e5817b04ca193c8e5938f0a79085e13282d50cda072c1a180b1041e21448f789c702ce085c06689ce842f03542af826500160a120e5c0cd139e072c4db8927042e1b244d34217842e270c1ac8264842f035410b89268397249c13281cb1386153406a88331efe269a0e5c28304ca3df44d3892722ea1d1c3a687cd00ca40fc4e4858d25d212a40e5899704620eec421821a8397099432783450be2122c4e384ad0396270a142d03f13860a0e28b826580ca27340228283124e00dc2a781f104c90a0e4e589cd008a03344e7858f0caa3c0c89b821b0ca23b5c278427d80723f1a137c5f106822812135c51708520d5c2ac83470c9e46dc076817b02e64002134d3a1122909566bb840b1ac509060f88036823b07ec15882ff048104361e185e103f6388422140bd85964932047c3fd1a5501ae0af8b8a8077220c28b8282804b1bd4685856d2152023c03580250cd243a488986110c2a129c37381c10cb50096854803b004a15b4250851d0bce2d0405e406b8ada1aec290803300d6190c6cb831f0aa214e495d849d023a004c010408f8ada) (ReplayFast.packedGroup 6 0x7f40118087010a073409080148047008c657806180ee01842a1864f2645018603b864f01520184043808b01061c1c3828f551ec6028403b80890cd202343278023107e237409391730682226c2df843f267e0dc496882d50396332410e80ff0b6e0772041c08d0046021c04280af010620fc30588dc815f008c03a8087010a20b430588aa8107008c0438085010620dc0928d450a0a20ea050d0bb0a5612bc46d40898112008c42580751176023448480870116021447f84af039a109a044c0a1011a49a405787e10f6e02f404580890a9e4362057c08d015e432c05ec0870116240c6fd88f4815f1edc865808d120615243fa40a1804602843da87df21962112050c08d004620fc043808b1bf620ea046c0770c9e098203bc08d120a009448e868b0046211c04480a1111a07f403b40a18142239c328808d04c22412050c08d120a009448e868b004602f4423408d80ea22dc0118847010e02142a481090f721c2c041c1cd0329008e04680230e621f640574023811a008c075888c8047021c042811f02f6008c59c8ed68047023403a811f122e432c3ef8821004a24741a088b70106028404f80230aba15ac2b78de901ae228412592ae823f0234482811f0f6a1f7c057411f811a0426043808b11f212bc080c5470a5503fe336820e811b156488a808d01cb1564954408d811a0d0c50280a901ca021c042854b0a8e0f2443d88bf11ba07f41e1817b1bc6078c65940e581ca23cc042808924ca1cd43e585471192465c42f40e58552151c440408d8686281428b8559015203fc2a381f511b901d603a80010a2e0234072834704de042443d40e580ea040404680010a3613fc08f834501c9047e04380851052047c43f40e58c9e152c054848b010e02140928d45035a20fc07287a4823f194c305410180ea000428b8087010a047a046c0010a2e021c042808d0202047e41b8f7f112a153c93641018002145c0468347140a02a42a388dd010a0224946811b23fd03fe2a580a8811b000427f808d01fe1e943a892ad02020d1c084c54b01522812080cf7f105503fe00084ff024a146c0d6408d8a9a02343838f550f3e049c267408d810e0214305407580ea245c86587e101fe2234046826511cd03fe86587e30e7603ae07c886880eb01d4075884681f30214044811e81d7153c05440e58e16182a046c075108e021c04287090c1501d607280750ab20d1c1b0835f242a17c4162863f0202227404f91ad011a1872072c88d122e0346042808924b501d67f68003055a0d1c041808701160214044888d10d207dc12d80750e6218d41668f63066e1cfc8f981730532241437893a70a5902f604380850a0102be865891680d722c401288ba80af046c0909435060500a6014864c80a31cac370840b0db900b65a486a0801b33244854001805a00042ab800d051d00b600085570c9e0d1c1ab802d01da21ca016c0010aae3c5c32782910e2a0d1c3278f170002155c2148291072228440754001805a15647be8f1700a2015c1a3800d02060d5c000864f02fa4acc7628291057a03b408491250266113c057402d801a000478b8f7d026201ac7da90f7028e05241158057005a00640178f4101a202fc069869f04423eb479483910cca3f5420a862921aa11fc0af40a3957220cc52a406b801a01ac47d81ce80d7162409885370aa21a7c006807f09ba161c1c88363205d00368dc8fc300d61544a1f8c250af640bc0068f19003a41c4219406b9f863094a1f857b08f9015e7d38582808f07a438c403b826200ce7d2820480033df402880a300ae1424071904101f200cc01d83f50aae000402880570a120c140714001840625ec44782970e8e00044978403125900063a787090e8e04f40908001013202f44cf400180020664023806a817b163405e93050b2e267205ec68f087500ee05180f902ea441a019c0a301f200cc01d80bc80673df4051805100ae155c07c850901c6410401981fe80af03e402b80a30ffe03942ab81db0741015e0728345027203e40d781390146048429b8d311f4a000402b84ba81cb04e405180f900a23df407f812b02420392095d3b3028e16548d184e681ff028c07c80511efa046c7e484b90fde05fc09e8d9b01fe038c81f81ba81ff12e43f78fc9027a366c82089471f9204f425c9041044a369407f811b025616ac2d48dc910f237520bfcf7d014603e407f811b13260454172874d0f9a05fc82089af04620eec8dc843905da205a0bfcf7d01f23f2425c87ef022a46cc907417589de05fc926413981f2028c2ab8139125a06e401d84b30c1104e605185570272046c07c8f7d124601442578ed5052504e609780a39efa3c5c02880f9033e028c0eb8131049a495c3cd87530272248c09e82cf22ca0cfc67f834b02e904e60288f7d01f2067c051824d24ae1e943a881d7026245cc172833f03e206bc09c800101320e844c941af9efa051c0ef85948147075c09889290cf633fc0a381490b2a0064051419f81f2075c0288f7d0a1214140718929135245cc167874d0e8e1cdc3a9916506963d7c19f8645060a0cd4486899881f3014407c8509159a038a0becf7d068e15640828f7b02733e9429b412b9ba63f246bc40f9827203e4249812b041103e609c817d1efa016c07c819f04360f246e0419f803a3df402d903f1ebe19a4176819f257e)) (q (ReplayFast.packedGroup 6 0x50e4074849b14dd03a633486710cde03a40108a6505722762074c6710117022c009408599a602141298cd6816f490c05b4053846a0afc1b18215186a014c46c40778d0601da072c0010c79032e07f80cb02862b82065c35901962c240128afd14d620547aa844313bd032e53580cb153e0d3c072881d103e208c3a487570ece45cc723814d070503960658a9f0d16039400a90750d262b842a7849312f100569538de909020d3c16787670ea207ac1c0838326023d1c07481b10029039651781fd01962a7c07f89df0406039408e813900e6035209cc0cb1c9204ce9f7831a81cb03fc51780cb153e0ac42f080d502661d8c42d80e512f104ce07f874908864fbc53540cb8266032c000814315c2146409c4143824a01444ef413981aa17844ef413393be2c140fd93db01960b3c7bf8a6a819704cc01080cb01121fec3e48039027103fe07f80208273348c582413383f6277a095c1fd05f9048e4dc81fb02562a640998a4701121fec3e48123152a1744480413382562a64091832b152904ae4dc81fb03da2a440918a950baa04ac2f88a83100201cc1eb8e610e4631d2095ca0b03fa048c54a89b90406492409587d115061d44172823900e60d0c2ac83c902060f0c607412b82562a645058123152a4fbc28d84a1148e161c16b847c8257282c0918a9511d226e2091c12315322a5c009804501121fec3e4812b1a45048e3358e4f137207ec091412b83f626e2091ca97207e13fc3278a8310ee0f0c11c8fe8823f3c8c72f410f8286186a084c673168e0d7408790be81ff369c4ef40f9840600da00ac015164502e600a80b881a3005435f40c5818a07ec07140c5807203143fd8088818b1f2469182ff2462286c092834111ae2aea05dc777039a1df2059c571016501461e381fb05c618cc31a85a125420a0a014c6a3010e0fc401480c5040602ec982805081771b348c880f905f64fea028c11f13ce00a408f899d018a04243518f0113423b3c763808701fe0ab41f886690c9e16340688901135a1f441bb873b172a097412186c1017601447a084b705b1047e08486a3018a00a4780808701fe047c4d083f102460aaa08fc6a3010e0fc436041098cd23d7c27f86a3010e04ac2e98109018a00a4982811f0fa21d44099803d05ca04844ab413380524c1435180870256174c08482031c7e0fc43608e6107ae27741588a2c8257042409580c500522a9c51b81fd0406279c1588e3e82571a8c04380ff021319a47af91b50c0215f430f40d183fa45e498040c580521a8c04383f10cd200041019305021203fc06880c5017e034c1b5870f038e41b4095905d214a2e9a095c3f113423984091ce6509ba0ffc60d411f9a462c3c51c924913d10346351811f094e0b24068905c823f0d8c61a815082131a8c06886cc81ff17842e989e681d707040e190e8805300a435180eb232603fc0434101886e0c6a07fc3f1063603fc36682fb01f103fe2f883f10cd21b041f886210ace13743b640f98cd246d43008b3a805305ac3518087148643a48c980eb063610dc17a82fb06ee0fc4334864f0052121430085cc805319a432784a721ce035c0b6802881d71a8c7f680d186c6004205ec0012251001e00388c6815b143c23240a98a2e0002043c011010e033405490f90be22c5451d81fd0f7a02b2057c2cf21c102b67dd8aec8153004404380cd21f21ef4483856315da50e40108b0113d61d148e287ce810f021c045c00f0195021e043801300720efa043c0130cee0c941884011810e2c640458011000202362b381e5064d022e0458aee8023021c58c80110a362b42043c04503522f82008c9ed00222c642f18bd280230044335808b0ace2bba008c9ed00e627b40fd808d147a02a458980110e9a1f3437940118c9e20942a1808715de0b940088121130d02a62f88a3d011b2c4c4f685db011a49243e7877b0786106c1eb8b028143049494c408d8a122c0a045c4bf0f12021e4f681fb09362c0a042ccd3045e095c71a4083a77e04c203bcc3118ea16c4641400f886e492c1b391ab156219c419f90bf05aa23bc00780530a6101d601e943900ce01d403b8abd15b2419450e40778a1e2bdc9dc83290f1a4d2a03ac4fd0a1e0da40c6406b84062d92030c3410aaa05ec0bc88d7277d008e3458970802b018403b87fb0f0e005404188e2802b018400a802306fa004c022808b010a1f243c3806b077631cc2cd846907a6162c2a38673105e240a035c7b100d61e1c3e48061002a0114011837d0026022c0428def11a21bcc1e183d311a619cc056884480d70184043808b095212cc080890280c3005402290cb0fba1ff403a4023802a0114050806b0046032c030827d011a246a050c01500460284065408d891a0232050c1fb03fa0054035827d004621bc449884c811b17241e94089807201d2035c06b0045020e0458085220501ae3fd801501960054022806b0fb6432c17f8569110d01ae05b8014804700540098023105a0054043808b116a034486588750fba1f8424987fd0f6e22ac13e90bb00d501de00a804500eb010c34040619a46445c8654023802a060c183401580ee005403a80231156145c429806110ea40fc1e980f927ca4922011c075002a008c04380850a9a048c0cb87070f3e466c4564015802a01840118087010a073409081910e0e3d5492a82e4802b) (ReplayFast.packedGroup 6 0x1a5430d40598942016206dc651026102de02c80b700b2193c32883b516d9033602c864f0ca20ed2062c0590c9e194405b83b5165d02de32786510942097a02cc02d00b1020e2dc8f28805b020c016864f09ba2cc402280db04064c7459340838ca200b41e48082814710642078b7e810700b4005864f0ca2097c28e806596f610445c3402d805a1a6431f8e8c805b020c016804516e100b6016808300ca193c31c863f0d320c94190838900722d7c0518317200a038c10740a38d2e1a6434a8145062a00641338f3b02b22cc2016c6510106193c34b8b2b005a0c8401c8b5f0146071c52e40a3818a2d62016c6510d2e1a641c781c1005a02dc9df408381ba193c34b86990ca2036c10180a3263a020c5939023007608143758b4481072d6c32783210d2e1a643288159019a2d140df81410105037632780dd01b64c72071c69707ca0c3413840dd81b61a5c101889f05820b6c20f830d0f050196164806481ab45cc08a406581ea02fc327832516ba22bc0ac8065062a2212066c65102b2054c59f81d516a501960328b54818b1a5c34c869502a605345988f3904cd028e3278203020d00b634b86990c9e194434a8131005901964388b28808f4c745a2402d847600b2011c1f90045002e00580650002052428b80d5018a193c8db854301ba3dfc05180e303f60cfc3358551008e15fc23f8131027e1884101814309ba05a2032c065019a002c33585670216035407181fb09361c7c0a4c00b018a0a22085c0c500160a244ae406581c607ec99b8065019a1d3c3d1800b0cd6159c091919b01a9019603280e3024207ec1728ee30e9a1d2439b8763085a042a066c0cd001603740628a8902922ae40a8834b069e29541448963039a057c50c91e902ce0f720afc0dd02922ae400580c50512258c032883c82a3037454480c500160544144896282a303740a48ab900ca07341c185d90ec50526066800b01ba145c2ab81490cda035452a82cf069e08f20a4c5670015033606e8151001619ac0a480cd14b60b3c071800b0ace0cf42914151819a2b5a0a4c0e3001619b42b38523024a014200ac7c50d26207400a40dd81c6175406e8065061504fe16283450002193c43141398d261d443e2875522e60d3c723814d075904b63a281fb2421037606e810b8a860314005864f2646417c1a1893681bb038c00592490fa21d440fc82e50baa150c062878f20be0d0c2a78951023a056423b40c58216033406e8a1f018a296c981874d0f9a0b3c939869b0016019456d8ddf0b1e508c55f83bb01aa412c254851709c5031608580cd01ba49cc50f80c510c2002c327866d01c63d7c27f887712d2061406740dd81ba038c08584f10406031434d80650f321dac1858ee30e6e3d542ea811b05be18cc1668ff3078e04e409686171d8e04fc13183d908be1164731844b089a32ec01883990fed04fe085813f001504e61e3810b018a038c005812f14260ac4091412d801604b471d81391c721164131813f825e284a09cc69b0c9e263c2418cbb0cd619b409f412d8d36125c229845f0c3e38e4131848f1976284a06ec5470a96038c08584f1018a0374046800a81bb0314509871f02462adc1588275045a293a062c69d00161a6c270812d14360314066812d01ba295c56d9303059e19843a38753043e0bc2062c12d01ba002c00084ff0696295c981874d0e6e00f44b280c5013242bc936824302ce3022096c00b0272038c06e800109fe1a6c327812d040613c443b8143818a13fc005851701aa0f2423f81311a761fdc172874d0e9e1cdc37c87a324ae293c5098a59260d04e606e800b0d3604b409c80e309e2050c33591910d3604b4101869d0c9e37fc0a4839102a246cc1158d41029a36720a8cba701be4ecc65641498d3a1a6c0a441438016000406e869d01c61a6c096820309e2392409c80cd0c9e050c0a4c38909ba428c7288ba71cd23e9c10841438d3a0e4424e80df109e3d6c03f4139819a296c3908a1e82171a74005869b09c103767bf800a818b002c28b871e8017002c06287848087010c01e406b8a9a06f2005c00b159e01940358a1d03fa03744b3854901ff048477140dd819a002c0d5855900d628740058acf00ca037455e8ad90a8e3c2425493f081bb01ac50e81fd00162b3c0328545024a3b8a035c00b159e0d0446b8abd0a8a019c179400b8016287406e81fd01fe019c1e4806b04be21da07fc651008223ca06ec96700162874032883d157a12cc2a9854f27e1002e06e817b0aaa002c29e40dd868217c403289670a9e1dac3cf842107ce2af2005c0d50be20d041f38abd0956033456e865f0aba0194005848b0c7e019c4b0915d050e06f440d86ca8017033456e85f106820f9c55e80d50aba01945678ad90a8a12ac32f858f0d9e4ae49f9800a813f000432782c50be20d14431408b81ba022c04487fb01fe0ddc21b80e921ce15641a481631dae119c06d80d7009e027c15040ff807200943e486a301fe1f14347862b0d8a021a07fc2ff0585037601b8203011603742f8808b06ee03a48738437004a216406b875f0c0200dc8a48371030d03a609c86690ce2022c07480ff03f626ca074c6391dae19a4338808b004a19bc010858d26d2391407492e90e8e46a4490810a827319a4338808b0cde00842c6802526d2391498e87bb01ff19a4338808b004a))) (q (q (ReplayFast.packedGroup 6 0x2c1598517012219a404f90e70be20f242b18953012e15f407986b9015b06949d440898122160c2b885730b1203cc06b80010cd20a2a022c69b11a900d625a85930171004e0228035002619ac81f943f1542159c27f800b015a18ec09140458026150c2a7854b0a8e255409180110966220c28b84e30236031481f83bb141a032c0fe828480272a8c0098045154202243fd87c901c2348a01ac035137502b6175800a806b07ec0658035154608cc1678a4901121fec3e48744806b00d406580ad0022038c07381230a2e49341dd87a681cf0144071c11b1106049409140ad815a048c071811b025d038e01a81fb06b6032a056c0cb03f6038c256880d149219b40568e4f0015038e345868f154a009400840e183f626ea016c02d0e950376016921481b700b424540d1805a0f7a066c02d10ed03160168ed6817b00b411440b9805a173a05bc02d17c5028e0168e92812b00b4412408b805a23da03ac02d076501c60169088809300b4139404182621bac1918d5680770b540844039824225f2008c01100e2010401c803b0ab20d1c03a8001020a145c073800b0092297c4e98adf00e604f42f08bdc8093010401c800109fe01d4005854b009226b44ee89e910ca0b3c3338630809301040058039000213fc024408789da002a03ac0391efe0044038c9bd0082002c0398071154e00e401d855900ea145c19d8a9d0a120f5c638906d0e26133203ac011137a010400581230a1e0122038c0410022002c01c903f137a13fc024808d0245010601c851b1e2e00e428d8001026500a63458138802300b401c803b0022010481f401180ea00e401481fd0022021c038851b001602b49e58ae880e3004401481fd0076156401c8075010e1a2c038808b0ea21a4c04a80ad00164fbc1b2409595d249244e9408b80720b94092921714bd021e01d87c70fa23bdc3ec875105be0b94166812515d20d0c87a8aea80eb00e401d8559005207f4008851700e20d6401c8517207e00ec05e8a730c86163423791dd02360eec9d182e480e301c49814029812a28b40088095005228041a782cf007200ec2ac823d22ca145c3aa91fd144500a604a80110d4600e43368e4f0406002c4ce8073260a00e401d85590f5601d40248c170a2e288a008c0390052004203ac8fb0c1e01fa01cc08b0072021c03a86570bae19f43fd87c90de5022e01d8039002201d40458493010e17740948c45146d00e60518075002600e404ac02d012900e601c8074808f1bcc023403981121fec3e48039260a348c05b40a3805a00ec2ac932308da01d60168075012b3b5c01d408f8d160be203ac03b011e0254351808707e201d204ac08f15da28ec1578011078e07f404a87af23423fca047c02d011e00ea050c3c3008d0256016803b2872023e3de88770016142458040718e8e3bdc76a8de880cb04ac2c68477031e074a02ec3c50015013601c8be080770c1c026800b00ba00ec0f6405d90da0134043803b1556261409081cd0d9229dc34586930e1606d404781930696025451d404d805a01342ab932300ba01c4032803b155607340908a3b03fa0b943a78709011f21b43f5407180ca048408b851304824af2037c02d2645013603282b500ba0fc401d804d1556063421a8aed039a028437b86ec809b00b403282b5022e144c04580110d16437495e87fb03e201342ee85d905fe4c8c511406580ba261408b85130cfe1fec3ce806501c225b48bf86350f590196496802d0aae01744c2803b12ae144c2f184c7264624f202ec05d00ca25dc28483f100de111c4c083d70ba624b403981fb023e31d2037c05d207d0196032803b01190196098812100ba0fc4037807300ca40fc2878ae9005218dc402406f8262048402e83f113a6143c1e283c91ac101965dd82b300fa01fc4c48387003202fc54d405d807613fc28b805d00ca073409180491379019628b84ff125a01244b6405d8a2e038427f805d15be0c7c05086f702ca01cc4ee405d8a2e13fc032805d00e601bc03880e1007626f449685ef13a6495c72680a122be12ac3cd87a50c660b4416986f70ec61ea43858161100604ec0b786fd0e061bfc06887c307aa0ef41d284f708f2159405c83510705019628b813101c22ea41f888fb1b8a34d40478d2e80b30b54224403b80ca00ec051805901121fec3a4803703e20b7c166833f217e07846f9824e816f091c51c40a39efe00ea02cc05900cb17b401d4059930a00ec51d8059004242fc0078b15048600444f582bb03ee05c43ee405982ae00ee01d8059060e261453b86fb15d90166183803b14ee27ac08680478f7a002a01dc0010a2e00cc00584ff007629a44bb8adf059e0f14320403b80760004019800b09fe011c4d6804983f6119201dc0010a2e00cc00584ff12da297c15a813d22ea1d3c01d89d2808f049425592ad0e9e1e8c3d6403b8df21ab2019c51b000100b606e80590d321a5401680490406081c0f088b2805b00b408d8033016e193c32886eb00b2193c7d28f7b064900b602c86970d32194401d8695005a1a6405182810066193c02340338ca2022c2f980650aba031406687f100661bba066c0b70c9e0f3a062c0b70c0a00cc06d86970d321a5413340338ca2016434b86990065028e7d2805880cb016434b8585214a160a02cc0cd00b2031432883c90016028c03240dd805a) (ReplayFast.packedGroup 6 0x1440594015802a00ac2f880a306820a8c97a832d0c4100ae00a85f10682036c00888d700de0764121800d0c42125c250806714e217cc9f487e10f1a09aa00ac5f10682036c46b80a3001e00ac00a836f03920c7411d8041026202ec692401580560b1c2f8834101460a8c007837b0b320b5406b889d0be20d0406d8011014603d446b80150c3217cc30180210baa03ea00ac00d0d1e0052015c34106ea00ac23388588057439c46b80e8802b0bf401b81fb00d204240f3400f8be20d140398ddb058a06dc8c092f5093e129c152813501ad003600686790029003601580e10172153c00680df001e03ac349873b019e016200ac09501720054048c0910021025604c809503ee016204cc0d10a96003406f800f0132042c065834f019202e4075810c8217032405c80150022003c00680df01d6042c428834b021b4a5402c410b8a960342064c01500c301840084015801e03ac0688545002a1dac3e586930ea202e40fe8d71017203440fe9279012a1684264803c802b03442568545001e003406f809901d60324065834f0cc20ba400a880b059e2a342d68d3681930b541a080d10a8a003c04c80eb10163d8c064855f257243bc3c04037806e35ca022c0370089010601b8040807300dc01c40bb806e02ea084c0371131015e01b8056820f00dc0e240ab806e02aa080c0370311008601b802081f700dc2c840f9806e4c7207ac03710d9019e01b806681e700dc72240f1806e1c6a077c037114503ae01b939081cf00dc49940e3806e250a070c0371319037e01b8aae81a300dc57b40cb806e29f2064c0371615031e01b89f8818300dc51440b9806e290205bc037148902ce01b8afa815b00dc4ad40a7806e264204fc0371465026601b8b1e812f00dc4a74069806e2762013c03712e500360068073006e2634013886d012e003c9c88068812f00dc00685ed14f9025601b8af7131a003c9c8875c812315440374027806e009c0488857131a2bdc007939125dd0246030800c804f009c006c0370056263402c8203148207dc00780990122002c04a851521fa155c053800d1d3e332a04ac03715ee23f40284091806e04341e185e114fa415c9f3402b80b2080c2ac803d09fe0d5c7e1802a80b300dc4fa40538ba6002a007c03713ea00dc02c8aaf0122003c53e82b90042014c0684059812a0dc43388091004a01641be8324812b00dc53e8025002202444c6854926d21a4c3a89280812315640378037123202441ba8373007a13fc460837306ea15641a188a50c8a22742c04091806e00940088b0b095e29049b486cd00421634825931914f9020e2598010809b4b74112849d175d010e40d8010806f1e1401b81f1009900de02180c5006d01ee90180108087010c07c407587760f0c40a800b24a20042039c55901b901268ff8010808b1b3435c86b7004215742f9820c8057002c0fd83c3002e00ac47d8c0e8057002c2f081fb0786168c3e7877b092e005c20e84ff0fa21d443e583c905ca046c88388150021005e039800a800f46e428d800b0092020c0228097002e011404191b900ea15c42b980490a36145c003906720ee00c400e83b12566464c33482010056170405b8f6c8057002c20680df043604640a74017808a020c03a80492372146c0058097002e00ac8334017853e01d42b9857101ae03c402280832372012428d800b0a2e001c04b9067005e4acc00b819d0121011603a85710ae646e428d807b008a0a7c5ca4045a372146c159808300ea15c4024800b0a2e001c0128f23012a011403e91b30032007400b8451033a225c3694095a372146c6e24045812a011420483f319ce398412c8ea6808b02e402283fd19c6096472c4095812a027c1fb8ea11cae0964670409f9d52399412c8cec812b339475282591cb902461018131018e075c4b785e11cca306c2058e5880eb01d433486b90092464c9d48389012101d66cb86690d7201248dc851b001601d4041809709ba02466178584810746e428d8517079101d6334934d23260bd403a4049a37219a42be8d970c2a47e496893a8808b394c12c8cde802f00940758a9b056e0602003d1b9000e146c7918517000e005c2bf80490106146c1e4804481070d247b84045802e15f428d85170016011404185d3236a0862041c517026219a42be86b923263ed420640458a2e04c4003851b002e01140058083177e358c1fc8d6c8107005c2be86690d72365c244801f013e129c05640458b72418a00bc0070a36005c36082350105005e28b851b0eda002a003c045058e46e40228669000e15e435c90e70d361a7c13f829f06ea035a003c0170192034c2b880070b09005e28d800b0a2e024400b802b00f63ca41e580970afa18546cb4091853e035c4d090f28113025c00540458cd2022413b8045012a02cc6cb900f012202243348277012a02cc35c837501c102ce0128573016502568dc8095011203ea04ac089008a0254012851b00fa022402291b3017e231400c81810cd21a748fc933f275102e675183fd1d39022605c8f150002022434d869f04f202440658101018203842b8858681830244044869b0d3e09e405c903f00023c5406580c101c6454433489150635038e10b858681c3035c44893d6819719a4079857b0d72365c24481a50635031e06580c701de2ee2065c255177d022604480b98a36)) (q (ReplayFast.packedGroup 6 0x1740068073011601c4101803b00660f241a3855902060c640828003007e005c0348bab25660af201fc00d00e200fc0928319000213fc01d80330792086c0d687a50ea2003c1018059068e156402d810301aa015a02cc00d00e200ec09883190406035469d403f8076275c006803b00e2007c4ed83191352000427f80030066274410d803f015e016406e8998811700ec8c44071801a00ac019807080173b94852807f00fa353c6aa80c3003a002c1f48d5080e301c401d8003026200e2038c00d0076022c1e49191068e0e3c1ca909909ba0a74164808f0ab201c48d6408fa0da121c043408b8066003203ccf8f004501a60348ba680d7399460a80b91cad01a602b80b90176304201dc0a90019008e01d8c4f0076008c75f402ba3220032012c6170115008e06d8ebc802b03940064011a07e0036011800d03fa00440128015019600ac345804105f100ae00f80c6802b0044012801f0256023c345810a801b007c0068015002202dc07c802a80471ef4011402b8d16009401180a105f100360078003001a03e401180a11fd1008e011800f003e000c07c801100561a2c07d4023803e01ac01180150181008e00f806b01661a2c011806880d7008c00f806b00221a2c0128023003e0be40fe8015020d01ae0358011014d01a600881fd01e9008e0088022804f151c0304023878e009c034801f004602ca013c01f0029008e06081230046009a01dc03b01ae03a4629403b81e23162010c021189a038475940218016037c62740158122005401082d50ef2090c03c816700760032010c07902ce003407580c5004a19e401086930ea243c49af4079801a0054062802506820ce412180788043009408080ef0052008405940959d56039c756408f83fa0bf4315867481072ee46ba80ad1aed01ee5dc8d7701ae359a03ac01f1eb5015e6fc8c0f02a63662008c011003e023c0fe80cd001a03ac27f8fbb016602847f4805705f100462ac80c5068600f427f807b00ce01d4041864b002202549c792b30341020e033855906864c5c00d8911034501ee006868b011e0d0c2a384450ed607f486c8f5505be090c31a82cd102101d6041807b012a210c03a935a811f031400680cd09fe007c05b80f91f760304050808f1fd2015e2a38056810345b42994079888a436201ccd590072353c7c78d5101ae03a45d88d5501ee020201cc0c9017635543898d508043049c05340038006008401c800f000600840eb80cb12de080c1e480411cb100e6019823a8007046c8b680790072000c04b84a7093e1f9a04bc34702363dec03c8039072a000c8b68097013a204c7b34097868e046c7bd80730ab2068403c80a50186070c00f827a80730b042ac834703421b1c01c835680f315641a3858500e215642c2849f094e45b43f380028043046c0108079007313fc06640218f7a02a40078557007203e4101809707c60084274809f1cc101e62ab84eb0b12160c03c852f0a6d025e09080a9001e038c00681fd067e0284a1182cd059e025c33988f106ba09a2085c121014d04266d6814d1c1903ee0128ee280af020c02b40f5804a0be2079c4a107c602a404640f181c23b2a076c51d03de1a12005c3f3001503a61fe800a81cf0fe400540e187fe002a06fc40b0015036e20b800a81af101400540d18802002a067c5db0015032e2f0800a8193102400540bb87ee002a05cc411001502c6287800a815b106400540ab8a12002a04fc3d70015026628f8576802314ec00840958a7e004203ac56b0021019e0bd801080b31544008404b8d3a012a01bc343006d014610780b080971a6c076403b8a8e16f2012c54f01ea03c433c80e3096600942a180e703f24b8c3b280750096025c339803b064a02b47188b5680970b3ca11800c804b03c43de8021004a012c2fa800c8097002c01080250cba153c37980ab07c1011e2a1806e804b03d4012854f014d011633690a51ebd01061e1800a806b082c005401f806a03a400380250022151c006858f088a03cc02286b50aba14943d987b50f961e7c3c587df22c2007c00580670de61b14234826b226a0084209825704da32e4060401f804a0044003800d088a00d4079854701d2011435a855d0a4a1ecc3e5879521ce007c43e80411a45007e2508573000e007c146861f083e012a022c007004a0044006803501d2111407980450be6180435985e900421f743e5879f0de6002c25080470baa46b411d828300d1011e22285e90fba1f2c6918385008307ec0344035804a004400380350be61804010800d088a17a43ee87cb008d00d62ab8007004a00442a3868f006a17c4006858f008243f42ae8f09095218d42578cb5013d010600380350082009400885470d1e002c028866f084a0082028c007004a1e54008800d088a17c4025c20301f20c94721404180820d8c35b4041a496001c32288490082002c87e86b107190106003866f004219140128011001a163c37987c70fb245841218740806b001c0068051004a00442228547000e00d433780211642010201ac0250022001c01a87bd004211142a38040806b1adc012879521ce0044003837900160f0c222820301f2395489a90610f9e00d472d878d079a09ac02583ff182501460128011000e003422285470f7a002c02883c304da0ca2028c0210083002c7b98f32806f0b742dd402b818e) (q (ReplayFast.packedGroup 6 0x6c00180210baa07ec000812d059a00740044001801e006c04e8003000200840fd85d5002a1694011806d014e0d0400280930611008e00180210baa1a2c013830a8043003c00d800300e200848c48061046e275a010c00f00e2027400089451352029c16a801d015e014a00ec00100c60c242a380428007003c00d801d0baa000c04e80c5003e28ac15c811d14ce029c0578016803b003c00f89da8007007c001401b8042001c09280690116014c02e92330f9e1e8c00d863509a1006e02e84d10066135200ac00104260d3c95382ef103e18cc180400d801a209a001c00f000625d2004c00f00120072000c5f50d1617cc00a8007014e019427f802f00020d2c011836d06de006c2f88341113a186200dc03d036a24c2000c5f3000e00042d2801b014e0b5418b802506820142012c0b90059006e2f98007014e1694089805080031694012802b0002044c00240018b4a454414d8223003600c43bc872f0d3a0002017c0070116005c2f985f5002a001c2d2808b005e033c01a8c7500ee027c012802b22a204743bc8a30805f01fc26e88fb00e9005600a85f5012100560178013013e033c2d285f3002e005401a8c75214a137430f40358e260fb4400861f0be202ea017c08b005e169405940338986130406c82e0805f0b9c003400581fa0012015c2fb0009009617b800480470bd40024021814e001a00ec0031271002e05e8088800f001c0024009801200cc0384009800a094410180c9015e002c00481310562005c0fc8d3909ba2eaa00cc07d0009002e0028009013a0944003800b0136153404580b1017e031c8a0400b800a002400381f7011602740588013095601741224009818600247e881d705620944056896f002e032c9228cb0801308640eb82b104a225bc2ea92490fa21d9c39384b0800b016401f80a9000a051c9218111003200ac9658feb1f9208ac00590f70012007c01c8711007600748f7812112460d3c04d401d80563ac402580f31e81002e002802b00120014115802280130fac1f6802f01a6052a002c02b001200fc02b801d0016089c10c80a90042001410981d680430acc77480b50bfa021413b8896801700fc02b801d026202a40058009807e015c004801d8ab200fc054805f007e015c0548025014600740768037009a0eda00ec03f01520074023808700420d0c2ac801f235a01240d084910386026200ec3430146009401f855900ae02a42be8617003a00d4025804f0be24eac3f7911f144d013e00f8343014615640d081a702e6025c70182a7009e21aa025c09518950076831801d256634ca01ac03f015200d400b8bcd18ae30fc627837f09e6004a01bc03f00ae02a40768078804300fc02b80a92566008401f80a9073900960128037008d0096012803f003e00ec2be818b1b621a94051861107b500de012801f007e015c054808119f24eac959857500aa0086010802b07d5009600f803f00ae016c00f8343014600fc02b8037007600942f88db1009633e40bb806703360cc4892855f010a266a022c083008a01ec02b81310ab213fc00f91b3073a03040ea806b24e61a2c039854b2591011602380c900c90036022800c8003000408740c980020792063c0011031030e00082388183445400640bf8002265205dc0011d8d02e60008ece816f000439c40b3800229fa057ce4f001902b6a1f800c8157000426240a98a360032053c66d00190296335800c814300044ac409d8002048a04dc0011249025e000837a812300044e0408f8002292a046c001137d022e9f7800c80f701ec041c04700fb0004099800c80f735dc03d807d1a96020c6af80b909ba2ee2041c07b00fa352c353808300ae0f2203dcd6700f6034405d8d751f36357a03ec07d1abe02e46e28bb880fb0e9c93f4073801a01cc023800727de01f40fd80cb002e31f47918e6480fb00349f780ab019a01c2039c9d100e6000c4b54073801a011c00393ef019607ec06282031cc901c6001892880db000c4a4406989fe01967af800c80270004009405f8686040a02dc5590b0a00de00083430b6636542ac81c9052a016c01b832f277d016e00085b30686116a02bc5170019011e006804718a604dc02b4047801a011c28d91b300fa01fc6aa8019017e05140844059826e003202bce0d00da05645928fc91aa9011e0068ec90d0e011c6aa8fc91b5a0554706404782b6383201fcf17001900ee00789db00670f1c2a582f2801f0004046800c800f000418d4003801a001c00789db001a00040018007001e299c04d82b915e900a6000809b0019003e00780010d92048a007c00d0002048c00189a9013629842ea802913fa011c00740298baa1a2c03240038052007c4ed868b0066000c0eb803b23123b8a01dc01f13b60244257855f1e12275a014c001001a4fbc09181cd000604840144033800200340018123039a048412693ef005307ec05580171ed20b92001c54f0005003e00081230d1600a418589a8800700340038ae70d1627440fd80fe80030034019800f0002000c02e808a800700fc06582030076015c09880031a8100060068071040600ec02b81310632000402c8d41044e057444b4059819600fa000c00d00ae01c418c800109fe0454045805f21a9015e006803f00e20c6401d8347006601cc2ac810502060f24101805903f6015a02cc00d0066) (ReplayFast.packedGroup 3 0x64000801109fe0032000c0030002003c00f80070d16001400481fb0196005c08e800b004e0bf2007c0b1001b0334002400b801e2892004c00f13a9001e0078af4800b003c1e48007001e00140048071008217c40658017001a31aa002c00f0262003c02e81251ac6032c12682f28007000c007809d000202b4045854b002620cc0474003801e027402e8005002a006c055800b0006004406180450afe01ba00dc0cd002b003c05b4005801e0274058800f092e0f2404e805d019a02ac002800b801e027405f80c3228100162f88003014a00a430c82d5001a180c0054003801e027402e8001011a028406581b28003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32056 : (runProg 6 (evenMask 217) (s32056,get4 s32056 0) p32056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u114 := (R u50 Z2560 50)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5214,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1826,(R Z6789 u80 80),Z1826,Z1826⟩,⟨(R u120 Z2856 120),(R (R Z7413 u28 28) u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4223,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1128,Z5508,Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R Z6881 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R Z5794 u107 107),Z1376,Z1376⟩,⟨Z2244,Z7050,Z2244,Z2244⟩,Z3447⟩,⟨⟨Z647,Z5031,Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7185,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5268 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,(R Z6808 u28 28),Z1846,Z1846⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7471 u80 80),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z290,Z4363,Z290,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6898,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7707,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4904 u84 84),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5883,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2300,(R Z7069 u80 80),Z2300,Z2300⟩,Z3508⟩,⟨⟨(R Z701 u80 80),(R (R Z5069 u84 84) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1675 1),Z6728,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z7217 u28 28),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z996 u28 28),(R Z5308 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u38 Z1873 38),Z6832,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2955 121),(R Z7523 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4476,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5672 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2141,(R Z6934 u80 80),Z2141,Z2141⟩,⟨Z3323,(R Z7753 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z531,(R Z4933 u117 117),Z531,Z531⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6103,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2347 u125 125),(R Z7093 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R (R Z5123 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1723 38),Z6748,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2658,Z7268,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5468,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u38 Z1942 38),Z6856,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z3031 57),(R Z7550 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4571,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5756 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z7011,Z2180,Z2180⟩,⟨Z3382,(R Z7825 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4994,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u93 Z1582 93),(R Z6362 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2418,Z7148,Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6764 u80 80),Z1791,Z1791⟩,⟨(R u50 Z2682 50),Z7308,(R u50 Z2682 50),(R u50 Z2682 50)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5235,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1830,Z6794,Z1830,Z1830⟩,⟨(R u120 Z2860 120),(R (R Z7446 u28 28) u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5593,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z6886 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7614,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5810 u107 107),Z1384,Z1384⟩,⟨(R u12 Z2251 12),Z7055,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3456⟩,⟨⟨Z657,(R Z5047 u117 117),Z657,Z657⟩,⟨Z1637,Z6713,Z1637,Z1637⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z7195 u80 80),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4055,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5275,Z969,Z969⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4424,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5628 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6913,Z2083,Z2083⟩,⟨(R Z3233 u64 64),(R Z7725 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z473,(R Z4911 u84 84),Z473,Z473⟩,⟨(R u93 Z1476 93),(R Z5990 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2319,(R Z7074 u80 80),Z2319,Z2319⟩,Z3519⟩,⟨⟨Z705,(R Z5092 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z6733 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7248 u28 28),Z2620,Z2620⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),(R Z5434 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1919 u102 102),(R Z6837 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2962 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4483,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5679 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2151,Z6947,Z2151,Z2151⟩,⟨Z3333,(R Z7759 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4956,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R Z6130 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2358 62),(R Z7105 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3564⟩,⟨⟨(R u71 Z751 71),(R Z5133 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6752,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2662 u116 116),Z7274,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5473 u107 107),Z1108,Z1108⟩,⟨(R (R u38 Z1949 38) u54 54),Z6860,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u121 Z3045 121),(R Z7566 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4584,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z5763,Z1355,Z1355⟩,⟨Z2187,(R Z7025 u116 116),Z2187,Z2187⟩,Z3388⟩,⟨⟨(R Z620 u29 29),Z5001,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1588,Z6462,Z1588,Z1588⟩,⟨Z2427,Z7154,Z2427,Z2427⟩,Z3620⟩,⟨⟨(R u65 Z851 65),(R (R Z5168 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z6768,Z1814,Z1814⟩,⟨(R Z2740 u54 54),Z7326,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z5245,Z924,Z924⟩,⟨Z1834,Z6799,Z1834,Z1834⟩,⟨(R u120 Z2907 120),(R (R Z7450 u28 28) u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5608 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6890,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3182 62),(R Z7646 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4703,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5830,Z1390,Z1390⟩,⟨(R u12 Z2258 12),Z7061,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3471⟩,⟨⟨(R Z673 u30 30),Z5056,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6717,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5281 u107 107) u117 117),Z976,Z976⟩,⟨Z1862,(R Z6816 u116 116),Z1862,Z1862⟩,⟨(R u57 Z2945 57),(R Z7502 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4439,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1193,(R Z5649 u117 117),Z1193,Z1193⟩,⟨Z2105,Z6923,Z2105,Z2105⟩,⟨Z3256,(R (R Z7739 u28 28) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4917 u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),(R Z6022 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2330,(R Z7078 u80 80),Z2330,Z2330⟩,Z3527⟩,⟨⟨(R u7 Z714 7),(R (R Z5098 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z6738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7254 u28 28),Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5445 u107 107),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R Z6842 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7537 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4499 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5686,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2160 u58 58),Z6965,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z550 12),Z4979,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1562,(R Z6162 u116 116),Z1562,Z1562⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7130 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3570⟩,⟨⟨Z811,(R (R Z5148 u84 84) u107 107),Z811,Z811⟩,⟨(R (R Z1763 u102 102) u114 114),Z6756,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u50 Z2668 50),Z7283,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3783⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4188 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1118,(R Z5480 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3057 121),Z7584,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4603 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5779 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z7038 u80 80),Z2198,Z2198⟩,Z3427⟩,⟨⟨Z626,(R Z5017 u117 117),Z626,Z626⟩,⟨(R u93 Z1592 93),(R (R Z6562 u28 28) u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u112 Z2435 112),Z7160,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨Z1818,Z6775,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7338,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z5253,Z942,Z942⟩,⟨Z1838,Z6803,Z1838,Z1838⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7465 u80 80),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4334 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1158 71),Z5615,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6894,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3206 126),(R Z7691 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4716 u117 117),Z436,Z436⟩,⟨Z1427,Z5837,Z1427,Z1427⟩,⟨Z2282,Z7065,Z2282,Z2282⟩,Z3501⟩,⟨⟨(R Z678 u30 30),(R Z5063 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),Z6722,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u50 Z2576 50),Z7207,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z5288 u117 117),Z983,Z983⟩,⟨(R Z1868 u116 116),Z6822,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2949 121),Z7516,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4464,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z5667,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z6928,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7744 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R (R u93 Z1497 93) u125 125),Z6038,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2342 u125 125),Z7084,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3533⟩,⟨⟨(R u7 Z722 7),(R Z5117 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6743,Z1706,Z1706⟩,⟨Z2652,Z7262,Z2652,Z2652⟩,Z3741⟩⟩,⟨⟨⟨Z87,(R Z4144 u84 84),Z87,Z87⟩,⟨Z1088,Z5452,Z1088,Z1088⟩,⟨(R u38 Z1931 38),(R (R Z6846 u28 28) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3021 57),(R Z7544 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4554 u107 107),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5703 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z6986,Z2166,Z2166⟩,⟨Z3359,Z7808,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z557 12),Z4986,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1578,(R Z6226 u116 116),Z1578,Z1578⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3579⟩,⟨⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z6760,Z1787,Z1787⟩,⟨Z2675,(R Z7294 u80 80),Z2675,Z2675⟩,Z3801⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4208,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1124,Z5487,Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6871,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3079,(R Z7590 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z370 71),(R Z4615 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,(R Z5785 u117 117),Z1370,Z1370⟩,⟨Z2212,(R Z7043 u28 28),Z2212,Z2212⟩,Z3437⟩,⟨⟨Z632,(R Z5024 u107 107),Z632,Z632⟩,⟨Z1598,Z6610,Z1598,Z1598⟩,⟨(R u112 Z2481 112),(R Z7168 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨(R u50 Z877 50),(R Z5192 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1822,(R Z6782 u80 80),Z1822,Z1822⟩,⟨Z2840,(R Z7403 u80 80),Z2840,Z2840⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5218 u117 117),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1827,(R Z6790 u80 80),Z1827,Z1827⟩,⟨(R u120 Z2857 120),(R Z7417 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z194,Z4235,Z194,Z194⟩,⟨Z1129,Z5588,Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z6883 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4635 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,(R Z5795 u107 107),Z1377,Z1377⟩,⟨Z2245,(R Z7051 u116 116),Z2245,Z2245⟩,Z3449⟩,⟨⟨Z652,(R Z5032 u117 117),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6634,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z7189 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z5269,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z6809,Z1848,Z1848⟩,⟨(R u57 Z2938 57),(R (R Z7472 u80 80) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4364,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5623 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 Z2074 112),(R Z6899 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3211,(R Z7710 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z453 12),(R Z4906 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5958,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R Z7070 u80 80),Z2310,Z2310⟩,Z3509⟩,⟨⟨(R Z702 u80 80),(R Z5071 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1678 1),(R Z6729 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z7218,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5309 u117 117),Z1023,Z1023⟩,⟨(R u38 Z1876 38),Z6833,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2956 121),(R Z7525 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5675 u107 107),Z1222,Z1222⟩,⟨Z2143,(R Z6937 u80 80),Z2143,Z2143⟩,⟨Z3325,(R Z7754 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z540 u76 76),Z4935,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6107,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2348,(R Z7097 u28 28),Z2348,Z2348⟩,Z3550⟩,⟨⟨(R u71 Z746 71),(R Z5128 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 (R u38 Z1724 38) 50),(R Z6749 u80 80),(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨Z2659,Z7269,Z2659,Z2659⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5469 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6857,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u57 Z3032 57),Z7552,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4575 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5757 u107 107) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2183,(R Z7014 u116 116),Z2183,Z2183⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4997,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u93 Z1583 93),(R Z6363 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2423 u48 48),(R Z7150 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R (R Z5163 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6765,Z1794,Z1794⟩,⟨Z2686,Z7312,Z2686,Z2686⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5237,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1831,Z6795,Z1831,Z1831⟩,⟨Z2868,(R (R Z7447 u28 28) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4246,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5594 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6887,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7623,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4695 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R (R Z5812 u107 107) u117 117),Z1387,Z1387⟩,⟨(R u12 Z2252 12),Z7056,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3458⟩,⟨⟨Z661,Z5049,Z661,Z661⟩,⟨Z1643,Z6714,Z1643,Z1643⟩,⟨Z2507,(R Z7198 u80 80),Z2507,Z2507⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z5276,Z971,Z971⟩,⟨Z1855,Z6813,Z1855,Z1855⟩,⟨(R u57 Z2942 57),Z7494,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4431,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6918,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3234 u64 64),(R Z7733 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z484,(R (R Z4912 u84 84) u107 107),Z484,Z484⟩,⟨(R u93 Z1479 93),Z5998,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2320,(R Z7075 u80 80),Z2320,Z2320⟩,Z3521⟩,⟨⟨(R u7 Z707 7),(R (R Z5093 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6734,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7250 u28 28),Z2623,Z2623⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),Z5438,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6839 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2963 121),(R Z7530 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4484,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5682,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2154,(R Z6949 u28 28),Z2154,Z2154⟩,⟨Z3337,(R (R Z7761 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),(R Z4957 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,Z6134,Z1553,Z1553⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7123,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3566⟩,⟨⟨(R u12 Z759 12),(R (R Z5134 u84 84) u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1760 u102 102),Z6753,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2663 u116 116),Z7275,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z5476 u107 107),Z1110,Z1110⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z6861 u116 116),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4589 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5764 u117 117),Z1358,Z1358⟩,⟨Z2188,Z7026,Z2188,Z2188⟩,Z3390⟩,⟨⟨Z621,(R Z5012 u107 107),Z621,Z621⟩,⟨Z1589,(R Z6543 u28 28),Z1589,Z1589⟩,⟨(R u112 Z2429 112),Z7155,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3621⟩,⟨⟨(R u65 Z853 65),(R Z5170 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z6772,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2741 u54 54),Z7332,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5248,Z926,Z926⟩,⟨Z1835,Z6800,Z1835,Z1835⟩,⟨(R u120 Z2908 120),(R (R Z7452 u28 28) u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5609,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z6891 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z7648 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5831,Z1391,Z1391⟩,⟨(R u12 Z2262 12),Z7062,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3475⟩,⟨⟨(R Z675 u30 30),(R Z5058 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6718,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),Z7204,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z977,(R Z5283 u107 107),Z977,Z977⟩,⟨(R Z1865 u116 116),Z6817,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2946 57),Z7506,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4454 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1194,Z5652,Z1194,Z1194⟩,⟨(R u121 Z2115 121),Z6924,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R Z7741 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4919 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z6023 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2332,(R Z7079 u80 80),Z2332,Z2332⟩,Z3528⟩,⟨⟨(R u7 Z716 7),(R Z5100 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R (R Z7255 u28 28) u116 116),Z2634,Z2634⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5446,Z1077,Z1077⟩,⟨(R u38 Z1925 38),(R Z6843 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3018,Z7539,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5698 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2161 u58 58),(R Z6972 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3352,Z7798,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z551 12),Z4981,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1563,Z6178,Z1563,Z1563⟩,⟨(R u126 Z2380 126),(R Z7131 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨(R u1 Z814 1),(R Z5149 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6757,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u50 Z2669 50),(R Z7288 u116 116),(R u50 Z2669 50),(R u50 Z2669 50)⟩,Z3784⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4196,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1119,Z5483,Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R Z7586 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4604 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5781,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z7039,Z2207,Z2207⟩,Z3428⟩,⟨⟨(R u93 Z628 93),Z5019,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1594 93),Z6570,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2437 112),(R Z7161 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3647⟩,⟨⟨(R u26 Z869 26),(R Z5186 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1819,Z6776,Z1819,Z1819⟩,⟨Z2825,Z7367,Z2825,Z2825⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5254 u117 117),Z943,Z943⟩,⟨Z1842,(R Z6804 u116 116),Z1842,Z1842⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z7466 u80 80) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z268,Z4339,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5616,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2061 112),Z6895,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u126 Z3207 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z4719 u117 117),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5864 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2285 112),(R Z7066 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3503⟩,⟨⟨Z683,(R (R Z5064 u84 84) u107 107),Z683,Z683⟩,⟨(R u1 Z1668 1),Z6724,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u50 Z2581 50) u54 54) u58 58),Z7211,(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R (R u50 Z2581 50) u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,Z5290,Z986,Z986⟩,⟨(R Z1869 u116 116),Z6823,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2951 121),Z7517,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4467,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R Z5668 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2128 121),Z6931,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4928 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6062 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2344 u125 125),Z7087,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3534⟩,⟨⟨(R u7 Z723 7),(R (R Z5118 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6744,Z1712,Z1712⟩,⟨Z2655,(R Z7263 u116 116),Z2655,Z2655⟩,Z3750⟩⟩,⟨⟨⟨Z88,(R Z4150 u84 84),Z88,Z88⟩,⟨(R Z1097 u30 30),Z5453,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1933 38),(R Z6847 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z3022 57),Z7546,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4555 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5704 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2171,(R Z6993 u28 28),Z2171,Z2171⟩,⟨Z3372,(R Z7810 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z559 12),Z4989,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1579 u29 29),(R Z6294 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2393 126),Z7145,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3609⟩,⟨⟨(R u1 Z825 1),(R Z5156 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,⟨Z2676,(R Z7295 u80 80),Z2676,Z2676⟩,Z3803⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4215,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,Z5501,Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6874,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7591 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4616 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1372,Z5788,Z1372,Z1372⟩,⟨Z2213,Z7046,Z2213,Z2213⟩,Z3443⟩,⟨⟨(R u93 Z635 93),(R (R Z5025 u107 107) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1604,Z6614,Z1604,Z1604⟩,⟨(R u112 Z2482 112),(R Z7170 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3658⟩,⟨⟨(R u50 (R u26 Z879 26) 50),Z5209,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1823,(R (R Z6783 u28 28) u80 80),Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R Z7405 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5220,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1828,(R (R Z6791 u80 80) u116 116),Z1828,Z1828⟩,⟨(R u120 Z2858 120),(R Z7440 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5589 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6884,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7596 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5807 u107 107) u117 117),Z1378,Z1378⟩,⟨(R u12 Z2246 12),(R Z7053 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3451⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6682 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7192 u28 28) u80 80),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5272,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1849,Z6810,Z1849,Z1849⟩,⟨(R u57 Z2939 57),(R (R Z7484 u80 80) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4422,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5624 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2075 120),Z6900,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3231,Z7713,Z3231,Z3231⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4908 u84 84),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5959,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2316,(R (R Z7072 u28 28) u80 80),Z2316,Z2316⟩,Z3512⟩,⟨⟨Z703,(R Z5072 u84 84),Z703,Z703⟩,⟨Z1680,Z6731,Z1680,Z1680⟩,⟨Z2613,Z7223,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),Z5312,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1879 38),Z6835,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2957 121),(R Z7526 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4480 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5676 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2147,(R Z6940 u80 80),Z2147,Z2147⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4936,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z6114,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z7101,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3551⟩,⟨⟨(R u71 Z748 71),(R (R Z5129 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u50 Z1726 50),Z6750,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2660 u116 116),(R Z7270 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5471,Z1103,Z1103⟩,⟨(R u38 Z1946 38),Z6858,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z3033 57),(R Z7559 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4576 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5759 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2185,Z7017,Z2185,Z2185⟩,⟨Z3385,Z7833,Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4998 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1585,Z6370,Z1585,Z1585⟩,⟨(R Z2425 u48 48),Z7152,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3616⟩,⟨⟨(R u65 Z847 65),(R (R Z5164 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z6766,Z1797,Z1797⟩,⟨(R Z2691 u56 56),Z7314,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5238 u107 107),Z917,Z917⟩,⟨Z1832,(R Z6796 u28 28),Z1832,Z1832⟩,⟨Z2869,(R (R Z7448 u28 28) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5596,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4696 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R (R Z5813 u107 107) u117 117),Z1388,Z1388⟩,⟨Z2256,(R Z7058 u28 28),Z2256,Z2256⟩,Z3469⟩,⟨⟨Z663,(R Z5052 u117 117),Z663,Z663⟩,⟨(R Z1654 u128 128),Z6715,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7199 u80 80),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5277 u107 107),Z973,Z973⟩,⟨Z1857,Z6814,Z1857,Z1857⟩,⟨(R u57 Z2943 57),Z7497,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3237,(R Z7734 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4913 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),Z6010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2321,(R Z7076 u80 80),Z2321,Z2321⟩,Z3524⟩,⟨⟨(R u7 Z710 7),(R Z5094 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6735,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,(R Z7252 u28 28),Z2626,Z2626⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R Z5439 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6840 u28 28),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7532,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4494,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5683 u117 117),Z1235,Z1235⟩,⟨(R Z2157 u58 58),Z6953,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3339,(R (R Z7764 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z547 12),(R Z4962 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1559,Z6142,Z1559,Z1559⟩,⟨(R u62 Z2367 62),Z7125,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3568⟩,⟨⟨(R u12 Z770 12),(R Z5136 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6754 u28 28),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2664 u116 116),(R Z7276 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R Z4186 u84 84),Z141,Z141⟩,⟨Z1113,(R (R Z5477 u107 107) u117 117),Z1113,Z1113⟩,⟨Z1977,Z6863,Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4592 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,Z5766,Z1361,Z1361⟩,⟨Z2194,(R Z7029 u116 116),Z2194,Z2194⟩,Z3424⟩,⟨⟨(R Z623 u29 29),Z5013,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1590 93),(R Z6554 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2430 112),(R Z7156 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3642⟩,⟨⟨(R u65 Z854 65),(R Z5171 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z6773,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2743 u54 54),Z7335,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R Z5249 u107 107),Z938,Z938⟩,⟨Z1836,Z6801,Z1836,Z1836⟩,⟨(R u120 Z2914 120),(R Z7461 u80 80),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z247,Z4331,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5612,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6892,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5833 u117 117),Z1392,Z1392⟩,⟨(R u112 Z2279 112),Z7063,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3498⟩,⟨⟨(R Z676 u30 30),(R Z5060 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6719,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),(R Z7205 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5284 u107 107),Z980,Z980⟩,⟨Z1866,Z6818,Z1866,Z1866⟩,⟨(R u57 Z2947 57),(R Z7512 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4455 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R Z5663 u107 107),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z6925,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7742 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4920 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6030,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2334,(R (R Z7080 u80 80) u116 116),Z2334,Z2334⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R Z5101 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7256 u28 28),Z2635,Z2635⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4140 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5449,Z1079,Z1079⟩,⟨(R u38 Z1928 38),(R Z6844 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3019 57),Z7540,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4508,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5700,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2162 u58 58),Z6976,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3353,Z7799,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z553 12),(R Z4982 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1571,(R Z6194 u28 28),Z1571,Z1571⟩,⟨(R u126 Z2384 126),(R Z7132 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨(R u1 Z817 1),(R Z5152 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,Z6758,Z1767,Z1767⟩,⟨(R u50 Z2670 50),Z7289,(R u50 Z2670 50),(R u50 Z2670 50)⟩,Z3787⟩⟩,⟨⟨⟨Z164,Z4203,Z164,Z164⟩,⟨Z1121,(R Z5484 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z6867 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u107 107),(R Z7588 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4607 u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1368,Z5782,Z1368,Z1368⟩,⟨Z2209,Z7040,Z2209,Z2209⟩,Z3430⟩,⟨⟨Z629,Z5020,Z629,Z629⟩,⟨(R u93 Z1595 93),Z6602,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,Z7163,Z2443,Z2443⟩,Z3649⟩,⟨⟨(R u50 (R u26 Z873 26) 50),(R (R Z5188 u84 84) u117 117),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1820,(R Z6779 u80 80),Z1820,Z1820⟩,⟨Z2836,(R Z7398 u80 80),Z2836,Z2836⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5256,Z958,Z958⟩,⟨Z1844,Z6806,Z1844,Z1844⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7469 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z284,Z4351,Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z5617 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2062 120),Z6896,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3208 126),Z7705,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4731,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5868,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7067,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3505⟩,⟨⟨(R Z699 u80 80),(R Z5065 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u50 Z2582 50) u54 54) u58 58),(R Z7213 u116 116),(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R (R u50 Z2582 50) u54 54) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4088 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5291,Z989,Z989⟩,⟨(R Z1870 u116 116),Z6826,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2952 121),Z7518,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4474,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5670,Z1210,Z1210⟩,⟨(R Z2131 u107 107),(R Z6932 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R Z7749 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z503 12),Z4929,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6070,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2345 u125 125),Z7089,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3545⟩,⟨⟨(R u7 Z725 7),(R Z5119 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,Z6745,Z1714,Z1714⟩,⟨Z2656,Z7265,Z2656,Z2656⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5464 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z1935 38),Z6848,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z3029 57),Z7547,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5707,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2175,(R Z6995 u28 28),Z2175,Z2175⟩,⟨Z3373,(R Z7813 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z561 12),Z4992,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1580 93),(R (R Z6310 u28 28) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2401,Z7146,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R u1 Z827 1),(R (R Z5157 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1789,(R Z6762 u116 116),Z1789,Z1789⟩,⟨(R u50 Z2680 50),(R Z7298 u80 80),(R u50 Z2680 50),(R u50 Z2680 50)⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4216,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1126,(R Z5504 u117 117),Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z6876 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4617 u107 107),Z387,Z387⟩,⟨Z1373,(R Z5791 u107 107),Z1373,Z1373⟩,⟨Z2214,Z7048,Z2214,Z2214⟩,Z3445⟩,⟨⟨(R u93 Z641 93),(R Z5027 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z6618,Z1606,Z1606⟩,⟨(R u112 Z2485 112),Z7179,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3663⟩,⟨⟨(R u50 (R u26 Z882 26) 50),Z5212,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1824,(R Z6785 u80 80),Z1824,Z1824⟩,⟨(R Z2850 u56 56),(R Z7407 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5221,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1829,Z6793,Z1829,Z1829⟩,⟨(R u120 Z2859 120),(R (R Z7444 u28 28) u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5590,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6885,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u128 128),Z7608,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5809 u107 107),Z1379,Z1379⟩,⟨Z2250,Z7054,Z2250,Z2250⟩,Z3454⟩,⟨⟨Z654,Z5035,Z654,Z654⟩,⟨Z1634,(R Z6694 u116 116),Z1634,Z1634⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z7194 u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z5273 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z7490,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4423,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1172 71),Z5627,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6903,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R Z3232 u64 64),(R Z7716 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4909 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1475 93),Z5974,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2318,(R Z7073 u80 80),Z2318,Z2318⟩,Z3515⟩,⟨⟨(R Z704 u80 80),(R Z5090 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),Z6732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7244,Z2619,Z2619⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5433,Z1046,Z1046⟩,⟨Z1897,Z6836,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7527 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4482,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5678 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2149,(R Z6942 u80 80),Z2149,Z2149⟩,⟨Z3328,(R (R Z7757 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4954,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z6118,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7103,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3563⟩,⟨⟨(R u71 Z749 71),(R Z5130 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z6751,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R Z2661 u116 116),Z7273,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5472,Z1105,Z1105⟩,⟨(R (R u38 Z1948 38) u54 54),Z6859,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u57 Z3034 57),(R Z7564 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4583,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5760 u107 107),Z1341,Z1341⟩,⟨Z2186,(R Z7020 u116 116),Z2186,Z2186⟩,⟨Z3386,(R Z7844 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z599,Z5000,Z599,Z599⟩,⟨Z1586,(R Z6410 u28 28),Z1586,Z1586⟩,⟨(R Z2426 u48 48),Z7153,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R Z5167 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z6767,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z7322 u28 28),Z2735,Z2735⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z5242,Z921,Z921⟩,⟨Z1833,Z6798,Z1833,Z1833⟩,⟨(R Z2877 u117 117),(R (R Z7449 u28 28) u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5597,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7637,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4701,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5828 u117 117),Z1389,Z1389⟩,⟨(R u12 Z2257 12),Z7059,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3470⟩,⟨⟨Z667,(R Z5053 u117 117),Z667,Z667⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6716 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R (R Z7200 u80 80) u116 116),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R Z5280 u107 107),Z974,Z974⟩,⟨Z1859,Z6815,Z1859,Z1859⟩,⟨(R u57 Z2944 57),(R Z7499 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4436 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1183,(R Z5648 u117 117),Z1183,Z1183⟩,⟨(R u57 Z2095 57),Z6920,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3255,(R Z7735 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z488 u76 76),(R Z4916 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1485 93),Z6014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2326,(R Z7077 u80 80),Z2326,Z2326⟩,Z3525⟩,⟨⟨(R u7 Z713 7),(R Z5097 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z7253 u28 28),Z2629,Z2629⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z5444,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6841 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7536,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4495,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5685,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2159 u58 58),(R Z6961 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,(R Z7765 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z548 12),Z4964,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1560,Z6158,Z1560,Z1560⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7129 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3569⟩,⟨⟨(R Z782 u48 48),(R Z5137 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1762 u114 114),Z6755,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2665,Z7279,Z2665,Z2665⟩,Z3782⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4187 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1114,(R Z5479 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),Z7581,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4602 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5767,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,Z7037,Z2196,Z2196⟩,Z3425⟩,⟨⟨(R Z625 u29 29),Z5016,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),(R Z6559 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2431 112),Z7158,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3644⟩,⟨⟨(R u65 Z856 65),(R (R Z5183 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z6774,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2744 u54 54),Z7336,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5250,Z940,Z940⟩,⟨Z1837,Z6802,Z1837,Z1837⟩,⟨(R u120 Z2920 120),(R Z7463 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z261,Z4332,Z261,Z261⟩,⟨(R u7 Z1149 7),(R Z5613 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,⟨(R u126 Z3205 126),(R Z7676 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4715 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5834 u117 117),Z1393,Z1393⟩,⟨(R u112 Z2280 112),Z7064,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3500⟩,⟨⟨(R Z677 u30 30),(R Z5061 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,Z6720,Z1659,Z1659⟩,⟨(R (R Z2556 u114 114) u117 117),Z7206,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z5287,Z982,Z982⟩,⟨(R Z1867 u116 116),(R Z6819 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7515,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4463,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),Z5664,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),Z6926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7743 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4925,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6031,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2336,(R Z7081 u80 80),Z2336,Z2336⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z5115 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7258,Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5450 u117 117),Z1082,Z1082⟩,⟨(R u38 Z1929 38),(R Z6845 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3020 57),Z7541,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4510,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5701,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z6982 u28 28),Z2164,Z2164⟩,⟨Z3357,(R Z7801 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z555 12),Z4983,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1574 u29 29),(R Z6195 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7134 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3575⟩,⟨⟨(R u1 Z821 1),(R (R Z5153 u84 84) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1773,Z6759,Z1773,Z1773⟩,⟨Z2674,(R Z7293 u80 80),Z2674,Z2674⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4207,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1123,Z5486,Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4614 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,(R Z5784 u117 117),Z1369,Z1369⟩,⟨Z2210,Z7042,Z2210,Z2210⟩,Z3433⟩,⟨⟨(R u93 Z631 93),(R Z5021 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1597,Z6606,Z1597,Z1597⟩,⟨(R Z2453 u107 107),(R Z7165 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3651⟩,⟨⟨(R u26 Z875 26),(R (R Z5189 u84 84) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1821,(R Z6780 u80 80),Z1821,Z1821⟩,⟨Z2839,(R (R Z7401 u28 28) u80 80),Z2839,Z2839⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5257,Z961,Z961⟩,⟨Z1845,Z6807,Z1845,Z1845⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7470 u80 80),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z287,Z4352,Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5620 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6897,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u126 Z3209 126),Z7706,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4732,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5871 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,(R Z7068 u80 80),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R Z700 u80 80),(R Z5068 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1674 1),Z6727,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u50 Z2584 50) u58 58),Z7216,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z994 u28 28),Z5305,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1871,(R Z6829 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7520 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4475,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5671,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,(R Z6933 u80 80),Z2136,Z2136⟩,⟨Z3321,(R (R Z7752 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6102,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2346 u125 125),Z7091,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R Z5122 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u50 (R u38 Z1718 38) 50),(R Z6746 u116 116),(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨Z2657,Z7267,Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5465,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u38 Z1937 38),Z6850,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3030 57),Z7548,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5753 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2177,Z7009,Z2177,Z2177⟩,⟨Z3378,Z7823,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z564 12),(R Z4993 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1581 93),(R (R Z6342 u80 80) u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,Z7147,Z2413,Z2413⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R (R Z5160 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6763,Z1790,Z1790⟩,⟨(R u50 Z2681 50),(R Z7303 u80 80),(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4219 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1127,(R Z5505 u117 117),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6879 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4619 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5792 u107 107) u117 117),Z1375,Z1375⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R u93 Z644 93),(R Z5028 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,(R Z6622 u116 116),Z1614,Z1614⟩,⟨(R u112 Z2491 112),Z7184,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3666⟩,⟨⟨(R u50 (R u26 Z884 26) 50),(R Z5213 u107 107),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1825,(R Z6786 u80 80),Z1825,Z1825⟩,⟨Z2851,(R (R Z7409 u80 80) u116 116),Z2851,Z2851⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32056 ok32056)
