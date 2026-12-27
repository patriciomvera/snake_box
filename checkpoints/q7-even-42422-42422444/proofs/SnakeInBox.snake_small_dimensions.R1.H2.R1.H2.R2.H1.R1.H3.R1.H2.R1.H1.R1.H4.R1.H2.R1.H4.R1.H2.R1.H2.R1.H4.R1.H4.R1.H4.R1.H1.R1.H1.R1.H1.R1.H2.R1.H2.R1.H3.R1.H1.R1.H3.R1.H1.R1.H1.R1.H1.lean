import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976279532273688) (lf 130857454469230) (lf 57349)) (node (lf 2617548809) (lf 15033253984) (lf 2617548809) (lf 2617548809)) (node (lf 58829979623499) (lf 137998641578004) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291535) (lf 108857557303304) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 109959619084340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 138001058660388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056381) (lf 792724803814735892) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 8486276976612030644248) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 6107586587) (lf 1130514569895690302) (lf 6107586587) (lf 6107586587)) (node (lf 3277089) (lf 738675007189975066) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808763408) (lf 102266795671606) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 11811340296) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277145) (lf 891809494383247398) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597573) (lf 13691347020) (lf 936856480538820676) (lf 1597573)) (node (lf 837765199746654346) (lf 1008900880973856812) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 16443113494) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 1008916277022687304) (lf 253969) (lf 253969)) (node (lf 169328347856932) (lf 1117019159478976564) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 1130517866820010022) (lf 14698586323) (lf 14698586323)) (node (lf 141303889002688) (lf 855765298966937620) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 13745439023113) (lf 8486367048604578218008) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405487) (lf 918839884214009920) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 134703462678598) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 7305649331493499338784) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453030032) (lf 119859250413626) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 1117012562812010586) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 101165807435784) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391851) (lf 1071947978161979430) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 900814492534374444) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 1130496975293464602) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040053) (lf 792723703766220812) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 1107989974287311026) (lf 8412616117599299239990) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12544182333624451366932) (lf 1130534359763107882) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211529) (lf 96767760924694) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1008889886529028120) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691421881) (lf 8265060189303468556360) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018337) (lf 16443572312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 7305793446681575456800) (lf 3473723) (lf 3473723))) (node (node (lf 55528894275619) (lf 12885934144) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512067) (lf 137999849668616) (lf 13490512067) (lf 13490512067)) (node (lf 136904835916005) (lf 91265370996744) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 130854233178222) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 136348502523956) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 954865381221548084) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 138001058627616) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 855765297221779476) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 10200973336) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 100064014712886) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332377) (lf 16443572400) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 11811880982) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 8486457149184428113996) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181475939) (lf 747678904554258440) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 999895885306118180) (lf 3227975) (lf 3227975))) (node (node (lf 3691307043) (lf 13691240524) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852041) (lf 138004682096648) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 104465953177608) (lf 15906676909) (lf 15906676909)) (node (lf 10200743943) (lf 15570698328) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 548869) (lf 425991) (lf 891817185730150462) (lf 548869)) (node (lf 19864518664) (lf 136354743648356) (lf 19864518664) (lf 19864518664)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040706222) (lf 127557308121096) (lf 16040706222) (lf 16040706222))) (node (node (lf 9887652990688889487364) (lf 102263910383674) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105564995944592) (lf 1035944469373550644) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 1130517866685792292) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 7674593213570546450452) (lf 2007277) (lf 2007277))) (node (node (lf 83572884127876) (lf 6863008534118911098904) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211743) (lf 981886980462428218) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 134705745215550) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 765696604954247194) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516176400) (lf 116560447045686) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 55531042086981) (lf 1026937271729553492) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 108856348950536) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 15033524320) (lf 936857580050448454) (lf 1597575)) (node (lf 24741897609229) (lf 94566456131628) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 138001863180310) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 7674512144379207122956) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 1117002667811340360) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 891794095985967124) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 9150539929242110165056) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 138004280164422) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 7010510433512864399392) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 12483117114) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1035953267077333092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288199) (lf 882795691481792520) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 127555698245674) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 1116987274648551468) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1116987274044571692) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1130511268944838682) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 747674509863337996) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 123154362876000) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115288719513) (lf 8043735279319965663286) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098995421161226388) (lf 138001461411902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178765) (lf 127554086502422) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1116976278525526040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744825) (lf 981894677043822664) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332287299617) (lf 134706148212846) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 1044943975939096608) (lf 3277119) (lf 3277119))) (node (node (lf 3557072901) (lf 123158724870216) (lf 3557072901) (lf 3557072901)) (node (lf 15503843527) (lf 16845832200) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 882798990016725000) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539321) (lf 936856486444400708) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 900825483422728244) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1130512368859136032) (lf 16040714443) (lf 16040714443)) (node (lf 25233924184) (lf 693635712381304852) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 8043645209526441345082) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 134702926594110) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 104459510726678) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 12482723892) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8486484170782192386124) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 882786895388639240) (lf 15504023779) (lf 15504023779)) (node (lf 3424585) (lf 936849888569327652) (lf 3424585) (lf 3424585))) (node (node (lf 6912663591) (lf 126458065109076) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 1130488178260787212) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 12348751880) (lf 7449960551) (lf 7449960551)) (node (lf 774702707851493400) (lf 127556101013566) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 286739) (lf 12214951990) (lf 999903577189843006) (lf 286739)) (node (lf 90067113590792198824411146) (lf 15436071014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 134705744871444) (lf 120410416455883) (lf 120410416455883)) (node (lf 3014766) (lf 666609712141336588) (lf 3014766) (lf 3014766))) (node (node (lf 9887797121270128132100) (lf 900825487650652224) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187603) (lf 119853881704500) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 1130496976098770982) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 7674611227969055965204) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116558434312324) (lf 8264961083723387158552) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705591) (lf 1026922978078392378) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126020317460381850) (lf 1130512371275055172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424553) (lf 101165405241370) (lf 3424553) (lf 3424553))) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 1008926170412744794) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229092) (lf 738675003700232200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391845) (lf 7674728331454972461094) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 868359) (lf 936859779073704010) (lf 1335443)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 16845045782) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1035940073541779532) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 9150422830154240180278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 1130507971483648042) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 1044949472692011028) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233353) (lf 7822338305145354944536) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327646) (lf 1008911876761583680) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967070927) (lf 1130525565817438282) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 765699903489130528) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 112163071557696) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 136347898544234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 90165859352584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441009) (lf 909820589123387434) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074117765) (lf 109960223064116) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 918834384642424884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 137999044771866) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 127555161128972) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1117018060974129252) (lf 5435957261) (lf 5435957261)) (node (lf 105565532897432) (lf 954863185017077814) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254830104774) (lf 138001998282822) (lf 135254830104774) (lf 135254830104774)) (node (lf 3326221) (lf 127554354970646) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952621706) (lf 100067101294636) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 1008916274808094792) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 101164465094664) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 7305676355290286866468) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 138001997414408) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080077512) (lf 104465416306696) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359103) (lf 999907980739330118) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381149601846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 1035933474257109044) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1130525562998865952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812360888) (lf 7674566191972782178324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 8043681238323460374586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210304249880) (lf 138002266783818) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326231) (lf 127556636950550) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 14227767348) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1026932872340865100) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 81369766199304) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 891802892078989348) (lf 3293515) (lf 3293515))) (node (node (lf 127005338427555) (lf 123159932829786) (lf 127005338427555) (lf 127005338427555)) (node (lf 127556839325892) (lf 1130496974353940492) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735143) (lf 936853181466918920) (lf 8523735143) (lf 8523735143)) (node (lf 918817895927611416) (lf 936857586492899398) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1106053) (lf 12885426183) (lf 891820484265033796) (lf 1106053)) (node (lf 102816082665643) (lf 819749693805723692) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 137999446966294) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 6124985642184786214924) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 105562176995392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 123153758814260) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 1720444884026638398) (lf 855785094202769428) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256632915856673923078) (lf 8264979098121896673304) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608856825886) (lf 1116994970625966138) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 794709) (lf 134705745264708) (lf 794709) (lf 794709)) (node (lf 3195179) (lf 909811793030365210) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821472912) (lf 105565599039546) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 1035947768177016922) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 84668301131784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 891803991590617126) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 16644137080) (lf 1071971067906162768) (lf 1089541)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 138004682096662) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1026937272601968724) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 8043645207327418089526) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385285) (lf 1130517867088445482) (lf 5973385285) (lf 5973385285)) (node (lf 3482023) (lf 1071938082557329428) (lf 3482023) (lf 3482023))) (node (node (lf 12349341849) (lf 8486457120597125791768) (lf 12349341849) (lf 12349341849)) (node (lf 1581121) (lf 105561572851776) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 1130525566220091472) (lf 6510338137) (lf 6510338137)) (node (lf 3522871) (lf 891813892027105312) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 16844505096) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394278) (lf 101166210138120) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 104465954111550) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 125351036878855) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 100062672109620) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1130493677161185312) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 738671705165316116) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 126452897923174) (lf 10805715085) (lf 10805715085)) (node (lf 1116998273120780440) (lf 9150593966940080570422) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16510599366) (lf 138002669371472) (lf 16510599366) (lf 16510599366)) (node (lf 3260687) (lf 127554757672982) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695649) (lf 1035937873914544200) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564843680) (lf 81365337014280) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 891809494249029668) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 123158993305676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 16845045768) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 114361021104136) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473791) (lf 127556906254410) (lf 3473791) (lf 3473791)))) (node (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 981894675969933364) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 1130496975964553252) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 7453223277486374420500) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 8265060181606887161914) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 16443572408) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 15569977366) (lf 3277083) (lf 3277083))) (node (node (lf 999903581619609754) (lf 15435874356) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 13624729795) (lf 1117004866230616140) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 87963077885960) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277139) (lf 999889283538681892) (lf 3277139) (lf 3277139))) (node (node (lf 1035923583015338118) (lf 136354072559706) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 1130512367516958732) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324327) (lf 936856480001851400) (lf 69826438324327) (lf 69826438324327)) (node (lf 1008889888743620632) (lf 114361558040656) (lf 1008889888743620632) (lf 1008889888743620632)))))) (node (node (node (node (node (lf 90117) (lf 83571944439832) (lf 7674728344649111994430) (lf 90117)) (node (lf 19864535076) (lf 136354475212896) (lf 19864535076) (lf 19864535076)) (node (lf 58829979639883) (lf 1130491477332590612) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361574202983892762670) (lf 1071965570347876360) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1663115) (lf 981886982408585274) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 1008918473160097844) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 1130507971080994852) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 828753600833699860) (lf 2105589) (lf 2105589))) (node (node (lf 10182981044251920580612) (lf 954846689523826712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 8265123232001670463546) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107521051) (lf 1130517868430622782) (lf 6107521051) (lf 6107521051)) (node (lf 3326241) (lf 1044925283838492698) (lf 3326241) (lf 3326241))) (node (node (lf 10625756950164884619280) (lf 105565330604086) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412161093) (lf 1008922873220038740) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 12348211208) (lf 130307497681093) (lf 130307497681093)) (node (lf 3293529) (lf 96768164036646) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138823) (lf 14228185172) (lf 8781587035567761784900) (lf 1138823)) (node (lf 837764100167843978) (lf 1026915279751774252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448843) (lf 16845766678) (lf 5436448843) (lf 5436448843)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 1026930675263766600) (lf 385041) (lf 385041)) (node (lf 169328347856916) (lf 126452293746740) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 137999850078246) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 864774698452910104) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405471) (lf 8043735284817523802176) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 138001997561926) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 738678305724858400) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 9150612004428334268512) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 87966836064264) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441003) (lf 891809494651682858) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 1026915279751708679) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 9150611975841031946284) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 138000521707546) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 738667310608580620) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 119856096428122) (lf 1433759) (lf 1433759)) (node (lf 1107986675685277862) (lf 9150485880549023481910) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 117112149942421) (lf 16443179184) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 101165807435798) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 9150593950447406153752) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421873) (lf 8265096218100487585864) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 138004682096728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 882793493800976416) (lf 3522875) (lf 3522875))) (node (node (lf 3557138469) (lf 112163608428616) (lf 3557138469) (lf 3557138469)) (node (lf 13893181639) (lf 138000118136840) (lf 13893181639) (lf 13893181639)) (node (lf 128108608659657) (lf 1071947978161569800) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 104465416519742) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 136348770959412) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1008908577555300404) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1130507970812559392) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 891794094777614356) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629418) (lf 1116992771602710582) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 16846225584) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 15570698262) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 9150539935839179931724) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806307) (lf 96766955520008) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 127555161325604) (lf 3260743) (lf 3260743))) (node (node (lf 6912532515) (lf 119860995244116) (lf 6912532515) (lf 6912532515)) (node (lf 12101460473106039095304) (lf 1103463281961631756) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906480301) (lf 107764488110088) (lf 15906480301) (lf 15906480301)) (node (lf 10201653272) (lf 130857454403694) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 155659) (lf 1105972) (lf 1044943977952362558) (lf 155659)) (node (lf 1400875) (lf 15301853284) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1130512368053829652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1071971067906097160) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9887797105876965343236) (lf 1116994971498381370) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 116555346772020) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1130525563267301412) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 747678907909849108) (lf 2007229) (lf 2007229))) (node (node (lf 116558434312338) (lf 7084369463003828371480) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956087) (lf 981886981804605498) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 138004280098878) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 891809493577941018) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910169) (lf 119858981978166) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 1035944469642133588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 114354578178056) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342687) (lf 936849888703545382) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204363) (lf 15301927012) (lf 1044949476047454278) (lf 1204363)) (node (lf 164929764409380) (lf 8412535047308448284716) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436448837) (lf 138001997414422) (lf 5436448837) (lf 5436448837)) (node (lf 2056439) (lf 666609716570521612) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 109960223506504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8264979114614571089974) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 134701986955306) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 8191246162823429537812) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 8265042148516679974936) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 954868682575216704) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 1130534361642156102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 7305658338692754096160) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 125352782151780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 891802890870751240) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342703) (lf 8781505956480817807402) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 837769590141796404) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1130512368456482842) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 1044926382410612748) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 8265096208204882935862) (lf 136902151184567) (lf 136902151184567)) (node (lf 134154714382484) (lf 134703329181764) (lf 134154714382484) (lf 134154714382484)) (node (lf 3195149) (lf 96768029392918) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 83571340296216) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 9150566955237920948296) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 138004683096174) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 909815091565248544) (lf 3309887) (lf 3309887))) (node (node (lf 6778429477) (lf 125357748158536) (lf 6778429477) (lf 6778429477)) (node (lf 8486430125394151096454) (lf 138001460477960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093924) (lf 891806189405683720) (lf 136355080093924) (lf 136355080093924)) (node (lf 3187075) (lf 107763951403076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899020805) (lf 864791188308672523) (lf 4899020805) (lf 4899020805)) (node (lf 12819243183) (lf 954868679756480564) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1130514567882424352) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 6051252713483388846100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812111379) (lf 112160387203096) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 864793390150582330) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 138001461477438) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 999903577189629974) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 12885426228) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 891794094777597960) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 127555698196516) (lf 3457353) (lf 3457353))) (node (node (lf 56628540203047) (lf 14227947604) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 1130491476795719692) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523735147) (lf 15570763784) (lf 8523735147) (lf 8523735147)) (node (lf 819738704125280280) (lf 891820490707484740) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 548883) (lf 12482723847) (lf 127556100227134) (lf 548883)) (node (lf 90068884478223274941366282) (lf 16643981418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 138004279754772) (lf 120410282221763) (lf 120410282221763)) (node (lf 3014736) (lf 5682263784414951669772) (lf 3014736) (lf 3014736))) (node (node (lf 95117487743109) (lf 954868683179196480) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 119855223881780) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 134701986922534) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 936845489449074708) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 819738702179123224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705583) (lf 1035930175990972474) (lf 69823216705583) (lf 69823216705583)) (node (lf 794715) (lf 134703328460868) (lf 794715) (lf 794715)) (node (lf 3457321) (lf 127555698114586) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454617) (lf 12214681654) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 1008926171754922074) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 765696601867108360) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424613) (lf 882796792335859750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 868363) (lf 127556905533514) (lf 1597587)) (node (lf 103915728511147) (lf 8412580083304722071596) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 138003608223766) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056419) (lf 738667307118805004) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 1117004866834595916) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 837769594705231926) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933445) (lf 1130511270018580522) (lf 5704933445) (lf 5704933445)) (node (lf 3318163) (lf 8781587009179482718228) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 8486421091800106762264) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299262110) (lf 9150593972437638709312) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 138004280197194) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 891809493980594208) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 137998104625160) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 127554354970632) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457393) (lf 936842186887659562) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 109960491499572) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 954863182198259764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 1130525562596212762) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 855760900920426508) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 14899888326) (lf 134703731834954) (lf 14899888326) (lf 14899888326)) (node (lf 3162383) (lf 96768163627030) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 105564659515436) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557105825) (lf 9150593976835685220424) (lf 106115557105825) (lf 106115557105825)) (node (lf 140752589668560) (lf 891789696731021320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440961) (lf 101166882258980) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565637) (lf 13422805064) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 138002265882632) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 107763951239176) (lf 61030076801067) (lf 61030076801067)) (node (lf 3383707) (lf 127556637818950) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 1026920779659116598) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1116998268757737524) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 134705744969760) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 720657310145576980) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 8265042167208377647162) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987481624) (lf 138002669437008) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162395) (lf 111056580591638) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 14630469684) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 999880487445102600) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 1044943976207532068) (lf 3178833) (lf 3178833))) (node (node (lf 127005875298467) (lf 125358956118106) (lf 127005875298467) (lf 127005875298467)) (node (lf 127557309112518) (lf 134701986709516) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449927759) (lf 104459510726664) (lf 7449927759) (lf 7449927759)) (node (lf 954846692946640920) (lf 108863999901766) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1044943978355015748) (lf 1138821)) (node (lf 102815948431523) (lf 864785690750517292) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 137999715434518) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 918844284206678088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 1035953265466703924) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 1130511269750145062) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 891813891221798932) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 837753100688637976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 900825485704495168) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794701) (lf 1130534361507938372) (lf 794701) (lf 794701)) (node (lf 3244331) (lf 999883785980543002) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079192) (lf 109963645616186) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 1035947769519194202) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 127553683800072) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424615) (lf 1044943976341749798) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 1106046) (lf 130857453863000) (lf 872488965)) (node (lf 130303739125925) (lf 8412697176895033917484) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 1130491477735243802) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 693631314334793740) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1035944471588290644) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 864791191127326774) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385237) (lf 138000118513706) (lf 5973385237) (lf 5973385237)) (node (lf 3547567) (lf 855768595756695574) (lf 3547567) (lf 3547567))) (node (node (lf 101165808427156) (lf 954846691000483864) (lf 101165808427156) (lf 101165808427156)) (node (lf 21475369022) (lf 1116998269160849472) (lf 21475369022) (lf 21475369022)) (node (lf 6510338129) (lf 134705745363024) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 101165807894560) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 137999044263944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 882796790993436680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391859) (lf 107764488994884) (lf 3391859) (lf 3391859)))) (node (node (node (lf 882795696851353733) (lf 125353386082356) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3154468903) (lf 100064014286900) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1130494776672829472) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 747678904554274836) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 126452293746699) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261784) (lf 1026920779055136822) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104774) (lf 16443113560) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293455) (lf 12349472790) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1117002666804592712) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589553824) (lf 693635708220506120) (lf 140752589553824) (lf 140752589553824)) (node (lf 3227973) (lf 909823892758544420) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 125358016593996) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 138003608223752) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545428901930) (lf 11811880968) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539327) (lf 114361021169744) (lf 3539327) (lf 3539327)))) (node (node (node (lf 614411) (lf 100064618856502) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 1008916274136809524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 134701986906148) (lf 6510223437) (lf 6510223437)) (node (lf 2056379) (lf 7674584206371291693076) (lf 2056379) (lf 2056379))) (node (node (lf 945853788618653843) (lf 10201579544) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12685107373) (lf 8486421110491804434490) (lf 12685107373) (lf 12685107373)) (node (lf 6376087627) (lf 138004682702958) (lf 6376087627) (lf 6376087627)) (node (lf 3178785) (lf 828750302701420570) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 868404) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 8486484175180238897236) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 90162369576968) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 127554355396644) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981061849222) (lf 14630764634) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174317131) (lf 1130517865075179532) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833871) (lf 107758045659144) (lf 61030076833871) (lf 61030076833871)) (node (lf 1026904286984699928) (lf 127557308973136) (lf 1026904286984699928) (lf 1026904286984699928)))))) (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 882809986475393086) (lf 155653)) (node (lf 162730271342600) (lf 15033417824) (lf 162730271342600) (lf 162730271342600)) (node (lf 58829979607107) (lf 1130496974890811412) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 111056580591624) (lf 16040902862) (lf 16040902862))) (node (node (lf 1155085) (lf 981886982677020730) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 112158642372660) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573321) (lf 1130512369127571492) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 7231871355800711905300) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 1026904284635496472) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 8412697184591615311930) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 138001460691006) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 7010510430214329516058) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225552) (lf 109963377180726) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 8486529211176512684116) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 104457765568520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 127555161341990) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204359) (lf 14228217940) (lf 999906875724726340) (lf 1204359)) (node (lf 837765199679471754) (lf 1035922479140732972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 16845832214) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 7305577262904345001996) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 1035937874518523976) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 8456585268) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 1130525563401519142) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 864774699795087384) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 8412670166292385923136) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 1130525565549002822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440941) (lf 1044925284241145888) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 123153758896224) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 127554086502408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 96768432472106) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 1026915281496997932) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027648652) (lf 138001058578458) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007253) (lf 1044925282898968588) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 119855828156506) (lf 1695903) (lf 1695903)) (node (lf 1107989974287311014) (lf 900819989488533558) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134154714497220) (lf 16845832368) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260681) (lf 891800691847462934) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 9150620972045170425880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 9150539933640156676168) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288929) (lf 138004280361054) (lf 6510288929) (lf 6510288929)) (node (lf 3211583) (lf 7674737335355692335136) (lf 3211583) (lf 3211583))) (node (node (lf 3020201989) (lf 116561655005256) (lf 3020201989) (lf 3020201989)) (node (lf 15503794375) (lf 16443113480) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 96768432095240) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 127556100948030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 9060728884) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1116994970222805044) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1130511269347491872) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 81369766215700) (lf 25233924214) (lf 25233924214))) (node (node (lf 936845490254913676) (lf 102264782405656) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1414164371814629402) (lf 7379562422871689527354) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 134706147754094) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277077) (lf 130853695766550) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 954875279644983372) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 101165002031112) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 1071953479344177188) (lf 3293511) (lf 3293511))) (node (node (lf 3691372583) (lf 123159530176596) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 1130484879725854732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130307430383788) (lf 108863999754248) (lf 130307430383788) (lf 130307430383788)) (node (lf 10200743947) (lf 936853188446388286) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 286731) (lf 1138740) (lf 909831584239665214) (lf 286731)) (node (lf 58827831877675) (lf 15435907174) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 15569977352) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 102263642112058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1117009263874179124) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 134705745002532) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 8781397857995132813332) (lf 1941693) (lf 1941693))) (node (node (lf 954846693886673028) (lf 7379517368183718068248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956079) (lf 1008908578226700346) (lf 69823350956079) (lf 69823350956079)) (node (lf 1126021967331868874) (lf 1130534361105285182) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 96767358730266) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 1035944470984310868) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 5905760264) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162467) (lf 127555698212902) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335435) (lf 15301959780) (lf 127556637098054) (lf 1335435)) (node (lf 164929764409356) (lf 819749697295401004) (lf 164929764409356) (lf 164929764409356)) (node (lf 44535388872717) (lf 138002265882646) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 954875280517398604) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 8412553067204515938358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 138000521838634) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233365) (lf 8412616101106624823320) (lf 48930482233365) (lf 48930482233365)) (node (lf 7084410014100092207262) (lf 9150566950839874437184) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 1130517869235929162) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 747685504979615776) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 12483280954) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1117019159479009382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 909817289648668680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375473) (lf 7674728333653995716650) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 100064618266676) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 864791188308672564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 1130514567479771162) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 765688908372852748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 123154363039840) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297241) (lf 8412670160794827784246) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967005383) (lf 138001864065092) (lf 14967005383) (lf 14967005383)) (node (lf 3244301) (lf 891802890870751254) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 1116976278928293912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744817) (lf 981894678385999944) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 666609712007053320) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 127554086961184) (lf 3350935) (lf 3350935))) (node (node (lf 6778298373) (lf 126457259802696) (lf 6778298373) (lf 6778298373)) (node (lf 1646665) (lf 138001863180296) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 93464394285064) (lf 128108541542600) (lf 128108541542600)) (node (lf 3219847) (lf 936857585956028486) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 900819990092513334) (lf 4899086345) (lf 4899086345)) (node (lf 16040468655) (lf 1008911876090232884) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1130517866417356832) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 828750302298767380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 116558433779736) (lf 5570207763) (lf 5570207763)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 134703329247300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 127556100014102) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 13422362676) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 981896877409255500) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 909808493555515400) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 7453340379872779288612) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952352403462) (lf 136353669906516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 1130493675819008012) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 882809985133166600) (lf 7449960527) (lf 7449960527)) (node (lf 900803497418096664) (lf 936856486981271620) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 548899) (lf 12482723851) (lf 1071984267414585406) (lf 548899)) (node (lf 90068884532267570048622602) (lf 1032298) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 1130534358286712852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1035933476472012864) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 1026943867054456884) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 138000521805862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563640382) (lf 96766956077076) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256524826167014998022) (lf 819738703521300504) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 1035930177333149754) (lf 69823216672799) (lf 69823216672799)) (node (lf 745557) (lf 138001863344196) (lf 745557) (lf 745557)) (node (lf 3522857) (lf 855768597501820954) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454609) (lf 136351656640566) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 8486529214475047567450) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 96767358222344) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457381) (lf 8781532975879558823974) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 1138794) (lf 999913472794493008) (lf 1597603)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 16443572246) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 96766418665484) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 981901276328181844) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 7379562420672666271798) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933397) (lf 1130512369530224682) (lf 5704933397) (lf 5704933397)) (node (lf 3350935) (lf 999880487445659668) (lf 3350935) (lf 3350935))) (node (node (lf 10738671764) (lf 8265096191712208519192) (lf 10738671764) (lf 10738671764)) (node (lf 864796144030826654) (lf 8486529200181396406336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1130534361910591562) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 96767761383456) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 119859653066816) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 137998641561608) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1071946878649925640) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 999892582073565226) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1008906378532012084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 138004279803930) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 127552744783884) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 125353386295396) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780440) (lf 981884782781349942) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16510599378) (lf 138002266718282) (lf 16510599378) (lf 16510599378)) (node (lf 3211535) (lf 96768432095254) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 109962706092076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1008916276150272072) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709957996704) (lf 76971719622664) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473729) (lf 855780697230000164) (lf 3473729) (lf 3473729))) (node (node (lf 94569074278532) (lf 116561923440716) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 138002668584968) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 108863462883336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 1071965574777389126) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 1035927978913873974) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 105561572507700) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1130534359092019232) (lf 5436465225) (lf 5436465225)) (node (lf 1121531563521933496) (lf 792723704303091732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 8486403096093294919738) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987383320) (lf 16443179096) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195163) (lf 114355115524118) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 15033172020) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 9150621000632472748108) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 127553281097736) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 909817290588504100) (lf 3211601) (lf 3211601))) (node (node (lf 127005875364007) (lf 126458467762266) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309112516) (lf 138000521592844) (lf 127557309112516) (lf 127557309112516)) (node (lf 8523735119) (lf 891820483057057800) (lf 8523735119) (lf 8523735119)) (node (lf 981868290710913048) (lf 999907981276201030) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1204357) (lf 12886040640) (lf 7674755369545411149892) (lf 1204357)) (node (lf 6862972516324592599178) (lf 900814488306352172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 137999849668630) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 792714907673067532) (lf 679987) (lf 679987))) (node (node (lf 918828891648401546) (lf 954873081225707592) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824083) (lf 1117018059967332404) (lf 12550824083) (lf 12550824083)) (node (lf 12470404363979179180050) (lf 1130512369261789222) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17249018049) (lf 101165002588180) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 837753102030815256) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 7822338327135587500096) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696397) (lf 1130514570432561222) (lf 696397) (lf 696397)) (node (lf 3260715) (lf 127553684307994) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453079184) (lf 112162668904506) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 738678302235164680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 936839987864404006) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 1032203) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 8486484153190006341676) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062963875027697860) (lf 1130493676758532122) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 1044919785340747788) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 1117009264881107028) (lf 1302663) (lf 1302663)) (node (lf 855785096552530086) (lf 9150449851752004452406) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972254741) (lf 1130525563669954602) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 84668301131798) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 7822338331533634011208) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 1130534362313244752) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 7305766425083811184672) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 12885770304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 137999446966280) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 891803990382395400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 12349472856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 125351036878859) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 864793387331960884) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 1130496975696117792) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 96766955536404) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 136348502573176) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 1035927978309894198) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 16845766744) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 107763951239190) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 109959619362888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 720657306387382280) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 936845490522816548) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642884) (lf 13691076684) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 16443572232) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 15570698248) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83571943604235) (lf 127557308907600) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1155211) (lf 864793392365174842) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1035937872303685684) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 138000521789476) (lf 6510223433) (lf 6510223433)) (node (lf 2105595) (lf 738671708655091732) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 774702702281457688) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 918836585679126586) (lf 12953559213) (lf 12953559213)) (node (lf 6376087579) (lf 1130511271360757822) (lf 6376087579) (lf 6376087579)) (node (lf 3211553) (lf 720660608680460314) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 16643981364) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 9150566961834990714964) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 91262015422472) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 1071984265669754916) (lf 3178841) (lf 3178841))) (node (node (lf 1035927981531652230) (lf 125359358771296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 1130525561656688652) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833839) (lf 1071964470836232200) (lf 61030076833839) (lf 61030076833839)) (node (lf 1035911486239457304) (lf 122058139484248) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 7674737351848366751806) (lf 286725)) (node (lf 19864535048) (lf 15301689444) (lf 19864535048) (lf 19864535048)) (node (lf 99739700883462732043010058) (lf 134701986775060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902830) (lf 114355115524104) (lf 16040902830) (lf 16040902830))) (node (node (lf 42334217674757) (lf 102263641948218) (lf 42334217674757) (lf 42334217674757)) (node (lf 105564995960976) (lf 1026937269984591924) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 1130514568150859812) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 7305658332095684329492) (lf 2105533) (lf 2105533))) (node (node (lf 117108257235077) (lf 83569997676568) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211759) (lf 8486484160886587736122) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 1130525565012131902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 747682206444732442) (lf 3211559) (lf 3211559))) (node (node (lf 87046201075363972919787536) (lf 112162400469046) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 107756703105032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277151) (lf 1071953479478394918) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 14630871130) (lf 1071964470836396100) (lf 1335431)) (node (lf 1417261) (lf 1116987273641361452) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 138001460477974) (lf 5167996997) (lf 5167996997)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 109960223342664) (lf 385055) (lf 385055)) (node (lf 169328347742228) (lf 7379535399074901999670) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 134705745018918) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 7527172385566955733016) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 954868681233039424) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 134705745281094) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457325) (lf 792724804620042272) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1035953265735155812) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 96768029392904) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 127555161374762) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1116987273641295879) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1035922480751755308) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1130507970409906202) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7010510422517748121612) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 119856096591962) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161190) (lf 8412634131997808754742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134154714497172) (lf 134702926528574) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326217) (lf 87966836064278) (lf 3326217) (lf 3326217))) (node (node (lf 10404369013426501148682) (lf 1035911485635477528) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691389089) (lf 8265123239698251857992) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510223393) (lf 1130534363252768862) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 891800693055733792) (lf 3244351) (lf 3244351))) (node (node (lf 6778363941) (lf 119860189937736) (lf 6778363941) (lf 6778363941)) (node (lf 15503777987) (lf 16845766664) (lf 15503777987) (lf 15503777987)) (node (lf 136904835899593) (lf 101166478606344) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473785) (lf 891820490170613828) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 837769595309211702) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 102263037575220) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1103490771094913056) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 792718206744870932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 7822284280641524072506) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865689) (lf 138004682637422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 12348751894) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 12214255668) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8265123241897275113548) (lf 1597507) (lf 1597507)) (node (lf 106993846205060452603936802) (lf 855765297221763080) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3342663) (lf 882806693040783396) (lf 3342663) (lf 3342663))) (node (node (lf 6912598055) (lf 125358553464916) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614661) (lf 137998104707084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 114361557975048) (lf 1957999) (lf 1957999)) (node (lf 10201686040) (lf 104465953390654) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 548875) (lf 12214919222) (lf 936853182003937342) (lf 548875)) (node (lf 58827831894059) (lf 136354877866086) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 1130517865612050452) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696963152) (lf 130849266401288) (lf 24696963152) (lf 24696963152))) (node (node (lf 9887797121270329483274) (lf 102263910547514) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3959857203) (lf 116556688949300) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1130534359360454692) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058959936815292) (lf 792727002838024212) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 116558232961156) (lf 7822239225953552613400) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 9150593969139103825978) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021967331868826) (lf 1103490773510832196) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408169) (lf 127555161243674) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454623) (lf 125356540198966) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 116556689129556) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 15569436680) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375461) (lf 7305793449980110340134) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 15436144742) (lf 1071984267951456326) (lf 1597579)) (node (lf 164929764360204) (lf 7379535393577343860780) (lf 164929764360204) (lf 164929764360204)) (node (lf 5436448781) (lf 138002668584982) (lf 5436448781) (lf 5436448781)) (node (lf 2023635) (lf 1044916486805815308) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 981896878281670732) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 837769593363054646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 138001058709546) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 936830092259754004) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 9150485864056349065240) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299327662) (lf 981890280339488832) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321375) (lf 138002265997386) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 1044926383752790048) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1117019159881777254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 936838887815544840) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408241) (lf 882798991359115306) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 102263909990452) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 900819985864507444) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 1130517866014703642) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 96766419206156) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184537) (lf 8486457137089800208438) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577716423) (lf 134703463399494) (lf 16577716423) (lf 16577716423)) (node (lf 3260685) (lf 90165859352598) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 11543150636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 8486511190180933402696) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490593) (lf 96766418583560) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375425) (lf 792724804888477732) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 13422641224) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 134703462531080) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 12349472776) (lf 136355080093896) (lf 136355080093896)) (node (lf 3416479) (lf 108863463030854) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899151881) (lf 954863185621057590) (lf 4899151881) (lf 4899151881)) (node (lf 11745452199) (lf 1026926274868150324) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 137999447425056) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284712) (lf 7305631310497920057364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 7822320309438543102010) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426767385) (lf 138001998348358) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 107758045659158) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 13690830900) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1008918473831350348) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 936830091722391560) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7674737337554715590692) (lf 3244363) (lf 3244363))) (node (node (lf 100617059360931) (lf 14228111444) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362699792580) (lf 1130494775330652172) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449960495) (lf 891817184522125320) (lf 7449960495) (lf 7449960495)) (node (lf 900803497686532120) (lf 107764488273988) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387450) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 16644030584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 137999044263958) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1116998269764829248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388643) (lf 1117015860944044084) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 138001058676774) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884563509310) (lf 127555161194516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632912558071889926) (lf 7084387477402337886232) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96111964126363120197550110) (lf 102263037968442) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 745549) (lf 1130525565414785092) (lf 745549) (lf 745549)) (node (lf 3162411) (lf 8191210137324945391642) (lf 3162411) (lf 3162411))) (node (node (lf 864779649745617040) (lf 12214845494) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 9150612001129799385178) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 891797393312530440) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 7674737338654227218470) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 127557308186704) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 16846225430) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 76971719704588) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 1130514568553513002) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 127553281654804) (lf 3449251) (lf 3449251))) (node (node (lf 12349284500) (lf 8412670144302153367576) (lf 12349284500) (lf 12349284500)) (node (lf 860289795624386718) (lf 1026926275271098432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 138002668650576) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 127555161292832) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 16441851912) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394310) (lf 96768163627016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539313) (lf 127554758049834) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221666949) (lf 123154362794036) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1026920777309929524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1130534358689366042) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 720657306387398676) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475160) (lf 8412724203990356328502) (lf 136351858475160) (lf 136351858475160)) (node (lf 16510501062) (lf 134704134488144) (lf 16510501062) (lf 16510501062)) (node (lf 3244303) (lf 93464394285078) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1035937872572366920) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668512) (lf 127552744161288) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522881) (lf 882802294994272292) (lf 3522881) (lf 3522881))) (node (node (lf 125355869642914) (lf 119860458373196) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453641) (lf 16442392584) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 111062486171656) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441023) (lf 111062486286410) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 918844280247222324) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410180968632) (lf 7305649324896429572116) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 10201415704) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 9150485882748046737466) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297449857048) (lf 138003608961118) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244315) (lf 122052099637270) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 15301640244) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 112158642618444) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 84664140349448) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 936838888352776228) (lf 3342673) (lf 3342673))) (node (node (lf 819750800901554310) (lf 14630600794) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 909834881834975240) (lf 8523735087) (lf 8523735087)) (node (lf 1008889888475185176) (lf 127556637884486) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 909834882774548548) (lf 1335429)) (node (lf 783720904639398026) (lf 981879282806980652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 138000118136854) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 828743704692031500) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918828891447050372) (lf 981894678989979720) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 837769598262853778) (lf 125352782102580) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 1130514568285077542) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 7453340371076686266388) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 7822284261949826400280) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405495) (lf 8043699256020504772672) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 1130517868967493702) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 792723705108398112) (lf 3309867) (lf 3309867))) (node (node (lf 8265006124671624741008) (lf 116560715481146) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571875973) (lf 119855224012890) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012120989734) (lf 96767760924680) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359083) (lf 127554489614374) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 1138814) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 1130494776270176282) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224480056518695862450) (lf 7305631306099873546252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 116557293273172) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 7822320307239519846454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 138004279935018) (lf 5704818709) (lf 5704818709)) (node (lf 3178761) (lf 999883785980035094) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 981868288764755992) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475368992) (lf 8043699260418551283784) (lf 21475368992) (lf 21475368992)) (node (lf 53332690018385) (lf 138003608223832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 855771896036704288) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 137999715434504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 936839987327189000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 15570763952) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 126452897726516) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 900822184887795764) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 138000521756704) (lf 14027448519) (lf 14027448519)) (node (lf 2023607) (lf 101165002047508) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1116992771199942710) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 138003608895582) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 108863462883350) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 1117002667207360584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 738671705165299720) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 96768029818916) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 136353133035596) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 16846225416) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 130853695766536) (lf 15906676941) (lf 15906676941)) (node (lf 9329000455) (lf 122057602613336) (lf 9329000455) (lf 9329000455)))) (node (node (node (lf 1269899) (lf 900822189115768890) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 1117002666804314164) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 134702523777060) (lf 5436416017) (lf 5436416017)) (node (lf 2056429) (lf 8781388850795878055956) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 8412490000317058220056) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565801365676) (lf 918836587021303866) (lf 105565801365676) (lf 105565801365676)) (node (lf 6107586635) (lf 1130512370872401982) (lf 6107586635) (lf 6107586635)) (node (lf 3244321) (lf 792723704705744922) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 1032244) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 981901275455766612) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 93461307113480) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227993) (lf 101166882275366) (lf 3227993) (lf 3227993))) (node (node (lf 8486322024707295297670) (lf 126458870415456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829040083011) (lf 1130534357749841932) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324303) (lf 936857579513495560) (lf 69826438324303) (lf 69826438324303)) (node (lf 83571944275992) (lf 15570763864) (lf 83571944275992) (lf 83571944275992)))))))
set_option maxRecDepth 524288 in
private def p34814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426c20c8bf9086a347a8bbc2a122eb431c332517382b6058461d472d8e5a0a828b8c67b0c6e18ac0b7911105860cda8b7cc9f0b323472365c7cd0d9545b633c8c3f189a166484d8c4aa2d7411c3c751698bd22e7a8b3c70722cb1f3438c516382b202ac04591618da61f2c364515f8bd628428aec67b162a17ac58950fb88ba43ea8adc45508b2347235ac76701561ad436e46ad8d5a456636b80aaa2af02ac1dd86d722ab1ef43b0515380c6019464e5151834608928a7c599229943ee03e867921f545361b783bea29700c411251498cf60aa419783471989451e33c845508b2451666a909b19a143f684d8d24839b1bac08941c98392331489190fd04ea019c33d8679056e0cdc0fb80b7018a05dc0b98035035610746218bf518fa32b466f8cd50a0e08a44ad41c984ea019c0e681ab0391450e89f80aaa27b44f405551418f7a1baa89fc6eb0f7a1b5a89ec6d92277421c089513981561b5c35686eb023544de0b08165186544d62ea8c2ca26701dc03c8c40a26301440ea50f19886058461150db80fa43c2511c7cb0dcd073686d827500ce07260fb82b7198907160e281cd0392288a887c061221d44be05590f3a1e61afa874c27500ce0adc0fb50db8d0219fc13a807d21d2093c00f90db0162025a88dc7a70df1436e340867f04ea01f4874824f0cf60cdc15b80970d0219f433d80b101b2436a874c67b22611aa6340867f0cf643a4354807d2236449c13a912f049e44c60d98224a25f449c8958cfaa25b0f9c1d6512b8cf60d14894c2b7065d449e88d8c8f195208045f0511b8d5243a41208ce6a1ff0ce4154832ea1eb0584089470584ea0b0a352c6a50dce0452379c7cb0e091aa635480b721fd1aa65ff90e92246445c63a80cf04d601d43798cc1223643fc05e817702e6351c61c8c570d5204945f046a981de018487790f5221602ac12d8ca903ee0aa408986e70dd21a9435486fb0dea060c0a281430a42083c50a50ffa1d2448c135867b21fd446e874912304d619ec88d90ffa1fe0cca88dcbff21d2448c88b8c750062441c62b86f319821a0433f8255035632a412d8063006a033c87a80750cf203140bb841d1a8e30e469a90ef01de141c88d51258f9a1bd2379cbff21d2448c88b8c75019e43d41358075044e19ec33c8231044a323c0188035008a441c62b80890d921a943799125066603140bb841d1a8e30e469a80ef0a0e0512892d0e921fe448e340867f0cf6094c12b808104e244860d682248ebb1f2c3ae511f889601940b280ab0dae447635687610771446e0a280ab0dea44663e686d4a22f05bc33d826b222b0d2c19950e9a1d233ea889c6fb0305442e0778061221543ae31b862b00ce0b0c87550e98cf643a46738345066602c414051118cf605bc1a38332a21f03bc886c0ab22171b5c884c6ad0dd60452883c17321a544160288096a2071bb43d3870aa2031b9c3e586be8dc31f3437050ff868a33ea87ec67b03bb02040ee50fb886a106283ec08320f91ace359870ca1f3426c26d47a18f9e1e820eec2710441075e0eb801f03b943de33d867902a301fc0a850f582b630e2879c7cb0da543c60278096a1df19e422b845321db34ac84d8d34a1d719ec05e80bf066d43a61358ce6a1cf0cdc0bb90e58c6a4192871c0b101660cda870c1ab03ed437e3ec87b38c221ae635c87b2a1bb147c2ac50db86ca0cca86cc021006a075286bc51f09a9435631a862307361312869c67b0cf2434603f8154a097192482550cf8c6a18ac1e5846b09a90cc631a862b09ad0cbe19880c3065d1ce6322839709891aee35d87388d7b0b9439d86bd0f7e1992859d0b30e7506de0da81b70c7d433632085c50cdd432e85c90c3a1861f42864c6490d2d431e3e090c58f9e1cb235bc7c30d6e1d4c19d50c38d7a1efc33350c18cb2190434e82cb0ce542fe3248666a17b06c401b50bb8d7a1d3a85cc6510d2d42de0be833c8e6b1f4c39a472f8e5e0cf435b8752a16b1f44859c7d30e5542c614682a2a15f1adc39b82aea15b42a431f50ab8f8a1cba854c031006615ca853c27104394296137821e892f177c1d0843c891b123405a8496a147190c26250a1803a00cc1d5509f835e06b4849509d81e60422833c37920cd426e041846506f2107284cc5a10c7d19de34d8676a12f042401881daa12b1a6c2e842f58cf60bec17a50938cf60bd2848c6570ce9423e17e868ea11b02d40628198a11701a432d83caa1131d8c843c7a70dd94216034846521070f2c2d4c5a10b5218fa840c0bb018200da0d8c1af036218fa269c65b09a601a423283caa0ff020c5ed907d88ce107283dc133021141e632b866ea0ef18b431c84d4a0eb195433a41a1815e02f40ce419b834202c40cd50738c8219da838c54d20df118424a4b178cf62c5a836c0df20d70d54143506984da182a833c08308ca1052832c62b09a9136626c862f09a5418e33e855a8aa3154434750618a961a3a82fcbd30a0e2f6a82ec4d509a6196c82d505781060dcc82b505b88be01a41f38371079541660b8854d08c214d282bc43108ba105282ac1b30439414e332857920a31f043c8c7cf0f21413e31a86270917178c3474485890a122c064504d8c9216fc2f3904b8cca1a54824c7bf208f1f4c3e8504581f2053a821c64d0ccd410625184a5006d40fe149830305c540f60d9826f03fd) (ReplayFast.packedGroup 6 0x116c2ea80ab1a021b5c84d841d0f7a33fc1b38761077d48c605880c3050d48be0b9922124522f9c01d8175186648940b98c2704c205b460c80d302ae017c061922701561b543e686a70da61f2c364813d0a4202dc33c867b03c248ae9158152a45b089c140522b818a02dc33c803301ce107400b8c2d07fe022a914c201220a306a913c07900ea307c9088be6a44b19e42298457185a426c61551d9a3b208928dcc17302da318c092815700be46e460480e9022946e605b91b8a44333241558c228bf7096c0d480790db21c2c05581ed0b2e17ec3069220a447032c06980cd18762fa41aa8241051148868778d46a243450437b5119802e02ac88c86a68e3f1e2438f4c7d8cf631f465680812241487e0d486db062e0c6c16f8691241a315a36dc7470e961ef43c487090db607b4055859708b641a4877521da43a315a8ffc1ad23fd487616f8cc0a437107466a475b8f7a1d6a90cc2671921485e3a68766a42b096406d92111922097464c9213868a0a1a908c07d0cf608d4110520f888e4604654920d84da1822905d161015508e60288239241306b40ea52078daa02aa8dec0d3237a316a902c15721ee45ca901ccad05be3322894c67b225148060408c00a3ff19ec040823104452cc60908b30a3fb0adc1b050e9835643a28d1c055234547ee09982daa3f30b7c0a151f780be0334044807123eb1b0c36651ef81de044a8f4c2df042129660338a58a39701e410851b59672080c38987c68e5b1f3c39651a7860a0cea290c907237a1482859c2670449300633d91e88a43241c29091bb02692b7e151894181fa04d2290c90700fe19e433d8521128204ac09291b51801250603f86790cf6306409091b518051af68d3860c8a43241c8e5817502e62b7c19c8679129624fc8f786bd184e30cc2908691128242cc61c46bd8cf6241c03f86790d7a47ce07381528d7b1af415490baa3df19e449f894b18c631c42908691128242cc63a51cba1ee241a8e4c7d50e7b1f3c39e50bb80be034c0ad8181022631468a086fe8e3b1e9c38e4b318256306256fcc311662248c19d8679127e19ec48d894b0cfa1d443ab87cf0eb21cf43ed82e50c321a5c28f85210aae25024a4c0b1050d241e6218bbb15be472456f90bb0d7a18dc315867b182e0b0416482cb06aa30ec092894b123625248e68906974b037c14346d18e9a1b42598c67b23dd2b7e598862b0cf618d41358adf06652cc66238b3123d6472a598cc510cfa19ec07180df189e30ec2ad8549161a2e941828b30a3d709a414350bb988a1af48f582c90cf625ec4de8a1513520a3c18290baa20b01f406d8241220947c60c9855aa3db1f0c3a951eba3da47aa8f7c94b12360c1449151ed81fa188c31a84c7122547ae4838c17024631428f4c1b304de08928f3c97b122723dc07f89ea8d7b244c35e8993062228528f2c53508d6135a8f1c71f002e1e2435851e184820a12516ca2d21ed477e13481f6a3bb1cc4389c7b50e25476e2d584daa3b300c40a951d38c5618d426850f3815643cc0384c31986231be6378c1902622ee2637c129024e2ef2618cc3118de04945ec51cd851e2aec151519da2ea0a8a870c54118a142ce340867d06c21564832c26d235d2b863048c3895771ccc3ac87c91671296613490e0945b18d40ba90648d7b1af4489c67b13511cee33d8345065d1af635e873b037e467452c473b922619ec8e986bd0e762b840b9833704e22aec1a286810cfe093c52c8a2d051e070c8594ae195760d146214adf82ee135239dc6bd14b21af414782e50e761f4c3df8ae1239a2b7a570cb3915c1244e67586bd14b2309c8e986bd15762b8414782e50e761f4c39587bf05462ce456f82cf1226048c6824b398c92199235ec6bd23aa42e43ea87cf0e7a46ca552c3eb09211af61498aa51762193435e4aa58526474c59c867b05ca1cec3e9872b154a33ac6228173066e09ac6624aa58c4618d41678aa512960a8c07e80ff098e2e3a8e9d1d3052642ea8ebc64d0cc94756315863521ad474e52c828f21754746094812317691f0e3e287c2a39f1b6c055477b8f9e1dea8e6c6230c5619f433951c7851e0a8a8e2c28f05c92c5e19c867b238e471458b51cb987e311c31b862b0cf6305c16382ab238e2aba8e4c3451889471e8e3830306222ce28e3cae1060a2aea85dc2e5067642ec39d51c586162aba8e1c28f0541470668084551a1946fe0b98336a37b05b487b51bb80fe46e633c867b236946de03f86790cf600f460491b581e2054a8d9c29306220b9286dc0d921b546c613c91af88c618223e8c7d30fa243228d6cc410baa313282fd05f177546ae2378608a353118c064519fa33e0cda8bfc45708a645fa8d3c5b309b5469613c8608a34706ac0ea51a18cf60b3c166832ea33f0314304519d851e42ca8b9d173182e056460c519b98ba056c60f513ba276180603186d90e1602ac30081eca333084c05591190e311c5e3e58716a32f19e465b909b1969465633c841922f2107c8c9c03b011546460d4859903d9463e3de8708980b307c6028bc3231b0484089518b8dfe1b0e3de86c2a31319e45e9909b17a1461e0308114a30b175464f5183824a06028c0c67908aa11648bfcc9f2136327289cc0612271441e07380ef220d42ce15090b305c945f63e9873aa20f441c61f517b818a0cda8bcc6790106)) (q (ReplayFast.packedGroup 6 0xd9c90d50e1824a055c02f80050229320661b85fb024a034c0ab818719021bb43d386d902ee034c0a9815700be07946218cdf00ee150c0558cd9228e46c46734c8182ae034c092818702ee054c02f8c8121c2314a640c15701de045261bc5fb055205dc39d8cf7186e08046404c3782a6311403b812501a6055c06280b700be47fc65781812216096c38080ab0f4e113422984570d9e465467845fb82a644246218c45068a17ea247cc37091e080431b862b058e1a940a980c5018619e431991090a42310c61e91ff1882182462b91ad0baa426c8b685bf0bd62b72884c12522112b4e2f68ad2a21303bc85d448f891e30de61b8c9898ef03140618608986f30dc5f78153187e04940ab80c300be2cc416f8c912422325261bc153187e01dc352812501a6055c06180b700be19ec0c08b310e020b7c3d38c910d9e30dc1104b3181de01dc87746a58cf60ce459882a9065e31dc247c2ab091e1a9401d803f17ee320c88292208d4b054c62380ef024a034c0ab805f00e21a9435f448f879a4424681848f19fa0f7c682510987c23412247c153188e03bc03b812501a6055c06280b100be045437387cb0d921bec0c18537091e107c21d919317ed31de19c867b16620aa41978c9906060c2c63b50ef8286323e88486f698ef19ec4d64b3186720494069815302ae02c4061805f0bf630fc03b91ef0dce1bb43e587a70d921b6459880ab191e31dc01f8c95192e0a0490a82271a5302245f74c8f82a630fc03b833901a602c40618c95220a0a045f78c37844e300e01d80889663483c64a45fb82a602c406185fb050e310a2fdc157024a034c02f807723de1bb43d386d90e1648c410085fa95c3165c30646bd998247fc64745fb82ae03140618c7d0352096c05581ed228e165c3068ce682a7030c05b86790cf605d42fd815321de32920a9c175018a030c90091d90d7a34a40a946bd8cf218ac31a807900f643e465b4153a40205b40ba817302ae017c0a98cb118ba034c35e8ae101551af690080c5018618ac31a82650d7a3302570cae102da480462e81252375054e570816d02a62cc40928c0282a7476c61b8ae102e6055c06280c3017a02dc02f86790cf6054c018803301ce107408986ed0f4e1b643b180ab04ba097c0fc8d011a1a165c2d9914d19fd476e06691daa3e7097466451bb986e2b840ab805f23e61b5a601d1bb1805476e09e852102da031406180d301aa31b45f590fb23b631aa8f9c7bd0dd604628ecd201186e2b840b6817502e6055c02f8d0718e232f4069807904ba476405586d70f7a1bac8f951d982ea03140618679237a34c484d8d2508b218246a351bd818a030c22884551a4a351c6a2c5b30c1930de61b8175055217ec6529201197a04f429080c5018602f405b867903ee351401a86db083a351c8bfc5d51a6130de2fd80c3016e19e433d8c3721df43bc8ec8c90a1df17ec8778173193246f409e852102ae0314061805f00f2097405586d70f7a1d848bf8c9f0baa46e63048ca8a2ff17ec87780c5016e017c33c909b083a32741b3837307720f4c64d50ef8cf245fa61bc0c5018630dc694c45b0c1243ba61bcae1186e1d8c3d386ed237230dc3b087bd0dae48040b6815700be489462e80d31a5232fc03d86db015648a61328cc0a44b30dc3b087bd0dae04f4290816d02ae0314061805f00f2097405580d31a52476e2ea9234986f30dc694c2a902ea031406180bd016e19e4315863503ee07f401a841d23b634ca61bd201055204f429080c3017a017c61b85d503fa32fc2cb85ab229a32d261bc2a9018602f402f81fd0b2e453461b8d2b0b56352a61bc5b30db634a2570c5fb027a14840b6817502e6055c02f8c1d1832309c619920101a6489460f807904ba02ac36b87bd0ec22b841549229185a175461c86db186d48a606280c3017a02dc02f867921361074615803506ce0dcc0ff8c290b2e0f4c1dd52278b2e07e2570cc2302ea30cc9128173184e17ec60e9201183e09740b68c1901a6055c02f807901561b643d38749018a030c57081570162030c348831b17cf0ce414346db818a030c2d3860c8bf704f4290816d02ea05cc0ab80c3016e017c33c867b0bf630646138c3301a6098491286db244e48a40558be70da61b5401d87cb0f9a1b243538201183647fc60f81a924551b6e61185fb82da1b6c2fd80d318bd17ee36d922f027a14840b6817502ae0314061805f0402317c63e85fb0f4e48ca91ec45b21dd1b6e06180b10db60a1a91dc6790cf62b541828aa8a46f31ac84d8c68a4671bb40ab8c7980be049408c46db82da08048f0922f02ea055c06280c3016e017c33d83392466098491b923b18f2322c908822517da068c30480750db6323c348831aa47705d48ff8cbd23fe055c06280b101860a14304824119822fc422d869100ea02ac18d86d90f4e1d2291ccc5d23fe31628f0c0b10186034c0668c5923c22faa91bc261245e04f4290816d02ea055c06280c300be17ec3d386ed0e920c6c8f98c710d2248d63048c74a3e7055c05b805f0cf219ec09291f2a46748bc09e852102da05d40b98157018a030c05b805f0cf219ec6318c8301a604948ff8cb10bf61e9c37691f3a3e6044a917c13d0a4205b40ba817302ae031406180b700be19e491782ab18c6341c10081e503d2034c6648c8323fe32c403c86091a1a) (q (ReplayFast.packedGroup 6 0x351490f5135a1fe05dc614815303c248048998157018a030c02f867901561b543e686f50e3246f484d8d451662476c0a1801101de085c89a8c38a3b743fc59886d70f7a1bac0bb815702820b7c9078c6296631b5c3de86eb0da61f2c37d817703c248045988cb0a37b30ac65a8cff01de47e20f2c1e518e9464e8cb84551981441e90f923ea1ff30a40a981e1240244cc0ab805f0cf631048768179220e1aa412f80ab0da61b5c3e587bd0df61bac8c98c3321fe31c28c9c1e1240230a4620815302f2441c354825f21da44cc0ab86790a0e46f484d8c6b232630b28decc2902a60784900913302ae31a46159193824a443a883d1d503c2054c0bc912b185203140618d4519dd43b606280c30cf2182491e8d25237a442a659c67921d9312633c8cff1a0e426c2838d009883465c2838cbc9853054c0f092012266055c02f8c7723c230a462b8c411892097c0554c29a46a31dc0f092010cf219ec8c991db18522c2490a81771962343491c85d51a0130a68c991db246a055c02f8c2902ee441c8dd8c269853464c8f08c7702a60784900913302ae017c0bc86a9185202ac12f8cb3247703bc60f4c29a32630a28edd23523c231dc0a981e1240244cc0ab805f2476476c05592412429476e91a91d502a60784900913302ae1b543e686f5028a03bc8ed8c26a47748d48f08c7702a60784900913302ae017c0a0923b015632cc920c177247f32c412f8d0c99670784900815302ae031405b805f0cf205e4354825f18ba307c65e8507246632dc376841d0f4e0d9c1b9876307720f4c659523ba46a055c36b87bd0dd630a40bb9107241f48cc6134c298dae1ef437586d30f961bec8ea81e102a6055c02f867b02f244ac6308c2921ff04940c090ff23dd30a68f081e1018a030c05e80b70cf230cc2838c2d083a483c1b98c28a473054c0f09201226647840ab805f246a31dc6868cb104be02ac06280c3017a02dc33c841d241e0dcc67e5237a4663092293c6910a4d48d60f08c7702a6480489991e102ae017c90f80ab1892464c91a4c49a3c231dc0f08153018a030c05e80b70cf248a420e920f06e6312291ac15303c2480489991e102ae017c63b921f01561b5c3de86eb0da61f2c37d8b3102a60784900913323c2055c02f8c77243e02ac36a87cd0e321bd48ea80b101860b7c0a180110422089c1424b3196623172919c05f024a0452917c0b101860a12915c1fd05020aa419c8316a45307849008153244f1484912d1ad18ad10362ea840c9663054c0f092011882055c02f8c1f024a47bc59883030301488e33c86910a0e27ea90fc25d2451486e28f9215876a474a907c6d70f7a1d841b3803500be0f4c91383baa3c331dc0f0920102a6055c02f845908ae315c66086a91a8e34340b882df18ea46ec61c51dba25630928eac1e123aa47660e48cc8a3ab07849008cad02a6310c16f80c5018619e433d91d519a2426c66a8d4519ce43f62ea90fc880b097416f8013002a05242028216a3ab054c62181e1240232b416f815700be464c62f8c232377049459851b9806a07da8c9c3b50c5618d40b884daa2b71ad41de41e588aa19e40f2845b22b545c60778142a2b711640b88b14a217426c69850fd8a062c220e6c7bd0399439609291eea1c3456c69584511a69322e36980aa9877338c2d28cd0986f0b7c5814c1ba13633fa60bcc1704c6099464c4c17995209846864b15a1fa34c2570c1ad0402322a435c20118f91d1e8ff82011879123e2ea8b0883c343940f081530c6e18ac33d8177058e309c60b8c1d0402308c60d91ff183e0b7c63b8c39091e07a455985f9155d123e0f08c1d184631dc0a98c1702ee309c1008c1b23fe307c16f848f00ee09840b88c1901a6055c02f867b15c21d1c4358b1495c330e433c86330c5619ec10b8b130e3216fc3e6909b0daa30b422a80aa90d7078463b85eb18711d1e33c86330c5630e42df85d5213630b2247c0c3016e19ec0d181a9044a307a0f2c67908aa116491b41e183c2079461b90e10c6e18ac18082c7055609840a98157018a017c10087471876123c6228c43187a0d548ff922310d6487c620474784020aac1308157018a030c02f867b00ee42ec62f91e1247206a416f8ab3062e1d1c3a487bd0f4e1c2430081ed15c231d285dc17123aa42ec67b835519bd43860f0910b18c633ac664835521c145b62ea8cb0a217030c0f091710162030c630921318bd441e0b8817718c5438605880c3050e33223ddc7cf0f76187a386c70d0f121bbc08d4c37867207848ea8c37217702c4061828719bd32060d482df044e084261bc1710162030c1438c5e891f314c0b88c3a83cb07840a980c30cf218dc3158635187e316c8b88171058e326465281e5091e1cee33c867b24760c0c1858b0a83cb030c06281e523711a9633c867b15722cbc1888ae883cb078462d8171194a030c8b88c990c56054c61f86790cf618d434881e519220b7c585848f8a0e43e464f41e583c2316c0b88ca5018645c464c869102a630fc06280b70cf219ec1128035083a327c2838b2f192e0d5464a41e18d4a123c0f081e5186e0aa439d8c96986f1a9424781e1220e17ee09290ba83cb123c3528c9503c305dc069815302ae031405b805f0cf217ec61b8c810dfe1c043de87a70d561bac36c90e103ca07846218cdf00ee03bc055801708a6) (ReplayFast.packedGroup 6 0xd9c01a909b0602017c33d92431802323c1128c1704ce02ac36b87bd0ec2339c668805f07720efc1e985991935490e33c8467010610741b383f700be465c92887610f7a1b5c055825923c6487a8c9c01501464914926924308b2438422a919300d2020466a82671805490e926826502c601dc02f80ab0dae1ef437592432402495660f80ef022a04a465d5253a4020dbc928c05f07720f6465d524f87ae0ee2921d24d04ca01dc0b1805f01561b5c3de86eb183a140c18c8c2c983b017c60e80ef022a04a4651522180be488466e8c2302520462694c07700be02ac36b87bd0ec20dbc69483b907b2328a694c36f00be02ac36b87bd0ec2490a5f6c0810cf6099c8ff92110442089c5f64c038cf219f423585350192038c06f855a97db01dc02f80ab0da61f2c3648bed007e08046944bed8da61f2c364807718062fb2638c26500ee058c638514f80be453a926c015248a0c0433c86370c56330469a8081180232a49268449080634f41638c3920b22c5c07782ab0bf631d2926ccc1010230046548301182e058c03b831918711af66608081180232a410086bca49709dc304524588de1ab46328cac990f11442258cb7190e34b268bc261192931c66488319183d1ab6237920c863303bc1559138802b1ab427e92452496005468381e598e2337a00ac1e500ee058c16f801483cb033406a81e4802b337c33c909b1a2e351c692845904be017c05586d70f7a1d8492680670db21e9c3a486d50f9a1c64051826921da34e400a91350b2e07e40fe81a30552085c2fc831c802b09a412f80830cf20d9c00a841d042e02d42f58318a49b351c692845900be32942cc83bca49713f49228cbd2496337a68bc679213634941e983d71a2e415c69c524b8106099c57052498b7e491e2cc8b12a423099c908524589fa140c6984c71814619ec1358c710665490e2cc83bea48317a4898523f99fe0ccc1a28ceea477028c33d8c979932325c199523985520cda876c0830cf243b291bc373246b036c22250ed88ba038c876841c992f0d1464b4d0d8bd617c45064be78d52343218cd201243e2f9c18c5229807602328ddc0d3237631aa907c35519e147e622f91d2a26f02d414341798cf605e2376ccf1068a3352356c6ad0dda44dc8f1c4690c111bb63569137235e1ab4376913784da337a376c6ed0c1133de224805f06de33da89ac05f19ef0f5c1dd46ed8d5a34c469c846d1a4a47e468391370cf6028c19b83d70d5a34c41b7844900be1bb48f14c71868a33da376c2a900be1d8c3d386ed19be445c63890e5226947e6356846d1a4a0f5c1b780bb0892035403b805f02c62b8465e825d01561b5c3de876123c70eec62cc5970c0d2b8633d8c0115c11ab662c91e304da096406380b90a0e059403b867923f2426c20c90fb086210741b38bf50c0a165c668805f08ae1ab49074bf5819a2fd2907c05f0ec20eec1e98ccca3f309b466a4c59a3c609b412c80c70172141c33c8cd5213610741b38cd918b233428f1c60923ab18ac31a846d09b546ee88b8cd4a17719ec0408225004e1a0433f867b0102088411280c9035a42ea898c05f07ae0ef288fc013077105e60408c0102f143b601480c895c308945708ca4a177037412b4c8f8cf602041398225006a19e4234841c990f118c632c2730c11316603b80d507ae447a614c67b196e0204600827302f3089464f81ad02a7080464340a3818603140a98179019a03540518be9189e43ec3049228814742ec05141e597fa43ec69c41e197fe43ec69e40a382f2034c0f08c5f014644ac63040a382f2034c0668beb01aa31b487d8c6b03c2480462e8c7718ea175433c867b18c6028c16f836b161231941fe843b15f9028e0bc80d3019a2fac06a8c6d21f631ac0f0920118ba31dc63a85d518be028c0a9913318c60b7c60c80ef03ca31640d582412261079602f803f034e478c10b417983c2054c06280c30cf230a40bc8c4b2136351491441799852054c0f092012266055c06280c300be07940bc816f02e2476c87680ab0daa1f3437a814523aa48ea598c2df029105e60f28c2902a60784900913302ae0314061805f0cf219ec0bc817723b631dc647909b1662475437a87cd0daa02ac8de91c105be2c2c58491bb0bfe31d28eac145028e03bc16f8c269663030c06281e1185205dc8ed8153240244cc0ab805f23262cc405551b9984e30b48bfc405081905e60f0920102f231dc06180c51852476c354825f23aa45c68958cae82f331dc0f091d5185243b40a9817922561aa40a981e1240244cc0ab805f01561b543e6876d03ca19e48b8917f213646e400980ef081a30b28dccc6102a60784900913302ae017c05586d70f7a1bac91b517f985233ba8b8c1e121ff48046574c418d2245fa36ec6dd01550796614815303c248048998157018a030c05e80b700be19e40f2816f02e231248ed8c4121da0b7c05586d50db21f343d386f50e9231dc87f909b22e244d66198507185943fe9008c4105be19e46958d250a0e1a4468e831d083a0aa48dc41e5985207840ab80c5018619e487f817723b644d48f08c8f213635148e082df237a46ec0f251bd9872115461651bb80be46ea647c1771852054c0f092012266055c02f8c69185646f40778125191d47869008cb51a8a464a8edd1db04ba097c67f8d451a19476e9008cb1196a)))) (q (q (ReplayFast.packedGroup 6 0x17c36a86d70f9a1ef437a8761077204560b1801500ee004c1b7814905be30a200ac0a30cf6005408a81410196034c06680d517e234dc6a2826b222e0ccc03e8c6d068a11842fd4141984605040e48cf28283308c62d8679002a028c0a08535022a2bfc651912b20c6038c61881390fce43ba651c1410662308c13486090146246c08a91c11945308e62d8679002a04f48758d29110e336482c9173228e308a8b8c6fb030d308e03b805f01561b5c3de86eb1a6e308c8a7c0ef246534a66949149814618dc315867b223b09ac1998337068a0b0a694d0eb0bce0cc408a867919fe34a484d91c0a1d7050408a8be7234a33ca682d1a517cd33ce00a8115028219e4051853518b614dc6818d0517e241646378159184e03bc9198cf18dce1f2c8894c5b822a316c8ec8141002a19e4051853518b611cc33e826919e204540a0833118b6492c5f3844f1947476c6514c5b88e619e400a80a3028214d408a867d18b62f9c2278d2919e6221c2ad8077027a43c461180ef229244e2694cc17194533ce33c85350cfa33c688b855a9947045403b805f192f309c68280ef02c204a48864c5b828248348d2811519912fc633c8d0320b2318a5f6c60904f23322198c3b506612fae09e917295ff19e482c91171a05085622c83b500be08541b3836f15fa45bc92883bc95fb19e457dc083083917ee87580c8842b116402f83b9077e0f642cc8ca282830054235814119a2028c063867b022a0054235923f02830054230814119b2028c063867b022a005423081411a060ccc1a28cf2828304540a091d9002a11bc0a08afa83c30f5c02f8afe8283045400a846715fa0504680912b19e105060a08afd022a00542378be703c2097c1eb8447016a031c060807700be0dbc2ea821503f2068c10b911d0e3508562cb8cf70ebe0a143e682270e3208520a0c01508ce031c08a80a30cf605045f58d01066e0ccc88b82a9067231ac2fd8c2c97d7111c03b8115002a11bc5f381e104be017c09f8b1381561b5c3de876107ae2bfe1b783b895fb045400a81e108ce031c051867b15fa2bfc6808333068a33c257fc01508de18ac23586330b7e04545f380c7014619ec2ea8b130b32325a57ec115002a11bc5f381e104be119c22380c700ee028c02f867b027e02ac36b87bd0ec21c2491d81a90b3233dc0f692391a01078608a81e115fa48040e48cb095fb005423781e115f704545f3846708d6111c319862b0b7e2bec09f915d0b32325257dc8871a523352443c2631929078608a81e1240245c465841e1822a00542378be708ce11ac230844700ee017c319862b0b7e07849268afb110e48446588c91222e098c8a7919b0d69221e08a8bf7110e445c0ac8bea95f719fc0428425088219ec57e8aff0bf22bea0f0c115088e031c03b80a30cf604fc5f681e1110e48446588333068a32ba443c115002a11bc5f3844717e2221c5f74bed822a00542378be708ce111c65b8c9f110f098c5f641e180760dbc212808b0d9a1ef43b09192822b005405186790c6e18ac33d8301022a032c06980cd01aa34dc69782df1a8a01f40f0850321de45e4443905918d6316c90682c7183231d457ac2ab0baa2aba443c503060218dc315867b1a5a30bc65082c70556483455785d51a79140e230846b1a3d078600a811501a6033406a8d4500fa34dc69782df0196028c33c86330c5619ec1da850321de483444381e10b7e43ec20c8ca1086e166420183ef15e943be03382690191140e00a84670a05351633c8bfb20b22faa443c3b50cf218cc315867b241a16fc443905918d631d462d85d5248d221e6968d3d0baa221a69bc67918be416466c4d2f8cf2326c82c8c5d24222faa64dcbfb242232e258bccc124222ffa281c11501aa005423085031a59221e1da86330c5619ec9248ca0822b0054051867919360b7c08a909b08ce221c58b891b19a12c5e33c801508ce426c58b920d19a12c5e33c909b07ee18cc315867b196616fc68689ac910f221c00a811519360b7c22c844b162e3456041867908ce10741b980a30a6a106416f920d19b2121c33d8ccd07a6266a58bc0830cf20054233841d06e6028c29a84190cf6346c69e83d3090e266a575c3dd0901246e0418679083a0dcc01484190cfe09a487692350191221e08a80830cf20054233841d06e6426c05185350832107c1b38c9b04ba01dc0b1805f01561b4c3e587730dae1ef43b088870d9214dc8ca8d2307c21202443c05f0772100e1ec83d31a29045664d82df02c601dc02f8115185a34bc077812921dd0fe613b8d44822b005464d81150cf2028c223853505be19ec22a844907f2100c57e88871112246c9258d3d091203241348ce6923719ec33c80a3088e14d418086370c56246c9068c3919520aac1638aae92370c0434086790c6e18ac33e867b058e2c5c57583610326416448d8c2f025234da92ed18b030d045664d825d02c601dc02f80ab0dae1ef43758503185a03bc08a81291a5d496e02f8c3901de04540948d42a4b309a43044c3b9876181218cc16300ee0c6292bc46b08de34aa928c3d91a5d493e05a80c7050949368b7915ca48711842378d3ca327017c9274c9b82c6005403b86790cf6464c041909b08ce107401a8c9b23c6323c112826719a2116467351e387ee465c22c8cc123c609b46564c9b8cf2119c041841d06e6) (ReplayFast.packedGroup 6 0x5409e867b076a11648708d3d010610648769057090e099c201921d15e1101e33c8407247a351c22c8455221633f2203c447241905e60b1815300ee017c0bc8407241a305c05586d70f7a1bac60e817902a6101c0b1807700be028c00a920d182e02ac36987cb0df619e429a85370c6e18ac18c8c2f20b20b1c60c8c310e76061a203c0150cf218cc315846108d611bc921850317fe32820bcc153002a028c33c867b02f248342038ca5194232a434880e31616231446380c905be4862203c16300ee017c0a98179241a305c05586d90f4e1e1c00a86790cf61af484d840718e20b7c5848c41161531c603480a318e2320669c8cbd01c61b42638c163002a149a203c16300ee017c05586d50f9a1bd400a84068d7b005433c86330c5616fc67e86bd17f316645fe46bd8daa1f3437a8163002a01dc203c6bd05be051a0bcc153002a19e433d8179182e101c62d845f1a72328469e869116160b7c65c91ff04023222203c16300ee017c05586d90f4e1e1c00a86330c560ed42df8d1b02c601dc02f80ab0dae1ef438480c70176005433c867b080e16645838b9b05be0c443488cbd22a207b2203d1f91a7905e6063816302a601dc02f846908c611b46968ca11a3e0dbc13080ab0dae1ef43b08c59077d054e2038153193205e403b805f17f2483460b8c96985319e4319862b076a2ffe2cc85bf17fb2e6c2f58b9897f3005403b846b08de119c67f8be71a0216641b78cf719062c563af8ae18f9a1db20a9c153080f111c225844f08924834659415382c605e4239801500ee028c02f86790cfa054c29a920d182e02ac36a86d70f9a1ef437a87190eda1bac203925b183a01a484d83192372156c63880df0da3020413380c8880f19e4051920d00ee058c02f80ab0dae1ef43b081e10daa1f343b687190dea1b4c3e587730a6a14dc64e8d2b1a460f84240841f080e347423bc0830831101e00a8077190a10942068bf9242232d20f0c05f07ae30a20a9c16302f201dc02f846b08de119c60b80ab0dae1ef43b08153193a078464f415380ee058c02f80ab0daa1f343b687190da61f2c364846708d6031c05d80150cf6054c1eb92571a3a320420584070baa0024651415380ee058c02f80ab0daa1f343b687190dea11bc2358467002a054c68e8c81190a101a0a9c07702c6017c05586d70f7a1d8436a87cd0dea00540a982df06cf447c0a4415380ee058c02f80ab0dae1ef43b086bd18e216648ff8cf702a505e6239801500ee017c33c86d115c211dc0bc8d07193233fc0b2909b1a02483460b8be701561b543e6876d06ce320a23bc679089a112458a417995c21b4400a920d182e33f433c909b00ee058c02f80ab0daa1f343b680150cf605e41f08bfd08ee0b7c5858cbb1a8511de36c87a70f0e1b543e6876d02c6005403b84770d792ff603b816300be02ac36c87a70f0e1b543e686f5002a004c0a482df17fe1af20bcc67921361b543e6876d0dea1b4c3e586bf02c6005403b805f0cf635140bc82df161605240028071023a2ff465dc40d19e52ff60518c371a5233ea0bcc67921361b643d387870daa1f343b68163002a01dc35e8bfd0d22149429f8cbb04ce05e423d84069a53037c6944cfd8cf218cc3158d251a5616fc348916917352b86368801500ee017c33c80bb018e111c5708d0719fe059484d846d1a02305c5f380ab0da61b543e587cd0d921db4641800919fa32c4211c5d50846102a67ec67b242208845fb8227084a0232641c40d080e32c4212921117ed0d9e33c909b1a0219fc1b3836b19fa08046858c8307d2162c02c910508820eb2679c6911a6111de23986790cfe2ff4348852508ee101c5b69197242211025fecd31197a101c908842517f92b86368805f002a33cc223807702c6305c055840518b61b643d3878715c20f840b1844717ff149c69f44058daa1f3438c86f502c601dc65986bd080a2ffa68dcca50a4e32a2570cd4515c12ffe36a87cd0eda111c05a80bb002a01dc6598407083e10842128d1b17fe014c04c4ae18cf2426c36c87a70f0e1b543e6876d002a19ec57086bd05be0f0c5784ae182c6111c06380bb002a01dc2938ae11a62103465e4d458daa1f3437a8163002a01dc3b34d2986aa065a62dc0150cf219ec6928c9d1a561a4458582df18b533ce0b18447018e02ec03b867b08d211b468e8c9d04c202ac36986d50f961f3436486f50e321db4640840700121014651ccb5242208845fc82270119320613080b5017601dc20f8421084a34445fc921100a632d4640809a990b058c03b840518b732d410091ff19091b4603b805f08960f5c368920d182e328c683816518b5328e368920d182e0f5c225807700be058c62dc0ab0dae1ef43b08c2897df32449088bee986f11cc33e8559002a19e433d8d4718ea1af42a18c3698530ed41dc83bd06ce0dbc57e916f1a691b461eb844b00ee017c3688d07193205946148be7182e16648ad4c29818e112c00a807700be11a4680836f1852316467b4c298ebe1d843e687bd0eda1b5c20380ab084a096c611cbf7242232c2368c44b00ee017c0b186d1182e02ac36b87bd0ec21b543e686f502c60f5c225801500ee017c1dc876780260512368c46902c6031c05d83d7089601dc02f867b028202ac12e8261185232441b7921104420ee45f782270ece109436892288283)) (q (ReplayFast.packedGroup 6 0x1b5c3de876103c1123e1da862b0c6616fc33c8cc9192a339c66f83678d2216645cd41418292469408a8149249605040b18bec82830f5c0a0815380ee017c08a91f301561b5c3de87610daa1f3437a820b002a480c1b34141822a33246568c8f0281052608a801502a648040a481c903cb19e433d92030e92339a0a9c3b5022a005433c86330c56054c2df81e502c605945f38c9519be123c2cc84671732175466a41e5822a054c35e80c700ee028c02f867b0156079436b87bd0e12221c19b91270552464464a4887822a054c0f2820b002a0ed431586330b7e19e433d8c952406339c2cc8b068ddb33243738ce68d7b305c443912682a70454237815302ca337a0a9c11503ca054c12d8c9482a7028c063867b02a60ccc23486ed00ee017c58941e5818e04540f2448f818e07964358c9482a711a408a8cc902830f5c08a807700be345c0a080aa822b0054051867902a6019c9008269022a111c0f2848f23c2182435e8be708aa100c07180c9118e17fc46146bda47a005405186790cf6108c16f86bd110a300a247c1e5088e09a41da8451080643b490690e08807246c69641e5888e112c227844919660fe448d8d1c822b04540f2816317d6445c57f831283cb04540a982692402019c00a80770146017c33c867b0662079488b8333066e0ce4154848f0c121aa4569825f01561b5c3de86eb0806038c41380c895a731748848c1e891f01dc02f84070da6097c05586d70f7a1bac201845f15a5100e02f8c6d21ca30ba0f2c331022a054c134920100ce005403b80a300be100c30491db01561b5c3de86eb0a4a123c0f285028a4b340c5f380e321da149406441e58cf219ec0f245038cf233046588cb90d22038c46380c88807140c20184070da623143738422918b340c22f8cfe8dcf19e433d82df0d222c2a369c4031a7a117c69544079972117c65a440388c611b468f41e585be2c2c44286910192038c69e4115822a058c0b08beb222e309a08ac1e502a6028c134867b066e0aa489591170602045490088c50805079608a815304d2019c00a80770146017c33c81e523b602ac36b87bd0dd6101c925848f17ce341c67f909b180614963698d00891f09a49008067002a028c33c867b0846496c48d848f05be2c2444285d518063472247c05f24a9108e33c867b1a4a32f46a3909b05be123c698440780ee017c08a815304d207948ed80ab0daa1f343b69201002a19e437385250845079608a81532402005403b80a300be0f5c0f2910701561b543e6876d080e32c45f3876712363402203c6d70f7a1d8436a87cd0dea054c00a80770146017c48d83b9080e004c5984525822a054c134920100ce005409e80a30cf219ec29280df0192221446386912439149636c87a70f0e147c0a99201002a19e433d8c370d222c2c29282df0a863172373c11503cb49640a9411582a609a490080a30cf6045488b833722562fac15481e50dce23143544ad39856439463448c580ee017c657825f01561b5c3de86eb184a47bc0928c608dcf11b4677440598a2061a0f2c11502a6028c134867b066e0aa488b8beb00ee017c1eb81490d52486c0f28467080a097c05586d70f7a1d8437586e68ecf0dbc20646e78772004c1b7811b185910160a9912b21fd052631a862b076a11bc26d4115829204540b1831308d633fa08ac14902a6480408a9107002a01dc02f867901561b543e6876d080a108e6588cff17ce426c2118d00880b054c9008115220e01dc02f80ab0db21e9c3c38149002a19e433d84050a4e1b9c16f8749961217ac58546e7997a11ac65a4149829208460b18161184d05260a99201022a441c00a807700be02ac90d86d50f9a1db40a48d0717ce119c680836f190505260a99201022a441c03b805f01561b643d387490dae1ef43b086d50f9a1c6437a921b016a09a403380150dce0b7c0a48013002244d41088597044e48aa373d201197a119c203c6d70f7a1d849009253196d04560a99201002a01dc02f846f08da0c4c08a8cff196a0b7c12e80ab0daa1f3437a81468627058c0b28d06822b01dc02f831301560454203825d19d5101e0a99201022a32ba107c4730cfa05ec2a18559041d0c4e08a846907ae0504675411588d211bc05a815304d2480403b805f06260454055906b18c6097462e431388e6054c900801500ee017c33e817b0ab20454055820f0a86341c12e8cbc841f19e433d8b0317262e441078313196104560a9826918b21b5c3de87610daa1f3437a8cf7226a04546804153814618dc315867b223a054a201c60917cd05e6051826b0cf60ccc1a2911718c1054e00a867902f2054c223920d2382101c60d415382a605e4681807700be100c6838bf108c205649068c1701561b5c3de8c270dd6453a201c15302f2340c071801500ee028c02f867902ca100c9068c1717ce02ac36a87cd0dea1db42038cff00d2426c68086d30192099c658876708191b4e33c808122da230a203cbe718523262201c15302f2340c64c80150cf218cc315845f08c633fc2df8bf917cd05e60a98015014619e431b862b02c605e422384070a6a483429b84030d7a426c16391bd0e761b4c8c082ab15a51b4e33c8d3d24b6350c82c86e718de31d43e591708d7b19e422380a30a6a00548708d1f0106106482b84871a22348c1ef89c6880719e422380a30a6a) (q (ReplayFast.packedGroup 6 0x55401880e701e208940bc83f72136465c64e8c2b181601e41558121227905e622380150a42017c0bc807901561b5c3de86eb0a4a175464f8c2d0d4a3032292c05f187230543528ca882f3111c06380bb00be05e46488c1f00f60aac055913f1809108e06a8447018e02ec00a852100be19e433d8c4b18ae426c8d68c4d23fe4844110807b187a2fa411380ab007e10948b0808c8393031c06080bb0816005429080a30cf219ec2118155006203c4112921f039207e42cb921508ce14941eb80d5088e031c05d805f022a05e46168c0d00f200f409090f2839319ec06380bb0cf2028c0aa8031044a03c407380150a4218dc31582c7242a119c0e4852582ce30e461685d5183d072690f80d5088e0054290805f0bf6149403c80ab0dae1ef437581c900be166461c8c150d4b0aac8c645fb876a18ac31985bf01aa111c06380bb00be045469a8c9f02f230b460681a900f20aac090913b15b9149666085991921108e06a8447002a148402f8c5704ca108c9009133235a119c0a480ab0dae1ef43b092408847005462b8521187e14948d684670845149600a87468847005462b8c3f0b320ed431586330b7e099406a844700be0524629869111b6103605586d70f7a1d84898440b84da0504304440384c23242170c0150146035487b8c4e842b1d7435f4153802a028c33c867b188e32c403f815283cb005405186790cf6312c0a98cb482f3005405186790cf6313465b8153a29605520a4c16702d630ca08ac05f00f61ad467b4015814619e400a81150196034c06a814902a62fd462f8cd900fa43ec8dd81790d52102c668845f081a32b42ea806d05c22d220bcc27908c644442fd41538292045406981788293045406a80d3002a054c10a81491a6e1bb466f414980ee005408a80a5042a054c2018be701aa028c0a4826900ce149446280cd03ca43b468087670ede1ef43b0836f00be01b41dc4403842a0b7c0518015022a033406a815303ca032c0a4867b0cf22214877845f08c2474a0a4c2150146005408a80cd01aa054c0f2814917ee2f9c87d8d010baa100c10a815317ce028c00a8115019a03540f28bf721f634042ea867900da2d241f58d0a880732645f386790c6618ac2df8cff0b322e620a4c2150416028c00a8115019a03540a981e501a619e433d82df161205241da909b08061b9c2ea842320b231aa201c149042a0b7c20145038f6e123e3ac8757067d100e0518015022a033406a815303ca19e433d806d15e20fac6a541498cf619e400a821505be054c319862b0b7e2c1c0a98679002a19ec5848b0b0bf232a431b862b03d2052210ac0a3002a045406680d502a60794069821517ea34dc6648ce7195a01f466f8c010d22123c6688115002a19e403682e1169908560518015022a033406a815303ca034c6978c23042a019c9008269197a47e42814215822a03345f780d301aa34bc0a98b17014600540f280cb0cf208542018cfd00d2320434888c70192099c08a80150cf201b45a683eb197d100e33c86330c560ed42cc85bf11822e6c3488c80842b028c00a8115019a03540a981e50c6618ac22f85bf18b6166433c8bfc83cb19e4319862b0cf633646818d3d19360b7c3738b09161634e42ea85f91a5a2c1c84d8467080616fa0a9c11501aa028c0a98463241a085466482df03ca334408a80150cf219ec0368af105c30fac67141e582a6118c90683b5022a034c06a8d3723a5054e08a80d5019a032c00a80a30cf219ec66c8d0317f6326c13682df00fa220c064814188de475208ac11502a61af40f28153022a050435e4149858e2aa20a0c153088e492c08a8cc9028233641708153002a1a0433c86370c5619f436a814908a6337c82c8361058e1cec35246d582a6050408a845108ae335468a8cde85c3054c08a82e10d7b451c67342e182a60b8435e919708a6491465e46bda3c6321a170c44718c9085666c8cad04e642ea0e4d1851951054e0a08115002a028c33c867b19b2054c10a8ce7039232542058cd10292117c2068cad0baa2c245cf82e10402338c66283eb169201bc49f91a115222e7455d82a0881b09c485d440b8392325467386810cf218cc315867f0cf60ed42cc85bf17322c1c100840b041617541068cd5147a43ec129440b995a09c463e421582a607961808141022a33642f384631a09054e08a801500ee017c664816303ca339c13280ab0daa1b5c3e687bd0dea1c643b686eb02a6052410a920122fe32b210accc902c6488464a4153822a33240b1807700be0794673826501561b5c3de87610282005410a920102a508566738cd9091e118410a41e5822a050466c84632496050408a8cd908c633240b1801500ee017c68b80ab0daa1f3437a8c652406051a0a9ccad02a60f6466e4141822a050422584490291078616f82ab1551052633c91448283050408a814903c207248938cd10d7a01dc09e805f192a079487880aa83cb1b543e6876d03ca32b4138886a83cb19e484d8cd5002a01dc2ea840d08160dac23c8ccd19c60fa45a441e1822a052400a807700be332467381e502c609940408c010156325436b87bd0dd648820a4c141022a33442368c3a8283045400a86790c6618ac1da81410292072489385bf17f232520a4c115028200540a4920103c9052608a8141029201dc02f8c1703c202ac0b18cc883c3) (ReplayFast.packedGroup 6 0x1dde3a687768f031e243d4449d8f4e12723bcc7a70f0d1c063d387808d631e9c38046a78f9a1a9a30fc7b90c3d159e3c68566893b1de424e40178d62005a357c6af002d1aae35580168d4f1a9c00b46a38d46005a48dc0ef00c243d2483c05520f5236e03391de918f195486648c581024292461c081214d19de32086769183190483a488780aa4272442c0e120e110560418414813f01f404f409b80fa026a2c8c6430b2107de03381f6882f020c20b441b8106106a0ffc06703fd07ee03381fa83f3019c0fc41fd80ce07f2112c08104490876040821c843f020410f422181020882441c08120a9088e040822285e319ec178466f8c8219ba263c645098d143e33c850e8a2319e4288450d8cf214321e5c0690795026603e8098812f01f404b409d80fa02722c7c6430b1d165632185948b27190c2c944cb8c8a132a262c6450989132632284c88ce3190433846758c8219d2339c6410ce50bde33d82f685e719ec17942ef8cf60bba440c07f2089053e03f814e829b01fc0a6487d87ee1ab20e6c081039921ae00a91888edb019c81e4761802a2f623a5c01517a91d2600a8bd08e8f00545e6473b802a2f02393c015177d1c7600a8bbc8e3300545dc470d802a2ed2384c01517651be600a8bde8deb177c34746ed88761242375c7310dcf1ed439346e58bc6093a36cc69f05fa122a36bc1630daa31440c046d582c6018c15591ee8da714d425385108d7b1c7437c46b581c212421b1c7890e950d6e1b1868706b51ab60a0826b0cf6439c31b862b0586050433d826b068a252419946a581d2047c08945fb81b60a1a2a1c2c9050d149601983b088e301fc0ba8418839b19ec85941c9802a2f220a0ca2d028248040e481cd04ee181c2d38c54839307940e4814101be09a4143801506aa2f22205c2690b4e181a0e4c1c903c90fe60d581da8627112422a8d3c839314840e481e1802a2f4a0e4c14103920782107c3c509ad078690080150cf219ec5f081e1178507260e4814104d246aa0e4c141240244cc3158635062611c46808cb11a0e141c0e48be70baa102c26841c99a0e114c631920120ca0fe468181c919fe083c2a18065015702ac36c87a70f0e148a238c01517a611c40a091d307f311b41fc4521802a2f2a211c6d9015505060a081e5802a2f1a0a0c141029300545dd4141802a2f2c00a8bd30846305c0a086370c560b1c0f28171029247fc9088077002a19e45e08bb917c22ef45df8bb300c60aac22a8045019e264c8b184011315052621186370c560b1c0a441e58c6e18ac1638423002a19e45e08bb917c2417c5ed82ab03c911c600a8be124462f6a211cc7702810cc600a82ab1771084600a8be083c30b7c87e4149802a2f0c16f8330828300545dd8015179601dc0a0867b029202041338225004e0884113921123fe058c108841d002a07845e9441d81c6117c06441e1802a2f8422a8bc100c60782108c1410292484404091ff04ce19ec1108227044a009c03b816321c2454c00a8bd303c2084420cc0e306cf118406442118c5618cc2df80150cf22f045f08bd120be0d9c5ed414182920504133860883c300545e08bd5177e2ecc1308045084a03440aad20b011905260aa8149042207320a4c1e1188e1ab40a441e18d5a0c4a0aac01503c2073417081551795102e1da8679189227da0aac6370c560b1c0aa867b05be102c64f8c2d1a6a018c0d480ef05562acc55785f90e1a07b2205c2df0c6e18ac16383308807260418589988663005433d8bc117722bd45f041e58d222b520f0c0151776419413686370c560b1c33c867d0cfe0b840f2806908da18342d281e1180614d403e84410ab6342c33c867b05be21a44478885111222041858401241e21f20f0c6370c560b1c00a86790cf62f045dc8bcb20be0782170c0151785079631586350d5a136a0e6d225120d072668180d718c505e600a8bbd01ae2f520aac15504ba096c64c4155880632c20a9c26d050d028e3d386e4802b028c87b815302aa028c33d8275066e0adc00a8c4482ab108c0aa914902a7054c05190f702ab00546214153802a1484051805f0cf219ec2058179188e309c5f3807f02aa46dc01980f1181204840a9807904be1754680909b083a33fc223845d08ce0b846818d0707ae05a4879415382f2054c1338cb082f3102c05186790cfe05e40e6920104d243dc0f281c908e6020c20c841d246e43ba0e6c179002a028c33c867b06620734041909b083a312c0198154839300549134179839205e4063840b24020794211c0a321ed101e03c913883cb005429080a3189e315c87691ac82f300540e481e50292031c05d840b0a42028c33c867b182e4854369842302aa00c407380f1044a101c2ea8179213643b468f417982f20b8422f8d1c8847313c22f8c4a83cb031c05d80150a42028c33c867b08c2490c2338c4f1a5a05542ea8031044a32e20e6c40b014643dc00a852118ae30fc3a391ac8393111c06380c10176102c051805f0cf219ec06a81c903ca05242929201243e108c0aa803101ce03c40fc847107ee426c8cb8c2b181601e409080ab23be1b5c15481cc88e3480400a84730a4211c42d58cbf1a9617546994525839207940a4840b182e14920f2c0c7018202ec00a85210146495c601846703ca175468e452581aa111c06380bb0146017c33c867b0846))))) (q (q (q (ReplayFast.packedGroup 6 0x83e32d820e9a97193442781c31a8f0a348bb4d458622412a6a1c7c11a7f43148e1480d904a20e4408880d0c9a070c8ba91c29a7b02e405b8083066e0502412c2cf104a00ac00d8d398212314a414c08300fe34e2412c083104a145428c8827180220a269cc4a10a2134de00d802d03a934d6143824c9a67306412a47418f321d02698c2531a5f02e405682869a5b15a431f4d2b803634a601681da9a4b15842bc46bb8c9a1aea691d0af0fad1aee15786670d761f2268fc4950881347625385109a3700ec03891f50f4d345e32b86729a2b02e405682849a23195c34e86729a1709bc0d981f89a0709a46814d07893e131426a84d708d62f62682c1b9037618fa681c1ab03f11a8e03181a50d452f661b88bd89a0303547ae4cff8252046267ec17305da053267dc64f0d2933ce06f816f019133be1aa828299d7037c673c1710191338e133828499bf117c2484cdd9f5e099c7e54cd99f66099c7ed47d18fa21efa66ad0510cc90df625484cf06fa18fa2bec5610af9109621284211c4533463088ccd8d721f1a10ac2150771332671581291c21331632b82d10ce5330603484d8997f01540864cbd82c203bc0a14cbb81aa11246564b4d80962d3265cc01f003a0a7a65bc08104e2032265ac27503ed32ce07480ef1c2532c61358334995f1d4419e4cad80c24432654c0590b16076a55dc0e90def058455d86f70285329602c80369947069c11491ca994315bc32e863e993f02d40598608993b164c2ef85e1013d31ae2328c6a9937056c8a18118865b05cc176827106590a262ec830104160bba141c28901660a0a64cd0ab0ea5325e10685eb1f55325618f829505dd324618890ca991f09ac19b4c8b88de41a2644c5f10c21321e2af8578990b1e243c74c838d3a1a3a088c0f10299042e088801d021532062f5869498fb1a6c3ce4c758b8e1e72638c4c50c72163a637c4a10e7131b6138833498d70de41e54c698aee1e4c3d143b38bc60ea61d480210765318e029843706e60eaa630c4a1099108b603a80790459317e25084c698bb128462dc3a1099131661cd84ca98af1a7c2a94c55851a0c2c1574c53893e131a628c3a10b25313e39f90ab238d313632f82c08bb717ac2ed4c4b87021312624c65f09a9311e2b68036988b09c41994c438f82199a37ac6430de9310625084c4987f15b42b58036987b12842864c3b894e143a61cc2fb0d1d30de8f6833c98670e6c2624c2f80f601e42ee4c2d8f861e8a615c7c30ccd17762b085dc985309c417691be984f01f406c80c8984b00740ea4c2380a6026260fc47715f60dcc2224c1d80aa076a60dcc1d02c2306a60ecc1d1d7605a478b4c1d82ce058c0b58ebe979303845e44c1b82ca058c775436782e203841b347cb80c21f2c844811a9833190c0ed4c1780820f4c1dd8215842a01c260acc0d1f9e0f7c7e34c0d87a60f647e545318a62302e253850c9813178c2214c058a1222025ddc0891776060a601c1670556044a600c4a70a5214325ffc0f117fb05b40a64bfb81a2011c216808c95eb1b2c8b28af497f30a145fbc0c7092116c607182848b5b16b42d8863e97eb15cc31f4bf181be065a5f7c0c3032d0dee1be837b0c7d2fb61358bda97d709ac1a28bda97d3117c1e54be1893e13125efc26b01be0d2c1404bdb81c60a1a5ecc3e907952f561a7868e97a709b414246d58e36450436a4bd181c612425e6c34b179709ac5d24bc98a9a06721a6c34d0d1d2f1e1a2826b050d2f0e19180c8978309ac0bb8418977f127c39c4bbd8306022c5ddc6cb0df92ee637186cc976b0ebc2ef844097671afc5118b08973b0eb401a81da97370a84862875106752e660d881da8497092c124868e972700d41d645418a82060c628918697231d648894b4d897a040a5a4d18722420512051c0a30d5d2cc608e8196962f009c0ea4b138c3e1caa585c36907752c260b0825181de461a126c2510d1a0932583c27906652c0e1b883e9075d2bfe2c583ae95eb0224003821295d7162c0eb4ad586e20eba569c6cd157745048c3437786ee0dd431f4ab384f20cd2554c70b210e046a48dc12512352a4632f82c6858b450408d42bd857a18c41624a3d81de046a0aac07502a9180613186009293033c8b1493f80d2420a08ac4510229134e26984d48fa70de484247cf80f247a23e6c0d515d51d9e03d87668a4f116c293431984c20c623e5c45322991f1603a91f68f7b01a486747b98c8242423dac055212d1a960ad86a4883b01a420e47ab82b648ca3d4c44b22691e9e03a92288f4b01540ea479f8cf241fa038c05f00e1050e03b8142811b01d4046409180ea0242109c0790425051603b8144877701941dd408980ea0222204c07b08110ee603283b8877f01941df43bd80ca0ef20a3c077028d07b603181ec8237018408d411780c2045a08cc0610231044e0308112811701d4045408f80ea023a10bc079042d1e7632090788f371f143cd47698f8a1da239bc7c50e6d1c463e287108f271f143c947238f9e1c8a355c7bd0d551dfe3de877e8dc71ef437145678f96159a3acc7cb19151a8e3e586a28eaf1d643ab47438eb21d0a399c7590e651ca63ac87288e2b1d6438a47998f6a1e923cac7b50f391dae3da876a8f1b1ed43ca461f8fa6187a3c5c7d30f3d1e263e987988e9b1d343d547878e9a1e2a3c2c74d0f09) (ReplayFast.packedGroup 6 0xe848c2913b0b913ade0128019021d3ad61148dc49c1700a400c86450c860eba6bac439092121c6012801910e135ce05f80af050921c6322810c90af0304033802915fa1ab2410c821238d185e0148019075e177c1d5449990ae21c4705912711960f3406080af116e138c6ba84991bf60f3c8ca449980ce382c89388cb116e138c6ba8dc11b1a01a41c086690f821efc3bd90470982126430b84d7119a197c6b986969aeb382c89388cb116e138c43883cd018202bc1eb8d7522e60304057806715fe45ba6bac3d307ae0f3406080af092a4082438ce0b224e232c1e680c1015e01a44388d75116e138c700901907ba4602754c3cd0ba135d65f088719c162524438885708e6449c4658069004e22dc2718ea91cc521c64a480c1015e0f3424a8d7490af382c89388cb226a215c466865f167221c4755c7c1218a42c26bac06900ce009c7cb8d751bfd3aa67008d759ada45fc1008d749cc701a40338f99229e3e5a6bacf7107c23dba6b6d02b07c240b24a4c94900d235ac6b68ea707c23aa23facc530fe614a428a87f49adb01a44a48eab22d201a46b58e631d5204a42a68d5b826a1f8a4a4c94907b23adc4a483cd1ab643c41e983d71ada3a926b9c2ab10e135b66b690f31cf535b603382011d11356e4a483d907ae3ad4757854d1cca39cc09a81250fc525266b28d731ab6449c32b869b1ae219bc1ea83d1234235bc4a48d689ab7382c6b98d5b1ada0f3487891109adb465c09a4d5b9aca35c41ea83d11ade35d46b491a112921fdc27788ca92930f3402e8029003214a4629919720ae2bfc1d58d5d1ada357c20f843b22b601ec2288d4d1292356a8d0c0671ac202fc05782611ace484c6b1519b8c3e1efa8cbc54d222335c41ea8d6e8ec71d8c8aa908722b2002c8c34e0b8a6e444423e83cd018202bc0348e0b092a37fa8cac4951c0d382e88883cd018202bc24a8e0aa32715a42c84949808a25228c4c6390c5a135a705c47d224e030405f80671b7e381c274918911ae16643058e0aa32317442e785690b25463603b8948a2f3157c2bb516f892a3ddc7ce5111a2220f641e9917922de11f41e680c1015e019c01384951f3a40848bf8f7784023dda8bfc58b18394446893918d22fe13a426e88d7117a44d443088dd0c8e197c43b90b122221caa8bfc47d079a45fa8c6c47d079a449c8bf918989d2137445e91858cb644d28bfc0c1015e01a48c0517988fa45e48bf5181892a40a28bfc3cd018202bc0348495205545e61ec847d079a03040579173892a40da8b7c47d079a0304057916f092a3ac28b8d0c5054d45be23e83cd018202bc034916f092a3a9a8b7c47d079a0f4c8788ea522de449c2e8516f80ce3a242c5916d840239ea7fbcfff07b23fda7f6cff107a63fb28b4c3cd21e12bfe014801915fd43de87a90f6a1e7162c8794e6f80d23b140908e6ea2c719243495161860a4322887c161221d456e05e8025029d454e05f80bd06820cd28a8c72d0f812ee60458bb9020519c632c82cb0ce13bae77581da97370a345cd4c1786d2305a8a7c06900ce0f541f08dbca29b01a426b4b1396260a828a5c2011bb54526643914790d20a82899c0c1017a01a4899514586020b1a8a1c12f1ce944fe6c081231ac544ee32b91349afb019c89d8d7d025e396a89dc0670252048c6b0513580d222ee24f84d690df22ec0f4886ea267135c2538534a2572f6c7ef50ffa1fe1faa2dec6090b79449e66080c1017a01a429a8657094e135a88fcda1223b37a40938d829cdb39b488e8d65023e360a88ecda11cdb39b4092812b1cbd39b673681211d852aa655481eca227009400c810c987319ec61c5111a08e44362f88692a2170c2c85c91098676441e3ab87daa1ff07a43fe50fd817e02bc14350fb85f20d8283dd07b0fc543de0338f7ea1eb08047a945bb80d2019c2b485baa1e7006401381daa1e3030405784949a671a2c69950ed8d8a1d8c1eb83b9001201c2875c6390c7a06f2873c29521cb0bec17850e18eb61dba840d0810795433e23683ca8a13142486850cb836e07da51ec161147942ee1a3835105dd42ce06c8096a15f12a41bf863ea14f03cc00f8108a14b02bc056837300ae00da84ec25b03d9425e0b3811a882310442984b4982c203bc08f8b48a1230e9c02a8592a11f30dc33450858f161caa64ac2f91929420e4bb88f301fe279a83fc193026941ee40580ff104541e603381f9005a032283ac7c10f2215da838c67b05f21a3a835c49f20bf197c31f50598d3e423a82ac6590b9a19ba828c5610aed3ebe2b48faea08b197c2684c698bd6158463485d6873f17a42b285d6871f0e3c1cf80368a4b0074292503d86160cf27e3c053013d3ece3c987b08ce31a74338480d901a205a76dc39b07e12ed676d8f7f05563ee221fc08300fa00bc00d8bb5087d3ebe2e1858e902300b40fb480d901a20427d5c19306c920364068806992f121c2ad4825a08e1a52406c835017602e405b8081066e20fc3048311192d10ae69e88251072203421588069d7f0a8c410c7330f92199a215c8111d7e3eac2f1864d105a208441a86650ac21f043e387910d7215dc21586129f570bf403e801b010200b40ed82549d7f3afc1ab82fd1e2f190c775c5e10d1d3afe17e8ebb80fa0204129824d0bc234aa6a5c57910d31e34398480d904a20e44068d4b10d1)) (q (ReplayFast.packedGroup 6 0x3e7457f8f768097122c07e804b034201721accc5f0a690686048804b07aa06843718359106e1a6c2ad80bf20da37621acc04b0916048c07e84e318a61fcc45f813520fe2ce40bd8893091e1f220d0c48b009603f47e686a700bb314c89388b709ba138c465404b891603a404880fd079a0d643068da3026a056c02e844b076e114470387fd230e38148c286e915761fcc3658dfb0706012c3f881a1086a355202ec359091603f430681351b46019c6e086e30122017415482ab1be61a9424580fd026a381c23e87f71a26156a352cbeb1bb501763ee815b00ce370407483cd017e02bc02e86a50dd22c5c89e80d7019e381c6aa8ddb0dda37ec1b4804b05ce373411a8284962f019c6e082611bb6379c6f9460d8dc602fc8368dda86b3024424583cd017a02bc08e811f1b460d646fd83cf1c0e1834353819e8c1b03f487884cb0c19185e317863d058d0d661e6848b01fa1b8c08f8da317ae1d8458b835906a2185c3474b178916047408f8da3129302f405781968c2f314c30b46e389161b8c4a48121024637a24a4c0911b060f6477346e392922c5c04886e31b7237a2569c15b230d1b8e1e680c1015e1254371841f09162c5c1e686ed1aa2010c6c180e90d4e36840ad8ad303411b8e24580fd079a00a400c86e28ddb030405786ec962f02441eb806900ce2c5c7f68f8b1ff608048798f68962f02441e981c9079a030405f80af00ce2c5c6768f8904023d9c7dd828517b6090c82c8494962f07241e68b17179e43cc87b4bcf9aea382c06080bf015e2f6c24a905905092c5e0348ff68a9f056c2a1c0e9230d0bae0b4918681230244034854f05d60f342a186a721e1153e175809100d20c742a78fd300d2019c7c0820121e63d6255dc029003210c482b8c5f07551b8e62983aa8a9f0bac04880690a9e45a4353c54d198118360c9907a8a9f153c1f083df202d153e80c83dd20510c761aa90fc85d702442458069063a3ce479982eb1ae6091c0348c670e922f52175c06900ce3cac01e8e3f019a153c3668089044e0bac1008f208a9f01a476280e900ce3cac07e8e6f007a0f3437191410402040c6018f2109623cf47a48aff17d63d041ee8f44863b0244245812b1ab50bae00c8b16812301a42458de501223802173c07903521a9a0d0c0cf011502460348d89079a048c7f584b1097a37d47e8861700d22f3c3a480910d1e0d640d0854f198102460348d8901d2019c6de80c1017e02f401283511f2e461c37486ef22ca0d8c35980911b2e053417382dd05d637bc6e5826105560c740d4821703da17e42cb860d1c0502460348d8901d2461c37486cb005200641d5841f015e02446a98097048a3752048c0431576024416e822705fd3fbe89388ca9fd703f462988229fa301a46c48fcd8246356e07e8d5a916f22dc27488bc9f37010c08142e7817a00941734f9780d2362405e802502ce05846f78d9705cf0b9c0a64bb98086033c5dc4f718c7213227b7cccd0c1d136e32d84da9cc715a42c74e098a461e1c3784bd5a1fa0d5e1ab8bd49bcf0d1487e4de38be2166a6dcc3d907a2378a245c48b1adb147c6604d21a18e0a8a689c0bf017a1a7c19a4c0d8d3e1a3c1a88556929301a46f385438a860f641eb8ff88a873fcc1f08ff08933126470683d51c1112661ec83d7206d122e05f8949093236e42a5854307ae0f64606848b1ff241b42ad448b879a0f4c1ec87a50a9600540128019091635d43478d131a4204e40844d21817e453a245c7a5018202fc0578fef17b6122c2484c0d9b72150c6068db90a860f647f089491b72150c1ec8067004e3e0c8bf82011ebd344e2a6911f1ff9343e0e782a7182b21a42bf47a59c16344a2a1c949093236e42a58069004e150c6b68e630f4a0f7c1f0901722fe08047b747a580d2456c7f9454380d2150c8168db900d2150c24c89491a42019c7cc8ff30a96005405f80271a1e08047b887a5183a30542f0914f0d1d343e0348543129236e40338f99004e45fc1008f708a8712644a48db91f9a15341e6806907be150c7fb8feb0272444c7cb80c1015e12422a1cdb907be12644a4854b002a0f340348d0f2036349c2a18d750d1e3e6c8a9900a9f3701a477880671f360aac4074d75818202bc6ba454380d2009400c8fd3021202fc05785429a0f197c6834d0f9b720f7c24c854b002a0f3406080bf015e01a42488fd11a1e30545ed848b869e122c1424fd1815e0f340608491093225246dc854b004e382c8bf8439002a1a3c03480671fa20d3c7e74fd180d2019c87e8fcf9f0208047ac4fcd8a9601a47fa911f0aad152e05f80690d3e44ac7e6854b17b63f427e6c06921fa3f341f08fcea2571a7c05f83d707b240d42a590fd1fb540d689590349b7312644a480691b72379c8b9915b0d3e43f46ea51739bce45cc8ad869f21fa376a8b9cde707aa456c34f90fd1bb145be3e88b38a2b7156c88fc1331d6f009400c81089bcf01a46f28de907aa379a6dcc499198201a4033854b0a9a3adc6f28db91bd204e488f8d17100620043248b3909c61efc3f99047230a1a4c2cc87fc9d6f0f3406080af1d6e1242888c52920ad3ade4a48eb72221453e1a78bdaa223009400c8be1021d3ade24c8cc108720f347058eb7222202fc05782871bb9444642b9061069e377242bc85703c940ae8ba90b09d6f25241e68eb71f2f) (q (ReplayFast.packedGroup 6 0x499617882f301024982931c07f01020bca930c29b053a00da65dc07b197543ce8798442a4bf099c10f525b851649663248ebea4af17ac8b152558bd613bc1ac4f6f8c8619ec14d856d0c7d33ee7b790be851315942fc828919f5494e2e08674a4a3442434a524d83860a82925ccd116713fce2ef8ff2a2ef06fc8bb524983620752923c1c323354916500851913d5490e2ef8592a48319ec01b829b0dd948fe34e9070a46b073c3249234a47b280428d89dca4770e84262523986e6106a7cbc49f1f2d48de1d08be0a46b2ce4919d0530f82186c396522b8c32451a914c3010d6d489e28989f6a43319ec90c52258cba15c431f4ba3972e144c5d152239406144c4fc52218c1a0bba90fd09305e209c410f521d92ea144c4b9521b936a144c4db5219852a35d290ac4a1098a317c909c3732423015c1d6520f81fa42c2906c38101fa46ec2be520b93be146c5015203a3f242c229cc30b2402151429c833d220e42e2900c30b2086430c3df853d208e42e28ffc9fd0a36276a8fcc0fd18bd47de28d89b0a3eb281428d89e0a3e725d428d896e96ff12845bdc05900aa13225b0cb7b0a2e2d825b2cb7f0a2e2d928f7c6410cf60a5432c863ea3d3070c11551e393c6144c4f246b78d6e199217bc29505ed47861858b9a99ab335482851df83962e6a8edc5150a3227c25b6c5150a3a2db28ecc059075d47562fc864f0d25310e14687bb1885474e32c82cb057d470628c898ca37f157c3259052a37b0a34329861e988f16542c883a5188d46ee43482a6a37344248125045894e4112696c65f1a5946de07f88e8a23f447c82144d18cb60f1426851ad8c96199204fc051013d46ae0c98556a343073c8cdc28d0541465e2b285f90bad465617c8295063e0bc28c0c04b10d945d68ba89d50a3627928bac51d0a3227628b9c051013145a643482a4a2b711742a94fed86163fb28a9c1cb190d454622e8416a29f19ec14a8ca0a2570de4232841695932b241858b7ea23f0a348a851198ad2443632d863ea1ef3e0433350f395f6117422250f1818a0cd2615c73f0c9230aa876c2fd19051e8e3d1879320a1433e078810897ff2ffc2ab50c7809622aa454c04b115122460258890a1870c2c79550afa322165284ec267044941d623e860ea0d703fc15150358c821a6c347502d895200da3c5c78b0f594096328830b0d290dfe1bf8afaa0371a7c79c500b8cb616fa02ec5650c9601727fec46904e63ff20ddc1bb035a16427fec225006a2bea5acc64b16b20e7a7fccfbb1d8b3b143eb4ff7895600da7fad0b50d293fce1cc8fae9fe3038424a4fed8e5e42c27f5d0af15f5398e2e08e629fa31e847e6c7af0c1d3eee327910c9f3715846334f978cae13425c5c5f117153e2e39582a09f1303fc47d4f81a2e21f027bbc037053a3da6255863e9ecf0c048b74f4981fe239a7a2c4ab01f53d0601081da9e7b05b41b04c838c82320a5c6c5e917191f463e886669e73121c2a94f33a08e39ba755ceab20853cae61b90429e430e94777c1d30b253b163e18b389bcf19441858de69cdf17c467d4c9b80c2326a71fc0ff11e1214602588509c17099c143481f8096207a44ec04b1139380e0d9826f0449379e0f4848a9bcb06b40ed4de38be235126e5c6490c9a296a5eac85717a932463288c909777033c5dd454182be1502303c0d30c0d010e06780429a671a246994db98c9e378a6cbc0d521d91f2e0b487ca822b035408a4bcf81be2f3a6c4c0eb1f350b9e03182e69aeb19148354cdf81c6337a679c26b19e51bde07786f68f9f09743e7476788a21d9a293c16b0a4d1f1601d87c497af06d45eb47dd80b21f72302c2690c0916de0ba85b69ae709b48364d6d861642e2559c1771565356e06e8098979305c45e447a7819a1e9a3cfc0150f3d14260ba85089aa71a6c68b4d51859e3442602c1751809220e13788829a7b19ec69e4d138b8219ba678c1ab03ed33b614a82be98cf072c2bc4c2d84d207f2606c7910e1d300e018801d03b52f5e15a81fa979f0d540ce4b5d835607ea5accc2d0ccd2d5e05483bc962f184c666866895ff18f41614abba20201c248dc0dd0139232e0bb8534918b06a484e48b780aa043a449c5150a3a275a3fbc7f716b217a45ae47f78be217ac5ab47f58afe1fc67d986108a1303e428447dd8462162c0d681d88f4b1284287415582ea0442068c0d1089e0552376c63f06ee1b8e2b8803686b319241ac46a7866e0cd417c90928d4b1694867460d83662312303c161024a33c448d46058b4e07f22dbc4670a1614d22a5c54b129e072c4af454b8386071c4bb44998cb616da247c605018e181a245c5f10d2a1f5c39b879b055a186c2ce43b780a6025a1c1c07701de058488c4199833241640cb40918c96157c83a866480bb466c332404b80960244245805d07b20f3438c83d71dea0f4c7778bcf1dc1017607e8d8d07aa362c02e8cc11b1a03f42a681351af204b43f14359a1861a4a021c04317790c7607e8c5283431adc334404b8342024402583d707b20d643718d6d0a96156c18e8fda86b30684245804b024203f41c181351ada1fd41e6809107b20f4c3d280150dc640946ba8c0d06b10e0e35381a086b302441eb83d9017e40d20d0c3cd018202bc24a848b009602441eb83d307b203f41e684992042068403484d9018202f41ac41a180ce) (ReplayFast.packedGroup 6 0x1f6287cc4ab09ad3f467e885d6a0fb41f487c53518d3619ba691c6511a4642e29a7c5e305054d3638f8770a6970dac02686aea22b05bc88a5349899e13346825347836e07ea9a2c5ab17b14d0e040826f01914d060b4811aa67f037422e84350132008420a533d8256049472e518ba3161d4299dc1251d9d3ebe1cd85e11f5d4ce63628070989f313c1725337851e496285ad0b5238d4cd66b6910725b94cce32b8896a38b0c0c8e253318f921d5c0bf833ea65f07ac2ce518b8e7a4712690d20f0991232604887fa8303034c0c088b1a31601c244dc13d2365208e411889b0cae23244548bbf0a3622ca44dc8230cb62324025889b114a2efc28d88b0913718bc32d8823265e13140258d2111924cc428d889aa6630e0402583a10122228a690c65f018202f46608c530a6a03f4620838107364cc41468d2123594cc60488872a65f030405e885f198214d4620838110a20e6c048885a9047232428c8822999b3334332532d80ce18ec31682c2a6570a4c18182ac9fdf030405f860a919323247f753298bc24c9e7b88592919b17c492548c9919a492c2f588c8a3c70b1c31e84d69b2f0e6c6204b438b662d0a2a7c44b1b2d047e08f854e8047006c01151dba3b6478a790c5e31e4131462ef8c5099bf0fac66f4b3b8bc22cea94ec6590d364a72992d09b028144f6030913c8ec701843b151438402450a689c6551a254c8e1ee804100e108560928d9707ae421c3d58013000a0852990c077221d4c7e13f827d01914c7602b83aa986f30dc332531b84da33aa64ccc9925b93a7674e8de902423b9a98cc25704aa09f41125317992a0c7c11883609e0f366478082011e0d4c561829250a62701f40418442a62301fc0418510a61f135c96f84d4a4df2e049374b23989218f46264b1f8c5e18c407d4b1d8ad60e542c74a5f963a2c7c28e8b22915f145428e88ae91430c1452f47f98256047c6c047ef8ff213a427687ee8ff31fe427788a0a61b197c26b5117a22e0502985c63b0c5a0b02984c51f0aad24261828908a40f05dc19944a5894212948684b3b8ada07442c841bb83760892571cae316752bd657a9206a60f0a549695305a28a1ada944c65f25113e7e7bd8e0d04023e7a7fac3051fea470a981c20d04554c062948c3a963b145428b8b1ca10b083496b90850bb14bfe14792f2a5fb0e8422252fb872a128c2644f698cb63da297cc07f0102424a977c08325dd4bde0bb82f0a5eb3e9472782291ebd4bce18282e4a5e30c0c52d422184ce088282fc4a720bd0876133821c984b00c461252ef86e600da20dc41b0ad60dcc2c952eda5da39cc6b881251cc94bb69768d8d02563b1a976c11f0242368a975c27104494ba62ea8212a5cf2bf40a0472f8e5e0a82282c73d0f76141417252e5a2663302971d2d3189a4b8613a81f8a5bf11ac1e54c558ca23152571cb1906062b8a96ec305067949ee93d8510a1eb43d47504abd8cba2e0431f4ab195622af296dc03d00e14b660e18202a5af070c8e152c982ee1362946c0b301620cca937c65f1ed12e0614b8b80a027019c05f92c897030a6401b4b4384ee07e2495c92b125213b45a1492b89ce137c4954aed9f6e404c16f8f1c957b2bb41888abc928749bc4a1928d17014b5632f84ab053218fa969c65f058543d687a8ee8923b0c0c48e50f5824237ca7bfcf7f21ea373a968c29f06ed2ac6185830515614b3e07980f50c7d4b3616682bea5970a3c1468aaa9a87350c59c52c9817a0ccc15e526da2e21eba8b1c665167249b252eca4d062229725e1cec522c52db61908bc296cb2db45b252c7803200a403483b107dd307e239817b0ab5103e2208c1f081e41f2962c5eb0616412a961c7d50f22414225cc4b919a94b0632d85b8a57f30541504a938ba23ffa542ca850a2e2a4a95ec0b301620cd295dc5610bad4ae628f8d6ca56f0c2c19d52b58bd6334485f4fcd8f223f32596c51516594ace31f84d706fa16845f452b1838e4a9a94dd29b045d4abe8838694a19b195434d90cc96d72dac28a851716c52dae5be851d16d5120e2448483019145a61c884c48afb073c8b4857ca45748ac2bc52ad8cb618fc371c56f0dc54aae1c884c88fa319243e85147a28e15f2954c6130a8e0cfa3d1c7a3253d310e3268c42904b20943d651b9861617ac8dc5221852a488467652a78fe23492589c28d162541ae146906aa54b072c514520d97c2483462952a382423b82950cd6d216a466a94fc5610bb14a660e59298a53b0b34339529b8e521e5a94cd19b10d2349294bc1cf252b451c69245038a06184a606cc0d04114a4e945833a9f673ecc30950b7a16e326664c82a2a523159432985e9251f07a42ce514983960a348a451e5a3ca1352946c4eb16894a2e35c8754a50718443d792830f594a26254863ea50f17ac925528587ee0e0421e52838f42411c14452818bd64092636d09318da0bc293fc7890f591a4e2f586510d2549f6253863ea4f7119c20b525f835a497a93cc2c9189949de0be833ea4eb17ac3075273803e00d41d54d2d8c8634b2937d26f128549c626f84e309ce24aa937c4e109ca2d4a245c651091549b63258aa29287250c49784dd1279347e03e8083015a02ec68f47ed80961fb2011c07f00464992935d26105dd2b76324864d0c962b7223dc47b08fa29da934c5650bd21762933c51314f1)))) (q (q (ReplayFast.packedGroup 6 0x155c23086fb0d8641c40aa84f70b06021c05982590116023c044803b000205646c8408f810a4bd46d383d91eb1022e44181d6810f209c12886450d3e1a3c82c817b019e314c19c853703121bfc8a086fd0d9644449bc81eb0046156c2ab84610df61b0c838815509ee160c26185110fc622c404391a30dad021e0678087083e022a043c0cf011e05ec1ad804b00ae0ce43f3810505920b3c1fd83ad26e215d40d1808687f7033c01a81f726e9023e047808912b6258401d84011b59021e7ad80870117022c01d8da6810f455403a808707fa27dc4d0820d07fe0fec1df8f5087fb10041fe88311426264c4bd85670d56193424d8b128fcf24bc47747e380ae05dc1a0813911de04243f387e3184a120c497cf5b11d6100447b48b18b2e05ec19c835b118622c436bc1d70b161b5c7c248c383fa07e415d81b69163033c9ba482784a2191482c869f0d1e05ec0678c53067214dc0c486ff22821bf4365911126f207ac011855b0aae118437d86c320e2055427b858300ae209c1a08dd091070e84248400180ea000401d87591b5611446d6482782720d6c084803111851a8e01881088b071a7c2ad80e30c8a41c42ab846101fa0e04248841f0742022c002858306ae04e447288e111e60a3c2f2cc150549160e90291870e3113de83880450116107c5e880450112089c03a882709ee3ad46ca8dd71baa220c077836f0d4636da27bc229044e06fc0428fcf11064bd41ec8fa284a3008c0f5937922220ce429b80cf03121bf4365912502f61a7c629855b0aae118426186450cfe1a3421c936b06c205dc12882dd063e0c8424885e509ee209c65e858301e2053c17684f91de23ad2413cee11b020f6476f44f78872118402b849105ba19fc89284c3019e191427b8c290b0632f47678d7b07b23b322f2c0570b1a2e7227bc6cb010a09342f283ad0b0e327c27b808912c2259401d85eb1b691796042824d072a1792376c02f0759094634f85570d1a19142ad84610cfe4dac1b083650986094227bc08509ee4bd2128c43908c2094424844f79b660f647b942b98a2e256a128c0b302ee0cdc15c84d680471914011801526f20dc40bd869f18a6156c2ab84612116416c02b80cf067214dc0c486fd0d9600ec045841f075a15a496781090c8a008c00a937906e205ec34f8c530ab6155c230908b0986416c02b80cf067214dc0c486fd0d9600ec045841f075a15a496780890a5201a4042807502724db427b86ed04a200da376d34903624bd227bc05f0672062437f877f0df6147c25884f309ee145c4fd44f7978645bc0ae82650a2e1d642f689f684a3145c413402382f6314c34f837100d20ce429b80cf03121bfc3bf91410aae147c02b84b109ee01fc016802b107e09443f384f302720b249b8842b1ece008a27bc69f02f6314c2ab855b26f214a4297905b06e211848458069067214dc06781890dfa1b2c37f91410986191427b86ed01ce03cc56987192566363a376c17b06e21184845806900ae033c01b86ed02b622c2376c37100d2015c01b905b08c2422c38c86ed269206c48538d7b02724db475a48b1a30e00140778089145a4d240d88d9304523642128cd8d1b32056c12844f780ae03c427b41eba6f20ce429b80cf03121bfc3bf91410d8605ec34f8c530ab6155c23084c300ae1914258936903d601a41b8908b20b614bc29484f11b1a056c8c380e701de22c403f84f7a48243420f5c0cf067214dc0c486ff0d864da49bc877f09624dec2ba81eb0cc2174490441eb819e0ce429b81890dfe1b0c9b4937922221dfc8aa86fb02f601d425884f71b1a3804702806106de11449bb83bb04b2165c9be892f218224340f581fd1b814dee06783390a6e062437f86c326d24de43bf817b18a64dec474937d82720b3c4e8537b91d203f409c82c9130a25b44e5864d0d3e14dc32284b10cca48243e08587218a41c48e3899aa6f30ce429b80cf03121bfc3bf86c302f61a7c2ad84b1079a0fb49b49208a6ef36347008e0502b611443ac520989e23832888c69f02f6155c888855a9e1f4b3c0844c1d8362307236bc0cf1f8a3b8c36b8f0e9ba3033c44192091ba24dd67658f551dfe1b5c7a74dd1819e3f3c6e88d951b021b5c6db4fcfa6d208047e783d91f053ad60228eb501113f4e02b81088303056c09281809e1713e40a74ef1879a033c0428fd300de061c0ad8f0b0b0e3be41ec8ef09fa7021437e8ae1079a327c78585871fa60f648198fb70ece40ea785c057075a179401a8c1d0499160e1e6843908c2015c6ca8f0b06e2422c82d83ad2196161c2c186090b713c2e78583d91e1935de6bb8d99024a3af29b9c34326d54dc617c8109006e0b24215536f836e3c1a9b6c34f26d528b65168148a6d71a3c21c8bd0a6d300ec0384d778262049c6bb48b1819e366475e803b02b604944588186a6cf02c40628490a6cb1a7c2ad5361803a4d82172c29305c94d8e0ba814ca67b4cf43fc8d629c7301e403b8e38a6c300cc1d652d1806a00cc968440582b61014089535f93fe23d40be89baa6bb1a6c2ad535b8ad217042c85359836609bc0fb5357893e1352217c42f045d44268848e6ea4672704502817d11f5456e136913720d10ac60308063056114ae295915b0a1948ae9198615245548ce9198664a6ab18f431884d4864f4104262418b83160c9c1ad53538f2a) (ReplayFast.packedGroup 6 0x242448a4da19e7636840948ec295c72ac4571510da0862b6a72bc129025e04c472b510781a6460a7d9c2fb1f6538d676582291c6943865c08c4c929f237c4ac80ff129d10962128ea495eb2bd475684291c512bd621684211c4d1f7e843934a80e701cc12f85d508aa1f7c57a43f98c860fe27b3c0791ecd434637491650f9d429e0ad81189a37033468d503d809e043a1d8c0530c8619141d847758eea2b842044ff180ae043a1d8c37307613f566858d0304a93f3e16d8c4c9f1b004c1dc4f6b9ed63e341008dea9f670bd40b982ee831b06342aa4fa3831a155a485c8f513d203fc4bc49099212242a7c0cf8912fd2aae182830b15553dce07b814c916b127c88648af8bbe0e8498948ad915e22d428b88ac843b08746b64f7187362f827b3c25d22793d461148e7499330a3c64c4ef1850e3aea777c6431dcf178482c4d1f8bbe347c1cc93129d9b0a5497c4eb5810201fc14a82f49b8b37146a782291b4d375e040807f1bad3aa6040807f05f60bca6ebc2f905e5311e2ef8c469ba3072c7c08b389b8f177c2c74db5820a04da6d6c3a11ee231426cac9a30a32267a6a3c033095a14449b1850c9a67270473789ba9a4f0bec11a826b212605cc0644c3193da14645014c298a32279a5e7c9a10a2a267a5dbc9a10a26268a5cec2fb173a086c9354b9d806e052c9324b938a36268a5c4c5e1074e3bba5c3c25501b60262592c56d03a23142580c305255e4b72566c30523164b724a0c6430c8a332c5818cce92072f744818d3a927b0f5c1ee8b931a4d240e1eb8d26901b18a4345802d0102006c03e92f91a66203245cc90301fa04dc45c8941127a30c45e74a618786135a49ecce114c2190c31086410c4e24f426b4a8d81aa335a530cd7b17ba00f448189410c8222e45468a61023a30d40748acd1a76035403886bf1446150c08b8d0905520d1c1694acd8c42189c26a84d708d63fc2530c8b91282188431383cd09ae13542358a6117ba0f847f88d3a8b7343bc2dc4a8f81d2045a546c6430c82174467c4a618c86190475448b98c42189c26a851f09ae11ac530894112062e740c8818d0326190c314868b0c82191425d8a8d151e22e45c38b25171203246a192a122de2c04566830105de09bc1634a8f920625040c9818d03222e7453086210c4e135426b846b0a3e12ec546922b097630a2546c6430c82191454681cb170d2a365db86430c521a2c32281cb11722c945c480c922de0c041828b0104320bba545c1cb141529ae3268d4694c32504481819301fa190453082d3026d29864a08903173a06440c681930c8a298425d8a6a94c319043228a6109762a32530c6210c4e135428f84d708d618a43458645151612f4547916f060a0c0453082c726860bba545c6430c8a12ec5438a8f0c9233545454d93953a071c5134a21952a071c5104a3f8396070c51f4d918c360a824a0c94112052ede0e186430c8a2eda6bfc3eb0ba135ee32186410ba12ede0e58a38927b0f142e54903920604bc0918bb69207240c3208645097624f2481c6451af612ec4814d7b9022190c32284bb126d2e4e68c8059193d1c0e3c28702876310dc1d843f187e20fcc5c98d778876308a2a1c1670a8533f606a9322999b1a0c651c18d0a5e155a61bc64d186d327e321864515a930c6310862702e21352614c6410c8a27b25e8c9ed01fe25f25cec6210c4e45325c9c0dd07e52c4e1e484d895a719741634a2ba582402c1e285d08ca7194c9474a19a3ba4b623c4c7890e5524be181833a9163071c69248878a2205542864883839e48aa418c21b05e9209e00f8b929023072c91548078bc216423f3d26f006d11be237931a8fc73ecc2bf46fd82ea4bda37dcddd0daf3e141008f628d9f112c2278fd48d93127c98646b18cf21a3a355c36b081243841c54595a5ce0dcc0a04583893e31222b3c64919a913de629849b80ae1312200c31105260b8a1ffc055110e04240a582f087fb11bc8d243fb8bbe16521adc2730449094632981e926550876883903c8313154c0708556830b070c0e38a9c814f3334309408b8116295c0e18a2a8117072c0e38a18811320440644023807e01c2000cc53000205ec618811d067214dc322808b044e41642f080890f6a008a044c0cf008a022436486cf0e2e1ac40c28157014e05740ac815b1aee03c408882dd194606240988ed705da3ba20c4cd8519fa35fa045c0010116062401141eba23a04c40928ee6811707ac04580010d3e05ec2ab855b0a6e08741f68250843b0ce4022821d038625b2128c537067205ec34f855b0aae00040f58045043a08a40718251024a049c6718dcc84a309446718d7e84a304c477c421d819e2014403808917821b3c358818502ba056c6c281311dd107ae04380008313314c000811d00ae050e6128108811705ec62980010d3e156c2ab85370c8a022c043c087026204947704087810e3602045c3cd02f630c408e846100ae033c19c936b26da4dcc17c810902aa00c40738d7702b2061437e9125028601bc10e8dc705be3782011c02302624cea043c1271bb5008e6d881271af500060bd869f18a6156c2ab8461019e0ce429b864503121bfc37e86fb0d864504365911126f207ac011825120e2055427b858303ca209c128864520b21a7c0bd80cf18a60ce429b81890dfe450437e86cb22224de40f580230ab6)) (q (ReplayFast.packedGroup 6 0x116c89c41579c3a1f34714803302ae0f2c012802b00460b14071841d0d4a41ba3e6c03302ae0f2c2cb848108b638ac6a6891d19920f8470e86ef210e1f3435986c51c322fae0388007800e07b23e6c03100460b1413487cc82af35345f590870d8a055c70e80a50589055e71783eb07d233240ab8e2897d7353448ece1101ce332408b42c59c22018424080e700662474134826b04ce38647108e1b02ce01e4162915908b638a45f58f4587d638ba5f5c3cb0b2e425c51ed10311892476708848101ce00cc012802b00462f945f180c90196037c6a68e15024a056c089913d210e01dc00186c51c2601c407b80f9079a24fc71747cd9e7638c42d981f88ee707fc1548a3c8b6b2fac70f45af804a00ac01180cb08b603242318e288a7f16bc2da863e8903120412c803103ee120429f8e3104ca4aba29fc48104b200c48a881f88903386412d8e1b04c2388424082ed006600ac012801d24c23d12240ce1904b2096c70d80310449113602f853f089a116c3ac87730f9a120420f906709f202aa0d9cbe517c624747168e2b1c6206cc70d825f00f2113c22d8fd5268a388c6a6805f1c2233240b4912f26451dd622784731c4e2bd424085d506d61dd27eace31078635341f087f69f1b172c7174f3b889e116422a8e291c4a389c041841c8f53059c09287a9220232ce22d82eb85d601c23d4c16700c2116c0018009000a00fc0898e170de2450468192170b2e1ea471285b31c621eae227826522b118160318e1b00f21afc3ac85b1a3163882173c6bf0eba1b041e68beb07d60fb47108e251c4609841b487ab1c3606a417380e70b6209b471884590b320eea2d8c7ab1c362fac71086bf0e2e008c2d8822723961f3c3024bcb829a384a3d5c26726751dde28f84d88903116c2398e2715ea112424046a584da46a2206c0d3026201c20afc40d02d6057c7108e15234a2f2a206c3d708b61164032825f00f2108c36e9087242e1a9420685991c3230b41548e111f1a4d02206c07904be1164032845b08191a96032845b0dba485c898460184be4ba22a0c5970a8238641348c2d050e0a1417e8fd50bc2172c1658e1e8a83165c2cc8c8b1c6110162d58e2e86331acc46242eb87c238aa0abd3231c45008e71580231c320bac7148157089a38b40bb8e211c220aac0b88e1502ea32cc22d8549024e1a94202415785d638a422d81571c2a0c64710817302ee38446598e2d0ec61504715431985d638a422d83190c023842352c0b101860ce41438e1c8c03008c70c82eb1c52116c1308aa882af0bac714845b004638640ab816d02de35347088e131966388403b82610556332489e445b81aa353218ccd4d0632008c0f38e188633165c18c8e25018a116c7118bd91c5d116e66482eb1c52008c70c806302ae4c8c35f81e914461d6400581131c210c667088e2b05d638a422580231c32116c70a816d02de35347098e2101aa0c6222dc2eb1c520f5422580d70a92049c22d86f10eee1e14240851d09e1116e09380231c32429c79d92b285d735343008e2102de05cc70a8e1119660bac84387aa85d738bc3008e2102ee38b498d8e1102e632cc0b78e1501a60bac8878e2508b6384c03b80231c32018c0ab82011c2e4d24211445b88b6114c71886a51c4d4d260118e190186096c9a4510f8c0238840b98e1300ee05bc70a80d302ee38b4708931b004638640618457221e387412d8e1b04024cec70b42eb879a0fb4711804115760baa300c6011c211a961bc86a48c0333240118e190556055c08c80231c320aac1308157018a030c377908706c61acc1008e171c3a387c2d88bdb20da08c419c8e151c360c6c069807903522314300859720d238c29a4ce1b1c3a4cee11885b0a63705bc6528e14a5ef341411252c188621242959c2ab1c413cee0ab81731e763842957d14d1c414a862d581f89e7732cc8c34023804633c66648d4c8ec7049c71540239c2202c40618e1d050e387c70e8355068a008c70a46db8de2485c1de40239c5e35340698e2102ae030c02f86db055233c49ac81fd1c2e386c2d585a71c4a38c422c85310d863cec01146db9c5e35340698e2101862f945f186db1c6209943b18e250b5607e46858e1b123a01e4716845b19351d8e0ab826508b21d8c64d8079251f003c70d83bf0b2e342a938c231050949be15481f6a413099470e8e3101c6118c87751318b2e44c28eec44906d61022554c16700c20aac00691592272463c00881ec801b002c0068aa8a0df38c4059844f08b2116c22a8e291c4a38b471383c5213614a483751518b4e38ba880d10118f132960928e108e3705a470846059c260b740a6453180f209748ac41f186ee32920dac1b303560bec12a85e3036a0bd412681f103e600d40188067029e181471480e322a214c4044460583660bec0d582550bc2178c1138e1b0b2e0b740d1844b0c0a38c412f871b079a0f3c4138e228c0b06cc0d5824d03e6181471751a5868a387a38dd1cb223a1c6a8d1c3551c3d462e0b38e10a30711641de514d856e387a196c2a91c360cb470951218a16426a88ed155077944466a68f3b87b238aa65eca3d224232f2761c5c30bc24642556c3e90d49250e08884c6926b24d46fd83d7204124d61e783d31c0d24ae4a1892b24e213bc2748934924b0c2c1828aac923b133426781b6922b242448e89249213) (q (ReplayFast.packedGroup 6 0x3854710815d05ce386c302853122aa0eec0048ca500e108de8d28e20836b4d6452c8254801b09dc70a40039c4a031c1428447018e353402f80030046089c18d8287046e090c70d8e1700f2069c1008e191c3e41b41a28e151c42034c0ae800d04ba473c61688db0e3e06d43e78bca8637031c143831997ca2f8c1ab8e1e82bf0c64710415782ae38642cb8e2f02be054c71885991c4a0c6c63583631c52337c82d8c0905050d8e0af8e0b1c5e057c0a98e3102ae38642cc8e250b2e0c6c6358e271a9a386c1b18e2317b2031c14343638baa11cc22a804107ba2bd435585750b990c6e1e681571c3238bc0af81531c62098c1f583e91c52388c18d802300d21b4470d8d4d008238a422d8e2b02ae38642278363010603241358cc90c0a01c21b1ce29089e116c6a680231c4e2bd43ba836b0baa14dc2a484091c2a1dbc0cf86c3023a4c8a18dc46b08ca38b4713807b0829057e0ab8e190b2e38bc6a6815f17a60a1471880c704b209ac13385991c4a2f6471180410636173463583631c52337c2ef844286c735341ee87f6863738bc6a683cd07d638a4715845b089e181407bc40d01ed057e0ab8e191c5e353402f802304fa101c714845b02be0c6c712806907d2388c02083631c3601e412d81a9082a38b423580c900fe020c7098e2708920dac1c18e10882b0fa47118e2b079a353438d844c86c701a401183c30da10c6e0ab8e190b2e0c6a0afc1571c3209f42cb815f1c4a0c6e2cc848f1c61057e2cb81571c32101c714802318d6057c235831b08da38c218dce2d1c4e112403d845b0672353402f8263234a3884348816b239e0d8c0f4831a82bf01a40af80c8880f165c717802301f238c42cc8e2508be10741f5815f805e0f2a0abc59704d2340c6858c2d02ae38a45ed828505fa09542f090c11f19055e2cb8e2f1a16386c011848f1c6209a483c81571c4a35340af85411c59055e1348d4d0366055a202c1b703f10c661a58e1485db387470b82e784ce49c2162c285044e1802139c44b079e2c2a0d9c27308da38bc0d992a084e70b140119078801b387c70e825d00f2329406982a904e638447148c9b01c609a401184471e7643bc0068e30858b30b406f8e1501c638a413bce1f04e70aa415b8e110f5238820fbce1b02ba14c207cc0f91c39046e13b85a720f103e6717846317ca2f8c071826d01f2046c24881699c3e038c5ed83570bc60a1208dc5a71c3235341e683ed1c56388c0208e1f1ae6385420682e70402385a07cc46320d103de8d18e14801f35340078e1d00ce386470f80bf015e2f8c1008e17050a090c5ea400f801a008c70e826d08310036001802d003600bc0418e271c5e114471285a507d64202001c0230056009401980031c4a1f34709800d088e116422b8451089638c47168e271c52142c20a85b7090609b470e400d81ee38c40068e2d004a00ac0078e1508de3872007c0f901ee38c4234800d1c5a003c708848101ce056c3b140f7801a38b407c800f0f9a384c0018e251c22009470e84711c5203dc70a82151a9903de07c800d1c5a387470880f71c32003c24080031c4a166448e40f981ee38640018e251c22120408d80f91c62166455484051c41046e06380f71c32003471680031c4a384407380a108b638a470e82c504da099c08d8e311c361bbc2cc831881f303dc70c8e110902039c13c82731c42386c0b382ab080d03de07b82691c3903de3e68e1301f200cc00e8025005600c45f28be303ee07e455e85a31c5d003e012802b0046032c22d80c908c238a2006c031001a3864007827524de003470c800f04ea38440b487cd1c26120407380f7227201e470d82ed1c0503de01880f6801f003470c80310b5e003c70e826901ef1f2c2cb81f8801f388435280031c4a039c70885af26821bc490b9141001a38640b487cd1c2603dc0308481006244e4298800f1c360efc1378597189a07fa352c0031c4a039c70885af26821bc490b9141001a38640b4806109021a9489c8531251d1a963e68e1301f22f945f18e1d04d2230c2cb87ca8b5f003470c82a90006147c3e68e1301f200c426d81fa801b384400682ab0d4a3882006ce1d000638942d78e310b3228f470881690902039c3e5800d22711a9670e80031c4a16bc7188599147a008c15486a51c3d28f670880e704ce09ac70d8e21055628f49a0491d9552388470f8345174916be70e8e1102d21204073802304da16bc2348cad2272247408e82ab1c2a38841a58bf088d31f347098033006201e403d8e1b08d2389a48ece1d04da16bc70881690902039c3b1c763195911a6234822502962bea3e6c13d163e000c87c47cb8006389470880e7004a00ac01180cb08b60324714846108ba38b43e58e2682af117c71440039c22055c0018e191c3e0aac71082a90046101470e86a5868a0cd2202c26b1c39000e2028002858b3844012802b00461a92001c033058a0f2c0018f451c511a965e080e31c4243bc1558e1880070b1470880250056000c0ad81671c2a38846798e1c800700cc6a68cc908b6384407391870006421c22786c51c624c8c7118aad1c5d000e01982c507960f34708848101ce33248c38cad210e000c99c42c59c221204073844708d6119422f8e2d1c4e38a40b4807b08b633c465641579c2212040738157088e11ac232845f1c5a389c714816900f6) (ReplayFast.packedGroup 6 0x16d669187d50fb6431439e87570b6a471a2dbc51f0a7a30ec09e8acc8b6b4b745a492f28b632ca42d1891e8b5f13a485f45a3859a345a2bdd0df0d31154602588a9209622aa10ac44b0429150607f89b28a630a3c95f452787320fea285ce351da912060598bee88e3036404e446fa5861a4a236c69f20e111a62f5929e88b706a436a87ce889b0834934444981ea40b2223c5d90e820b8a221c3c10cbe127c322839d07d22e0437c8db525a606dc01b4435809e356a219c0d90857013c04c441583960e0c15344079e3e367c1008f2687fb4a6c2bc43bf9a160b1a1ddc6590ce90e0e434857a86d712a41e384d686c71a1c651435f9fd23ea416f8f1286bb19244fd432d80de37aa18dd2930c210c663068ad285db0f1426c42eb8a3a2da2173c03300420422162c08308ce339a007c00f1ca109de342868d06b908de17c835e842f3a7410b8e5f025e360a10bc129024635920fbc93507ba38020f5c5e3092106ce1fe86a882d307ac6d0415f8bc2164a0abc62f1865054e20091b304261af40a2413f841a100207cc0dd012d03de322868e8153208c9724089886e48e2011c0f1029d0046484891506160c4448b400f9f4e08a47b1400d8bc61112005c0db046a338a002c4350139000e0028d4d00063864130825b040238747108e1b1c2e387c1a280888007003470a80050152000c0568d4d0046002c71092091c3a38a413b80f680170014054800a801b000c06f8e1c800b3874002800d1c4a000c05a80b300463cec7188e2f0b4a41a2006c44b08b2115c7148e31001e38b2002c00d000a3864005d14d1c22000c06580b31a9a07f470e8e2f01c6037c2d58e291c2a08547124005801a384400180cb1a9a017c1008e1d1c5e385c70f80e301be0d147148e15024a056c00587590d7e00440028cac8017384400180df1c2a056c6a6812500f201dc196800a8023000c06582eb1a9900367088003019602d46a6805f1c42059c70e80e301be38a470a8125001a386415582011c5e004470b400d9c3a003471080f79a9a296470b803f0006384406f8e15024a038c71481670196017c9ac8e1b0a621b0c659400d81ee386400680031c52038c70e400d9c3a000c6a680df001903de1548e111c42059c00180cb016a353402f8cf10402385c7178e1d01c638a4008c00b0eb2456489e86bf231e0014008932300e207b471183d70b2e2f64712400b8006038c7148e110196353403c800b1c36044c3ee90871c461b14991408984620a0a004c45d027d000e6a68e1d1c5e000c0048e290112386413485ab036502260048e291c3a000c034802301f2022422784491c62389c1368083019102260af80f90112386c12d80791a9a387c0048e2908b63874001806902ae017c0119159231e231415480f71c6209b40a980c908560d146eb40f79c3a055c0448e1b04b60024714845b1a9a017c0af807922b2463c46280f9000601a401180f71c4e020c064826b1c420aac70840f79c3a055c0448e1b04b60024714845b1a9a017c0af807922b2463c46291cf0e3e1b743a681a901ee17541358603042e0c44710415f9c3e38745e385b081f3022470d81a904b635340048e2908b63874001805f018e111c235846508da38b47138e310e3603de03c91cf0e3e0b12044cd4d04020bb2004ce1d004638bc001845f0112386400480690da2386c0d483eb092a03e47188cdf02ae0a1c141934f04d6089c71080f70e0e1c2c8b287790c021f3c7138e131c62426c89084f90a4e38b207bc2831a9a2f9410088c51c2e0aa411f8e1f206a0b4a044c2690b5641e2004ce2f0006117c1f58be317ca046c07c8e31004601a43688e1b04be337c20f815703520a1413583191c4210cc21c8e271c4611542ea836b08121dbc3b8918f0e3e1e0446282170622180a001c1571c5e2f945f18e250006002407c8e31011203dc248815f02d2107c22c8d4d04ce386c18c84330872389c71185d507a6102458a83ba82bf0dbc1b48e27027e388a07bc3ed1c460da46a683ed1c46010471583cd08b20eec90b86c701ed046e24886d9092902261c18e2f0012000c7128d4d0112389c09f8e2307a63894717800300120224713813f1c460da407c8e3108b2055c6a6805f077645542da811b050e388470a826701a607da09fc3ed2581046e712800901f238c422c8e2f0006055c6a68be517c608042da82831c2e3884121823f0aa212541f68e2b1c4638441b482ab02ce0efc8448cfe8113389400480f91c6211640ab836f22220eec3af9165050e0a0c13382271c3606a43004009800638940ab80231c52002471380891c3602048778e19063638446a6811b022a098411b411b82b6059c0af40899c4a055c7148363011238641738e1081130d8c1058e2502ae353471480091c4e33dc3af8ae1000638bc011806704d2022408d90ef192a38c403f825f0baa1d9c7098115027e22221b1c0091c4e38947148363070747ac70c436382ae353467b875f22ca06a412d811502a638c42d8860104d648b2004ce251c52112c6a683d708b6000c0ab805f00120c6c70d828704d638842d8911d0a610c6e01190fd0da100260018023010643bc70c8e2502ae00247188e1105ce319470d42e78896353422d805f1c3e0d1471085b1055614c48c788c48013112c6a683d708b6055c02f82630402385c70f8355068a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2c2da851f1876314c09e80fd189d15164be89bf09f216bc2db89aa8a1f104417e82fb0a1e38042a28c310a32267c30289b28a8b25f46b284df12e1143e17d89a3028e197c208865b1c02280c211c9ff1bc626320a3c1471c02051c20882fd05f6285c21184a718be03f449a80f309ae2704502897f135a23ec14784ed216e3afc1808a990c963684508442385fa0bec2088e0b1a3a051c50b8c5301fa143c4e082fb140a25fc4d68997238e2a64147864d218a3afc2a28cae828f382c20882fd028e108c4df45af935625f42da89948a1f129c26283730d161a043438823177e36d2211cd1d094e108c340868b05f61044287851f135613141b98c5f01fa0c1427c868724162efc501897d051e16d485b8995104623e2211c4111861051e17e81471bfe051c17e82fb133247e4211814705fa16bc2ffc4e923ee2efc4d745af828e0bf499b896a88470bf44db8147894e382c287851f05fa0bec0a384231d8a345a211c14705f625a450091f312e22efc4b684e90bb1051e2538e0b0a1e147c20882fd05f613e434586810d0e246428d85190c0a267c4098815133a33445df89a9133613a42d7835924021f4499882650bfe260418784231046446c0cd88e5028e05f416d8efa9233129c705850f0a3e24648b0828f1a8e1f5486282a301fa12ec62f89e49233129c705850f0a3e0bec48c8aab22dd246617d84a71c16143c28f8b9315f22c346ca8bbf15e6334434586810d0e208c92a89189c170bec09e8d830a3e05547058e1105fa0bec7098975134626dc8b091c925fd384e7098c5f1bfd384e28c8e1318be25c2709c60518be3652708c2fb1b060554502851918be27ba705c2fb1b0605542088c5f1861360e25384d49acb25f4585897e9a1b1a2c3408d82985730ac32686670f821cf468689ad238a2702686d1b324022662615c981132e30ac4c14cf186060b92585c9690bb225aa54cc3050606265a208c41114db195c531c4a70a521352208c2fb08221a1c8ba8657094e2f84629879d1aca35dc44386dd08ca0f145ec425184a22842208c6570d0e10443374a018a3225d22bdce111bfd104617e82fb082114ce31d84048823343434586810d0e382c2e084a70cae334420884d30a662c2c68e83f71b22147c500897b14da15ec67889768af72a642bd8a6299e325fc63483810a3231044b84a6d94ea29a45368a6f08fa17ac2b08fd096173dcc6784a01940226f44dc81cb241a37fa500ce1309f228044d28a070af717ac182857a9403280458589a3051e072c94a4b0b839614649069295051e267a500c9a91402072c14785b5060a264c39785a31615384e7098a0a89a7129c2694e13942a26b4545828f2529382e686841119a2195c25383cb09ad38064f785191409343632b84a70d0e364486b88c718ea2efc7008e0b1a1a28546ca828f14162a2c94a4d0d9a1a15ec708c3051b29382e4bd897f0bd615ec18289689c032efc6ffc9b30a3226da6fcc305221137d63468bd907d610f26dac65f2256135a5ffc9c1137a2ffc4dd4c2b98564bfa6d0c68b0d0214fc16347cd8f9a42fa44dc65106221f44333851f0f8230ec39e889a8a1b267c07f88e489a7134c28645b586060a4c2da8d6c9b23334460085290aa6121c2694d838a7e0b0a411c4a718a6208c3648887176231aa6bbc65709ad2ffe2fc83589047129c9888c5317fe338c41191349ae7308c12644d3894e134a318c63109ad35967b884a70cae2f84629879d072a221c2e084d325be135a6adc2b3065d353685a91609a8f0c143e84d1794c629b48b08a98829b4d9c0a64559a60214a45fe855899e324fc26b4bffa60214a45ff4ceb93921ce44ec4ce7862242e2671c105020e00da0c1c1590305337e09390a698f3056c63c48b58c8a22d2668c4131a8d33260ad9106996710848ee4ca58d3e46aa1ddc2cd0775328e066936897e309ac88a4bef80ce4d0a0c5c2c903152f9634d8f3880eb01d471c4be3893e13da5eac0dd1aed2f4e17e931897970bf498b4bc78cf2417a5d8c29724492ebe06c8c22975b127c286814e96d3015485e4183819e060a57fc26919d524d6084810b00ae310215dc2b505760dea21bc05306e610dc1d6434d88ba4b021a1c343069918be3178afe83ef07dc49a83d907aa0f446fc41f783ee2da41ef83db1bfd2da680b83e11be907de0fb90189653177c243839908792c7e13a81fc962b0dc48964b0b91ee05f44de4aad8aea172a3b3c5f10ecd2aa613181ec94b3179c5e14a3d820e0e74264491d9a160bba48bcc0509ad24560f981bc921311cc9ae48c38be2437c7dd48c1871a1312444ccd10cc921a62b48c50904b178c61c46538abe194a3eec49f0e8213123e6d1ed25b907de0fb90288f97171446046718b8219c23d4c1890922154a3c0c5eb0be22eb23bccbaf0bd22ec23bac65b09ad1dc62af8fbb26a636e23b7c5eb1f9a41423b3c8250c1d1d8e03c91988eb312842948c0106e6134a3a0d05d0aa5067e06f819e8e37190491f470b839646ec633440585820b0c13a84048e0f3ccc3c746dd893e314c2628057075a1b661b884d68dab0c7c14a8c4c8d7b1c3c3a882030676077c8a246ab8c261ae439846a9839e1a963c890c51b2215e22ecc305217e1f443e4853d0bb11a4626380fd0a8a3262302c3050c9216dc34b87d10fb615142ecc75725b9) (ReplayFast.packedGroup 6 0x35439e90470d321a5c2278619195a097c171440388523a820b0c151080605640b08ab90a2a2ada0b0c3111e2a403c6f983110ca20a4c691869701de058458487d50fae421c39e87370d8a153c17182ad19fa402412d8201200a426c65d8f6d00b2162c581440395ce145457441458d0e0cbc2ad817b0aa6147c0a289990493260410e89ac828b05ec0a2824906063cac99a8a16849305144cb8d47132905164c181450266314c0ac8c91137d05665978515165505162148fe680eb10a4201407385f6051c06f836302a201cc788815905f6051c06f836302a20914039823f044e05145f88074828b3af471d8f01008a047429b8efd02b62eea03ac07301be0bec0a3836302a205641198f091e2a097412280751c76047417e8bc902663c6c7348ebd09b2306c6cc854300c2426c0669141028a3c620c4c10f026d056606f82fb028e0d8c0a880731e190516229915880e7176406f868700e6062408e8537028e0bf411384d92136116c1198245047e0a1c12c8145049240320a2c13d183616b429181a702b22c2477b8e371b1a03340a241598dd21bc48b287870f9e056480845d981be01cc08e8537028e0bf426c909b17da116e7ef8fd708b63b822d6cfb51dae116e0b2845a8a473de4767845b8a0e114c7048b0884933ec47ba8ef3034e434458441598a0e114c291414580ee141c22980ab2642017c6c6407381be14bc0a28159023a0bec17e822700e638dc58486e922ca393c119823f1c9a390c0d382010f9e39247298269066501ce2a680df02b204d402f8073023a051c99f823d0492091481e8bd501ce01dc7d28f5f1fae3f2c77081a70fbe2c22214ca9908b627020acc0df028a04740a38d8d1612421c0ac8d55047a09246e681a71b6105666c680ef00c201dc6aa933f04922f547028db1269637ea0a2c07301be047429b8147044e05140ac818317761bfc01d9141161236320a2c54d023a3b1c58486e9210e449436586e10d8a05146d187a71946107c1e685451e8610a41e98f4b20ce3d1a2a2d0a11fe10516763816101de047473981450a2a362227cc65f0e0a4382039c0df028e0bec17e822717c2415c34387dd0a9a314c5f1853700e5116e188898280e72f5424f868b0d0204e42a284f9020a127c03484cf20b60dc422d85ad255a10640408f4d1f6e40cc72a903b02b2033c039445b8272041408e8d5b0bb2338c0db8d0508b517660168081053e0ad422dc5d91c6e394c726845b1c9117660b185d91b1a3b1c01d8bba8bb32c248a086ff03063cfc798845b1e59151609c8155020a127c2a284cf20b60dc403485d90c0e00b414f8f1d056a45fc7834607820a1a2c3408ce316d24dba2ecc68108323c722a2c49f09f335dc36482d28833127c45a85a10ee9058e0b181611dd1037e0a382fb05fa037c4bf896912d61a2c340841912fa195c63e84f90216127c40a84c489f325cc629854488331a1c35d43e38312065c2ab40df8d0e0f8c29782fd05f61a04345814701be4a340cb85d925da1a1c1f1852f05fa0bec340868b01be4a340cb855b066609ac05f80b9065e197c622810b05ce127c2628be317022f5431f824d0b0a1ed206fc2fb028e0f8c29781510a5a147c34386810d160bf441085d90a6e037c2ad84f9093e13145f18c5301fa3adc084802b01e610648e3872b0e664314823917d0f921d4485f8607137e195c63e8d7711364b3a303c3051ada4bfc96e8df30c0e3ba220cc99908323cfc77e88231d8d106620c8df3024a3ba220cc30b010e260420c850d8cbe09a416344f9821613e45e7810b0a1e0c14750812b1be513e679f8e73179e0c142a040df85f6051c1f1852f0d0e1a0434582fd10421a340cc80df09f22f3c28783051f8513e60bd852d093e13145f18c5301fa0424079850d1aee22ec32f84f905aa26044cc830b1fcd143624f817b0a3e1a2c3408687099e18fc44d879d09f226644d590c306b217c44c08da1134d13e61478c9924b226fa1f1c6870d021a2c17e82fb028e20842ec868d09f2154c0c4855702f606640b784d91026042c286850f076a11cc3e692dd060a32642db87531dd203fc63e876902420fac1f189c48a1b26642868e651d4239a4411c30b197920864fd89ad051e2084296851513de127c2628be318a603f408482a301e61ccc3e488230c7e22ec44d879d0cd2285a44dc5a117b1208e32386570cce285a410c5530a2a27bc409c49f20ba13122ecc8ef11ca23ec409865718fa176424f8be118a620566bb8be309aa0b9c1f4810908d603cc49f481391ce23e435dc7cd1a8e1a460bd93088c0b23bc2ecc51511d916de4fc851513d916be4b985458a2a25c2287c9b50a2a26ca27cc68b0d021a1c34681890aae05b40cc442397a223e20a3c68705f6051c2948c011b22104689584d8828f0bf417d8411094e051c32d865f0a1e151427c84230b5e16dc2ec85391301176634885d88b6f2c2c27484c5070216da2ffc30b060a292a2dbc97912da02447b889768b5f108c27c82fd05f610440a3865f0a1e15144cc89830bfe226a211c4f905fa0bec20881470cbe143c2a2865b0846268a27cca0505fa270417e82fb09f210440a386470cbe143c2a285af153226b22dad2f114cd16be4bf89c1135a265c14791f5177e274c274882118563cac5a486ba8a8b285c27c8ab10a8a2a5c5878b3315b2)) (q (ReplayFast.packedGroup 6 0x18ec1af854d092248dc51582b502710d7e343855b02660af4950835e880705bc34385a302c2037c0a38403080a147c8d3874f208e45842db440582c2037c201816f028e101220cc3331645101634385a30b6e1a1c2ab817b060a0cf48f68b388807051c122435993de138c4e941f583f2342c134824c82df058406f8073028e07d41ac816f11f627bc2738a1687c73e044f7416f828e01cc06f816103ea0d641f1842302de147c18290c90fb61d5c96e812d0c0905be17e868702dd0f8e0b080df05fa051c03981f506b21a1c201851f02df155c1f1816f26aa3f3a201c40312fa23842738970880735342db43598cbe1a2c340849f17c6314c5f080fd02124b5445d84d50a3e14b444d83590806353447c8c990262049c6c74403860a45bc4be435991f627ec50b84ef13a62efc119c51713c107d634586810d0e08cc5f18c5303ea09d601581088467051c119824593de14544fd42338216051c17e807302c2037c18282450c0a100c13a823306b109d613a84e5221229f2201cc7d0b82037c08586870d021a2c17e807302c6147c0b084030466469c4f38751039634fa201c305234e1d3c8238699071f17ac4bd42458d0e231c1228305221223d2122c687118e042c340868b02c609141acc305057744244f44275a2122a22122c51f0466230c4bc423381fe326409881ef824e35620b0c14705f61a2c340868702c207bc0fa8bce82c7154c0b1855683eb168c63e865f093e2f8c6298be1226a13546bb82e707d214b45c0893e82c72f249aa84d907c605bc0b141ef85f6205a0b0c2fb102e0bec4d581f5048a04d417d81f505fa08cc0b080fd028e0bec3408275179e2f8c5f08105187e07ba13ac275134a37444b4427594ce204458841f585fa0b6c0fa424584660bec17e816105fa07d4122819105b5091617e824505f6051c2968233032e03240ac8bce8493172c37d424585f6051c343855310262f3a119c1f505fa1a1c2978fa305b507d60fa865f05f60bf43458681202608cc24f8be318a62f8417381ef170246246868404846707d403982fb11ca267c27389aa83eb0bec17e868b0d020d8c12281f504664d5409c852d08a5062600c8025031109160c88138846731349698275066507d632f849f17c6314c5f09135020a07bc371853283df35d40fa8b8081bf08cc34386810d160bf417d80df03de314c07e8999137e47344e0423da5be4622119c2fd12d507d61b886c883df2f841c08c5301fa2f8c24f865718fa354c6bb83e906e2135496f851f0b82168420c92cf051604242d181330ab611cc35582a314ea2934537846f12f5058e32b8c7d1aa60dec1f58be90b562b4c16840fb85f6051c5e740df828e0bf428740778cc20b4a039c2fb05fa037c1b1807702c203ec039899882b302e45f18c5317c21b240998371049101ce34682fd05f6051c06f836300e61a1c2a9855b0a5a064403b85a302c203ec0b1851f02a20474201845b02b207bc11981f5081e0d642f387d10602197c0a3868b0d0208f4122827b056a3faa0fac3590bce1f4418082fd0d1a110411e824504f607d45ff4233828e0bf452f41ef965a16c20b1c81d0191058632f806700d202fc26b83330c2d03ee06f83630d0e01cc2a9855b0a5a064403b82fd05f6051c0a8816108061a3407d8c2701920b1422088ac81f701dc06f81610d0e01cc2ad83630aa614b417e82fb028e0544201868d01f608cc11e8c451f86103c2a140fb81be0d8c03986870aa614b42ad817b032201dc2d1816105fa0bec0a381510806058c22d84f9099a03ec34681ef048a426c2208b6b0f9a2d920f7c6870ab60d8c0a885530a5a100c0f78b071f863c3416f8fa483df1a1c2a984cd0ab6168c32f817b0a5a1a2c340827b06020acc1be863f211e3f843458681127e168484d8df516d503ee05c814705f6054434586810d1a0ad413a8bef03de0aec29f826901f60f2c291838f213610f47e18543860a2d9227cc0b900ee037c0b086870b46197c039855b0322154c29682fb028e0d8c0a8868b0d02462426b92d50c7a12a427c8a9117de07bc13481f5006e148c0e9824d00a6057a291c5cb15d913e606f80770cbe135c254868b0d02462496a80b902c21a1c039855b0b4605ec1b182fb05fa0c045f88c4504ea09e4805833d0ea21d4c3c890c50f8613e401b90eb037e07448e19163153a321c55044f98d1a13e4126805307de46447cf44f9837e01648e183ef03ee458c53f445b81be0d8c34380730aa6156c296819100ee0bf417d814702a2100c229c163026d100e32f819117c6314c5f091350d9204cc1b884030666032415e8081268a2bb20b0c0df00ee1a1c2d1865f00e6156c0c885530a5a0d8c17d82fd02c203f4099901302c62f8c5f086c906e2100c19980c90582213c445925b111d100e05c8249970213e20b1c2fd05f604cc809816317e20ccc622827525a60a6481e88b70499058e099868b0d024c2c15e92d517de043c81e88b700362bfc1264161828e0bec0a2cc53179d01de06f868700e6156c0bd85530a5a147c17d814706c6054408e82fd0d161a04197814518fa354c0998c5302c2092428f840300ee265c1818f15201e3ba46f98b0901aa00f484386c50a9e01c467e9009079a40142668bd906e2170449f8cb9075d01de18292dd1e2a403c7748df30ea21d3c03b80eb02c6) (q (ReplayFast.packedGroup 6 0x18bc99691ef20251d063b487410e0a1dcc02587790f03437c81247798bd6229a3b9c741218d1da68c08741817e02bc14380bd00ce0cd43a087b90b8a02fc060860b015e0a1c3b488750be23f023b4c705017e02f419a80af050e0c2c7dc4741976a21ea2dec0c1017e01a403386550b791cde033930720251cbe2f4860e8e0b226439780691982462428f91330e0a4cca397c89100d233048c4851f0e0a225c34d88c711862252382c6ed1ff22252376c06900ce296480546e989422202370c15520291b7e2e3839b0cde1a1463846dba5221aee93f861088eb17b423a860e8843108430746ab8c8619ec7b78f768d33191496784c316d11a5e701824c8d2328fc5104617875e0eac2ef919289f313e408c46078db6461a2ecc8350bd620fa278c0e909e116c617d82ee8b5b107c20b454f8baa32ca264d041099114ce1b485328a874a243f3453380ca11648ab453199c61322291c6790c7e12b625784ac8a1f083c2548ff6895b12b401b45098736076a089c15b024e044a27cc4590db513c60b38f66892b156c0b88552836706cc0a044278f221e848288427073d096e02881da842706a412d8212885302c4062849480eb01d421489ac884310842eb446f85f20bba22dd0432092409211ec23d20ed114e32b85ca8847071c95244158a3a2712202c9ed0a3a277a201cf5100050d7e197926118d90946071849482ab1e043bc41478a12055426340f3839614c2039d23b0c723142008c147002201cc91180f30022051c17d868b0d021a1c12891da8607157c38542518f3a0d7c2d18657093e2f846bb825125a20c0a1afc49f18a62f846bb825105ce0c0e1f492de84a3195c9ab40f385fa051c07989b512e601cc4fc82fb13421a1c12888ef0b461e744c585c10606477c4f94251828e03cc03989f905fa26d400889f112e60bec4d0828f02fa09444f981cb0e5e0c144fd42518d0e344a079c07300220bec34380f30a26268c4ba8a03118e168c4e488f100de094468989fc84a3072c0ccd1c302071cc4389820881e71a1c17e82fb028e0044039921b0a26268c4ba898d14060c0c3ce85c123be27f206fc49f098a1b240a8858280e7040c03980df002203cc8e68a0481e7040c03980df238e1ccc3e480f309d219a2079c147033203cc0d18bbf0a26146c4eb41a38a26271a0ccc10301be0a3c0398011028e476c24f919d06ba145c675415186e24b7a08fc49f18a61b2467183710989040e0a38011243903ee00d86ec81e7051c00891da81d7145c4ec40df828e0bec0088bb680e703f4008814718a6476a008c14700e6037c00880f301f6054407e8c53033209441af80eb0976278a075c30303461cf417280eb218a466c02482930976040c27e821c82071a1c0bd812d0aae040c28f86df1a46288c08f435f81fa314c25d89ee84a312ec4b841998d0e25f450b8199159a087427e89f8833305ec2ab851f2215054607980df01f60a4c008815112fa0a8c8628751234e285a0a8c0f301be03ec34381510331068e34387510faa0cf43489160833319341818c370cca05ec3df8557208e147c8b0897e82a30a4c0a2c2a30e661f248eb40fb81e60bec343801101be05140a880fb135a127c5f087410a3e0c2c8b741638a5a155a0a8cb1914ca3fb4858817b0e56155c82392b8828b0bec0a380fd028903ce06f815105f601cc0088981132e03cc28f896702c635344ca40f38d0e155c0bd80f302c703f4629819881e732644b3401182a200444cb801101be03cc4bf830318fa2e6c19d8a8b0ea6170439b825081e7004417d89ac8023354c63e86570cc2054406f80730a6e051c17d82fd0d161a043438227065e004428f85530aae1f740b184d902f6047409983eb09aa12a484d8be90b8203cc185833d0ea21d4c3a7873d0e6e411c8128bcf0ca20c2c149932b207e46cc15781a916121ba437891650f0a180427984bb1d3d03ce5e792dd0ea243144b391c30396263a008c2fb02a20bf41978d5318fa195c330801101be01cc29b868b0d021a1c1af84b1093e314c5f087dd09ae03f40aa838107d24b44297852d17b216ac49f85970b8203cc14f82d10dba00b40d1811d026613cc2ad87830efe2f5424186b30dfe096488581ed08060c144928a4b155e158420a44039e523c140c18e4686bf037c885835e86c70f7c1e88d6a86bf0bec0a880df00e6051c0cc8bcf12ce0b568e390c50ea2469a0ccc4bb131100460a880df05fa1a1c008883b101e009400c913b021e330428f821d02f604d466240119982147c17d8151004a006406f835f002203f408782d5226a223443d88dd10ca191c149919c80230d7c17e82fb02a202f419780af0d161a043468c53026e41ec0cc801085ab0bec07e8eb705aa04e40bd821c86bf0bf40a882d285ab219c4268d4d10ed004616a8e6d00223a6215ac52f189107be6b381291cc105be72b812d03dd058603e824c82a3058432f80730a6e051c17d82fd0d0e05bc08e836302a2100c2588c5317c244d43ee86c906e214b415a8d0720b60f2c2ad83cd177e05640c8813309e210ac19980c9057a1df4380802d0102288c362835f1c7a328c6cd435f8ee63bb416f8ed8856b05bc34384030fba14b43648be106e2314c082865f226a2f8c24f82fb028e0d8c0a885a302c20bf43458681078a2ec401b8081015a02e430483331b42) (ReplayFast.packedGroup 6 0x3e2a05fc6e7045502be2f190ec815314544e340678f5e1842025c5cf0b2100a619f928b0c21009e15b9358804b038c87740198152019c6608529009644ec0578169018202fc00c802900ce3544012913b021a02a46a982cb004e1a748668c7510de217c46780ff0396357c72c81291cf905a606080670152330428f80291aa60b2c0f488c310f5030605f80190052019c6a880252276043483d8168817f019c0548cc10a3e00a46a887ed1006433446187fc804f00a4033869d004d019e033881e815f030444e406983d2122a013c019004e166c0ea40678152092401481890592019c41b806901fa2014405907b110631644154069817e02bc14280270032075401288050212202c0e18e7480cf0924014818905921a7c42b806900ce166c2dd90590c521884312864310e20b1c1808347068a101c37d85cb267a200482688028b77178441b882b1022202a2cdc02905fa215c00c802718323baa124c249101d0e667408d63040239d2140c64d014d09260c482a90492147c16b8ca5005109260c482a900520b5c83f80fd106e475c3e087bf218a411c12490b110c9092634990b112f5085e6c682ab1be506260c48249042e3304401851f1ff20e643fe42498312200410bc019042e00940848189805205be0c9813882d3019c6be8e8a8183145444f40bda5463a52043c12f0252397203bc16f031100a687e8077017a02bc0cb80c10052021c6cf40c1805205a401280c11dc2048409282491d2a241c79a40c1805204a409880c11d8109260148067049204a47af82011f0509260338ecb04023b4a0eccf251b4a080479740c180ee2522014c077018202fc057806700520064013859b0ff60a0414382490df606fc0ec823b0bc61ffc20b92a71fb217547d3424980ee1fb412485c5017e02bc143859b0ff6019c7f787ff100617ac95382b39f0e08046ef428180ee1fb42cd824905660c042dd824900ee166c3fd81690fda02fc057806900ce006401387e9050207640e386fb1e9e19ac2e291e321fd0ace12480770b361fec0b487ed0e0a02fc05780670032009c2e187e9050207640e386fb1e9e3d5433585c50ffa43fc64382b30f221af22e1c24900ee166c3f685bb8c82215c0348011198244ec32b84d7224e1a6c830904f258d166e2cd816900ee449c16d459b80ee1fb412485c718f915462f48610873301a466091890a3e1bb2124c07705b605a20c4ce571af2048c6ae4077804e00640b480770312076c2cd82cd017e02bc03382870491062603b865f00ee1c140338399218a1d440c443998b860e642cd816900ee0b3446b870500ce0a2c1638301221223721ccc7050aa205a403b82cd0b8621842cd88d700ce0a84151924d037e03f442481350bc205ec19f874f208e0e6416383011cde23721ccc63b0b260e6c1cc85bb1179170e2cd80770e0a170c42f862f0e021f043e48757067e05ec8628ade8e032ce446c433d8c960cf22e1c705235a1f243ab807700ce06260c4833a8b771474459418986020624163459b8aa201dc32e859b0b8616ea2cdc16900ee166c16687050e02234435b864911a91c060b480770b360b34382870110c2072c19d86a50ea11c062cd807710221974034806723124134432459b80ee019c1808ad3031318f40c4455180ee012c382806900ce21442a881cb1146166c32e85690b7e179c380830115a60a5443f830511551c0618d87048b3705a403b82cd115221442a885cf0096072c45181c3108217840df870500ce201c8c9863b0c5a2294163864b245115460b4807710a20b34454804b0e021d0445291ad0c961f043e390c50f2a0a8430d828b11561da42cd85510b391da62fc88a68aa3012c45280670b3215441808a908e83012c32e85bb1022228a380c70502d201dc42882cd115201a42e7865d0c5e0a8486286bd0c7a1dd2317c06705161864982407780ee012c43687050096330428f910b11550cf62f4888880ef1c040df8077101e1c1419e885523c222fa19ec33d02d218bc0348eda8e0302fc05782870e02019c37d4701867a05a4317c5c705a505161468144867b20ac407816905a60cf44059149105d16f63d78612867b17142de419d8bc6095a03bc0770962203c08e80bd015e009400c833d021e04d40ce85370032009408780bf015e0a1c02580670c5e07a4740462f80ce07a47698db71f0603a401e84f50efa1c0451186c5230e0284038433d8c5e0cf239bcbb3194518be25880bd015e009400c810f026a0674866882e867b0b4c0b4407780ee05a20c4c069261905a619e862f02d21d040c488010fe62f848c28f71070223243fe418980d20624364873703121da419e813701fa01a47b88be1117646141c08647233a0a34439809110e91da619e8f7117c2461442d83810122217a39bc139026e18bc430817b01fa1c1439b88dd1fda21da3a0c1690c5e1c143a080fd00ce04dc4008cc10a3e200c8b7830106160af43f547418c5e05a42588741031220023a0ccc10a3e01a48c484b1031201a40338025003204344018e9b1d061bb43fe8599178505a60b480bd015e2cc219ec33d00d21b243a087ed042e444c3a0c189067a01a4364433d867a04e40b487ec867b012c436870502f61d043f6821701fa214485890c50ea20cf418588aa8e83012c436813701fa18bc454864d20562142317c0670e82)))) (q (q (ReplayFast.packedGroup 6 0x3f40df93291b5a0e041cd8b2107ca2c6a280c64d0cc61f048628b37061325ec183c1cb2335013602692b5132d013602688e70c9a198c3e487570f8e1ae43f287e1067e206458b854701ae0c2418385410c21116e9238964809b0134397845b0c9a198c3e090c5022241ac4f7404d8a02193433187c1218a013438f45018a02193433187c70f2a19842ee864d0cc61f0486289b320d625aa2eec2d9252226ec7d785dd135d241e2b488b491930cec06b85ef0bda206e1848b90864f0e5419348198c9a1ada397c66105b21cbc1418fbc8e5f198416c864d0cc61f0486285010e5e03bc3e387952522116c3df904711923ebc2ee8a808fbf11e43ef472f90ea1c7e9438a748bbb01bc6f4413d827a1f021f2c06f08f20f92280c5dd0a02193433187c1218a420c357d0b112ed14062ee85010bfb116c50545018c9a198c3e387950a024a4459a45dd8c9a198c3e087911a4a072c08845418bda2e42280c66105b22274549449d84aa427412b447f9e92150448f404da48e254a00bc64d0cc61f043c88d2520a21e843df87350e7a43148d0804d002d11d60e581c7143502ae6ff85370c9a26cc40c881b137626bc4e08d330a2a1cbc2fe847524ae0c5423f80aa809b410c3df864d051a12ca00bc04d185e1584326828d2162070462182b106da03b400b86af0e3e127427f850125761774678825f239523768db896c91b3261c28b898a8bfb15942fe932e916722cc4eb482f8ad220ba430c3cd1279085606982148b8715ac2e1418d8a5e06322b5c56b10c1208625192aa839b1a0433f8257039a09523a0c67b0e811b7632b86dc8f0701f43c144a5894a250a3bccea90ef11c16931870488cf145c5cf4417937223cc0be89fc822325ac22d897e818b208420b80c50222119a261c387070a24c21bbc63f06ee130c98e44b38ac23354259861e91af0f1c2df48d5931214544c548d1911a22ac44c92c51135233e4fb851713b9116e2f5845a919325ec53892811545230628e88ea917f1a7c8f848bd894e14a426848a38d3e064c64b44df9146137c276890e916f27a428c89fe9167144c4ec48ad92e214744b748ab93d614744ee48a98d3e221a453c5eb1751229626388c10f0d0ffe1ff8c60912b22544f348a39222139c565489f911e447c8f9489d8cb60f1445d489b93de14744f04899936614744d84897a382262244ac51d13b5224660284d8911f261c28d898c911b262428e8986911730a44fe48878a521f7241bc837049d21fe16b81c881b30364129487b8eb20a4a20ad2570bb6147c20a48779042317a07bc5e301ed1aae2b4865b093e2f8c5f083950d5521d618e8eaa90ab15a442a48738a5e1f723fec6450ff921c63c38c5290df27cc28b89da90db0c2c64048678cb61aaa432c4ef09c624da430c3931b8d213e685884e90bf28044b8485b806e1da49444857895620ea426c395109921561d08dc685cb300489582e48f0b09243c2452b980214ac20b48518166308a427c1f904d2093a249c0b3018e124a426c569074e2002424c0b301312106343891c9077197c9874837a2e6094a41ac6bd1ae920be2b5823c9057341412744678f4a119c410482389ee0422410c4a1110d207605880b50a690c6614a831f0632325240bc6450cf2128431f48158d5a0792407c4f7006d200632282490ee51fee008825487231fec26384c507221e1a3fdc4a304921e1c1d184ca8adf15c431c856f0f0b1e1c2634699849e096c12945f78a2e278a27ecbe3075a2f8220ac3f718790a16142869901910fd614283f485cb14a48224237863e08da157c51513e50ab62548784821b04344e242938ff6271a0c4c189082a2cf20a9c28d22ed04f686280efa41e314a054c9d10152266c4e5898513a60c44149864d100235148b787c10f7e17dc28f873d208e1cd420091b3055e0ab409e816501de06a43d2916f05ca193464084fd14f248d40a940a981522bdc5618b5f062219445a2880f169620743a18816901f14545a240a9938a266c4e989850152203c40a481f8d3e3eaa40ec7db19022d6a40bd1b3027a14649808b52901f0c4432488170e861f6c407481789be46cc09e9301139120564cd89d3130a0c4485f87bf208e1924407cc81139d202e2f587b2900b2afc273890c900702a44e248018cca2ce43268ac48fff341411147fd893e1e123fdc51713851fce4e4851b13851fb60598bf6832f02d406281968fd7144c59f47e98a2e2d1a3f3d21518791f7e53d851b14ed1f462e88d408d3306542ad409d81b6027200cc0190d31132600c84c88a47006429144ad803212b22a1c0190a8514c600c85308a1f006428746ab80321aaa08fc019023d056600c81588f9f00645b447cd80322bfa3c3c01919c50d7e00c835e8887006422142c580320b12224c01908911b8e00c86e28f0b006495641f1803207c23c1c0191a4d1de600c8b9c8ee7006455e4769803230fa3a0c0191eed0c9e00c83268e0b0064935470180324c7a376c01925dd1b4600c8b6c8907006424146bd80322e02349c01924c119ae00c92648c5f006492045c38032311a2ddc0190da1166e00c8cb68917006467944858032309a1b3c01906cd0b2e00c8bc08193006406442858032121201bc019006d092600c904083ab0e2449341898a3a270a0b4c1bf1a49043628c89c88183072c2af828d237a) (ReplayFast.packedGroup 6 0x247a491c58717c122a62fe88a9002d247e17380c4923b150446c40eb81d62d9a48cca8309d229da068c26301a124464b88959248e2622486c1c314d510ae23990dc844b1b8421580b3044921465e98851044923de34f86b08a571a7c29548f19136234694388aa91931da429148a78b42462244cc08100fa02b405c8d34805f00b40178572890b120c21e84850ab5084e8b38212912b11c448d855a90f7220426a487583622fd2436c9f90a2e277a24bcc5d092d219e28d895688933b440948db2887b120c22043fd8abe0ff221ac433086a156a1bfc44909a902d6879804f01f2025c21e80b506fd20fe44984da85d72d8428a82ea8967183c23984b2843f256428a895a82e7030c10f82ef02e6424a090c50b024237120eac92903aa24b240dc017091e2b8c2e44819928a17c44a64809818e43c2402c6e726051f963f285eb1715182e05980b50c151f965c68b8e8dc32e1c12745c98b921b82269c52909a51f8628c88ec8ecf193c3b347bb8bd2229a38fd23d24164ad48fa4595a5ee09321bdc37b09ad11de33c867f0282165423b46a18e3e1a82276c4e309d91e9632d909909ad1dae1b8908a8eb307a447a42ad9ed20ab401b442595ea1094751427b879209ec064473580660eba397cdbd07a236ea38fc71f1b7e0f7c7c8471f87c20f6c6dd46e39e9a38340928ef88d6f3e0c8a58f5e8d5f015c1d746a19b823e4c1ee8f9c87a70f4c6e04477888a11da1e9cf9307a63e62331c23124bd09e613c919e807700f401d8002830f034c0c345f79b9237f42ea8df680033cdc0008e508bdf038c5fc45dd8bd2457a2b3c0c722f514e697082c28a23197c53144ed91da13bc40144df8ed220d224bc4971b59132628d851713e1125e45783a10bbe4bec879805109922c9404b80b501ba2bec24b44db8bee275215cc2b912ad12e64ce8517134112d635b89b089671e443d09051250a4aea157c2af13cd1226250809106e61442209cca10dc61dca00bc0171326005c9438996861314a460084a709b50ac686d80970912156a088c8af1b5a314408281070ed103be1888e6e80bb020403e8d30802f005c02e8a150616206202ec0171379013600b8a070c9a19943e090c5061101266d683a1164a074c2644017809a012402e8017023a14dc32686650f7e411c3e0872325022594158822d0cc5005e00b80ef0092044402e804d0092047428c895d056225d2088d2370c9a19943df90472502137c5c1405d8c9a012433287c90eae1efc823805d250224bc4d6405d809203bc00b92370222193433287bf208e12cc3e090c5250225fc41f8515051a42c44fd84bb096a129c6008c4300ba104c2ae8a111e42219a259c64d0cca1efc82385ee822348dc088864d0cca1f243ab892f1b29044632186610d422092077c0490222193433287bf208e03bc2f741118092193433287bf208e04449408a0a8223193433287bf096612e4146811089bf14e44f7436d810201f412a40498092193433287c1218a17744a940ed977e02ae3ac8be08093005c02492371bfe193433287c70f7e1e5435c904701da26cc0558515138215a44da8c811e423004180807508261de2076cff309bd012632686650f8e0db44dc8cd50ace12e425f8eab0221005e02686af09da005c02488d0802f193433287c101da005a024c64d0cca1efc82387c1218a2f846298f7101fa1d6485892811509005e08e8895115a012400b44ed89da226226dd12b09b513b662980fd09d91ade28b89b48d5f45d424f864d0cca1f0486291f3241e131a2f7d28113dd17b633085ce8563193433287bf0e6a0a3415887c90eae1f1c35c87c10e4608b419f86110c26035c2f785ed10361ada2fec96f0a2e25ca00bc0170bf9198e32686650f921d5c3e386b910120cfc30888c90c250f9617d92f907ca1e1a2eed24712d5159e4058b2a89f70bec1f244ed8c9a19943e090c5216225aa26fd29113750f9614d821b21263ecc01140a38bbe46441fd4091894249ec3d2404d814623dc051804d09ce27ac02684ef0146273c5f08381113a3dc45068091140d028e05188e30146013427784e709da2adc26f880511aa14a42538ad109a20f9456744ed809a13bc05184ed1ee22612276c04d09de028c5f0838109da2b042b38ac489db2f841c0889d15ba33544c743e596721efc82387c10f4217e48cb91d520960fdc27d8c011591028e32680a307ca19943df904710da23ea1f2c0a311cd0db632686650f8243143c88be118a60e0407e9051216229ba0e0c8f109d223a2024c64d0cca1f0486290b114d61efc39a828d05620122051c04d01460704273897109ce193433287bf0e6a0a348ce812318aa27ba0e0c4e71365028e051804d09de03bc5f08f71246e21ea077c64d0cca1f04076d0c50f222f84629838101fa414435740a3809a13b427389e5009a193433287c1218a03bc1f24049809219943e087a10ac230bc66a81c10f7603b41b680a316991506326813d0cc903be27684ef1ee203bc53d43e589da193433287c1218a1e4424f8c53098a03f41c090b120a22a52026c04d132601341f2892310320c2c4a5450184361c121f2c04d12f60f9432686630f921d5c3e090c5009a41ac43a92b7171d0f9632686630f82431402683e5146a491c4bd43e5809a193433187c70ed61f04862850112f641ac858919b164e)) (q (ReplayFast.packedGroup 6 0x1fe94e80bb017202dc041807f0b4619f434386d31d9a10622acc55912b91e0e24f8bb1023d1c7e0e581c7143d100e2018e8e8e0f071c0e588fc8dd30a64161460d85ce20822f7c25304ae06b426d45d98e0e45e22c3d16b22f115c668286e08993132445945598a322562298c08100fa094a289c4a9006d13b631e84f6896717ac259416181020582261c249114912e60678bbc896b05d426a44a5806a3d02251c1d70299127666885292036134a244c64d132d11c6408897f167211c440587c688e320444bd4467931a144c4c541538c9a054c0a64443828a263a219c14515ad108600882fe8447088c24e441b8be616721d5c38118810dd62f8865286e7230447641d5898607521a9c03310ad07762b881dc8687128c8b4415782ae1b7a19bc6792136445c0a0846b119619f40bb855b0cf609ac90383450c6e18ac19b82c30df20fac6a985ab0b9d0d0622186c88503036c3c1414d829a2044140414d829a0a040078811057f4a1c50342bd88e6184a140c28112fd08de164823685030a0459c87c70d721f043c8897b0ac241444b787a10bd61082140c00f12ed05360078a0a81d73234653820117b9003e075800f04420a040a686430ad22e240af8395044a178444c841b0d7a48644838141251a07240f0912910fa308c89142b98c8619e441484a118822ec442642818442003c0a6856901d6160c90c80c50a3e314c07e84b9096a0ae42fe8d4d238e0d4c39881c31009089633c882909421dca111c04f044908860a68f710f5106ee0a584888373127c298414d81d645d409bc2e5107d012e2f88a14801f003c7b888f0801f012c00780eb0cc205342f0827f215e308c0dc81370446062a0dcc04b029a09fc33085e1215e308c17e80eb0c86088482c867b0375062e24f83951075031643b8c5f18820dcc062414d829a0afc02580eb245e0d0c4179218829b012c34f80eb1a2a17bc92785530ab61f341a583550579012e15f80eb0cc2012c2f082fd049e095c233919301020a042b48ec317120e546118bd50681012e15f800f01d6012c0c587ef0372127c2a2814d098906e633d82950372241c2ac418b809603ac15f818b18a62f8c5f08545021200ac0a6418b8d3e0be418f919506c2063c37484c709ee433a025c0eb057e062c0b7866100960d0e36486ab225621da025c18b059219ec14a919500961ba469642bfa2ea0886075800f02de0b94276818882df0b240b741bb8bc209f412a82230b9e06ea007c00f01d61ea42b4822104fe057c61183430447178417e8255010215a40af865d0c862e241ca82230d7a380c40b841b0d5a0afa110c34301d61ea42b4800f063208840ee8d1517c21d84426434391564ad444d41b98cf60a5417c831f244218b46ba414d8ad2079442681b903b9003e07587a90ad2190c00785e105fa093c12b815f1d76308c0298baf17aa05341ca83418d7a197440b9365103a160a111c67b043620020a6d273075621441ba914e801f003c330871e801f05345f080eb0f52003c0a6831903ca03ac2b481b903ba213405c80bb0c1217647e0400f81d61ea418c814d044606e45f080eb0ad2077433f8fc70b0e213400788290571088e2b48593072a0e9c1a1834106a2088a1a1c69f0c860794347422385921a7c1b08681106a00ac69c414da2ea1ea4075831906861a7c0a6868d037210cc1118364868745d407587a9063206e423880eb0d3e0b24085855b12360d0a238c0eb0f520c640dc82c90447042c238834283bb0a5c48a41b983ba183411181b915a5053634f80eb0f5215a418c85932142053441f44678bc20bf412784a508ce18b42e788068f5303ac06f88f08d57127c32f91e48ab30b242a2cc53093e0b9c41d44db863e4baa13bc05b006d012e17c831f244209dc316804a894b173c8578b3b10a1119e64a821b0bc20be418f8295109e0b1a219c2c9103d0d0e97a894f1d290afe1a18357057d04de4958545059204da20ac3750db10536980814d0ab10d4e2338b7681d703ac44680eb06a6005c20a869f0c9a19943e090c50c86244417e85e10d62136a1a9c4150c9a19943e090c506a60a3400b86430a3a224c92686791dce255a20ac0eb22e90d4e45680eb86a6223c32680eb073631041a986650f8243148f984150c9a19943e090c5248e0ae220ac15f0c723482140cbaf08664c9a075c353111e03ac1a982810d562762140c64d0cca1f04862886706a6480c26440eb86a603ac3f9847d162d03ae25286690f7e411c3e087a10502178400b82fd0cc242bc1d386e104160d4c5b780eb082a47d2252c353111e0d4c3f9864d08f2029a140c353094a1aac1a984a50502263432686650f82431492387a88503246452a87df050112961a984a510cf0d4c8f947a992ba1aae27487f2894b19a43e090c5094a219c4ae44a5a48e223a1a9cf7106a511de2f0825686a7005c1a988bf194a118424880ad08ee1aac00b8353194a22fc230849118a64d9c05680b301c611cc3d48107020a1da40c9869f094a0cdc1b0868d123a12242c947a99b96029a23bc01706a622fc6528461092202cc07186610b9e07f437d43539ee2198416b80170d3e0d4c17e81c91e2d0d4e33082d7002e1a7c32188951152345492785ef0f52156c5ef83530f9a11dc34789231ed522a600b866105ae190c7df88a9123a310462f858708da) (q (ReplayFast.packedGroup 6 0xf8416f41a7834e070c520864b235a0cf48ce87c70ec6186c3ca841a83430a0c0d082db1f790686003826108ea047433487c90eae0cfc0d0815d0f8e1ae438987c10e462c5c3088547089e09941d2822d0772018c96c88588773035c5c843a581ae210c4228b9084c3075c12fc2831ebd001e14181d7030a1b4c3d483a514120a0c7a98f5f05a60aa41e6859704be289c51b884b108e2924352870f0ea21ebc1048203067e0cec308861301a609840ae85f50f560b7c8c7800684bf0a0c7a982d305520b6c08e83cd0b2e097c53986a907721c3c3d786f30412184c35f80d519fa4b6c68743b98d521c9438788c50405097e29b811d12fa1aa4392870f041201e402f86a90f261c9438787510f5e097c104833f0676184c06a815d089e2e421d2c1d7030a1064369439382da21ea189c527001e0b847b8840485c7004423b42e18cae1b7c63e808884db02cc13685b880270f6403880130d7d0b7e02f912f08190a466298c62846b117c55240138eba288c1dc8013230d08461f48be081eb042c08480f5098908362a4813124ba10320f0d155230505f66098c110d1d010e0e187c10f921c8c8628043045d059610685eb05c6111c3a186150fb6320209fc659259904364028b3b0b8e49ca068c1d103a62322044c08902ca3802044c0d1111611c461891db0cf245d492280891bfe02bc9588558811338040448781112d034608691750bbe190c0688c310d3a41c46ca91db0cf2217c05785591c02022444b9245027e1cfc855924682cb17ac922410d8112043400b8c30821b37fc044889710be380418591750bbe478488481bf26b622da044c08918620346700928724890226044888b1c0249142f592a70396217a044d1db0cf202248ba85df1c02320c6ff8d1f01a215ac08688b722120c042bd885f052a0bc40b2814b0b861562086c5df0cb2190433c8e630ad20e9493e40d18c82476c33c808922ea177c3478e01190637fc32c85c10cda22dc88483010af60a543398cec8113217c04480d08087493415382910085022604488b702ca0432021c7570e2a0cec19f8043041105e60e1817882cb070c8ba841f02ca05e63d787b10f6e1c8c86287110eae08bc92682a704120cec19f8291008704ac0ae8bb90a32010a0b2c551248904360448dff05fa0be442f8d95051e156445b924d0e621e642269244811302246ff82fd05f2217c7008d950ab2043444586711862070c6a1410d9b2a0a3c2ac92972489022604480d180221562044c22706720bfc068888b03ae022428c885f102230c40e1822706721974354870f0ea24b6419d81df060233b4166810b1c7e0a0c73a4089844e0ce404482fe81a3089c19c82ff052a1a2c8ed8569178d022642f81c3052a089c4f2885f06721a2c34391db178e15a444581d7102227b42d188c703361f8408684eb02fa3c8a032c8dd1389009601286f8808f050440a90e903910096012804704620792023c67b004a380c34086790c6e18cc3158635083e17841138593072628b4393873b00c6011c12b87090d5a01142188ffd0f3e1d2c108816501a1011e11a81e4804b18cc79086810cf21784113802504aa327437280890876445c0a086ad05c207843938179240a0c0420581a706262f9c38c85d504be01843b140258d0219e4319862b0bc2162c989804700ca094c604844520ca426c22e80e304221d240648025145a0b84135873b0b7e14842cc82df22b9011e0238065a20a0792023c0c30b161a0420f85e104a63024222906507ee0844384886b0e8e28b4170806508b2011c12f918d0e3a41b40e444ed86860bec87284ed0cd51a8e2e59000869b10c482b834d104e0ea49b090a518bd164e32185930cfe18fa090c12108050d6e00f86a284f32dd47dd8b78830b09e40c24331a45e3cf20c2c185148509e60e58d92829309e40a48021006600d40f286ad10fa1bb4435874707a21d8213cc03504f1052601a814904f3236c0f241498cf600cc01a873b115609e41ad8c770a420b84869814905be0cc455348ab8c6618ac10888d70fed22a632a925290b7190c42d4841837e028a339c67324a62102450c49f0cae2f841ca930e90ef170463e486783d2286492347938d52019a392c1cb04561c948558793249a186c63346eb83864c0c37592d68eb72284534438b85a2196416d4369885a0f3c366875b22aa0da4139838b0b2e2ab223ac47514de070c51948078b82201a42bca3903862a1a041c07d01061102093c12702523692428c4cd127d161e2c38fba909f0cbc0a0484d8d3e1bd241fc1cf051e451a3c4d2910f1242c2267c4cf099a06c241dc82f248520de0979143106b04a472d407780ee4bb2121c2430505208606391368eb31d6447141efa1ea07bc09781231b09067e0cf80c31749207e9ac8c2d04991cd600e873482e705cc0a7921e903b0a6485643fb87420fea110cdad0441205e1f185f11215202e2e586f883bb086c0ee434b9a164b8417740d985fa0d2c06c45c3967600dc0e985c2900b17842b681d10b25092631c8b890491036606c8836900319e4057478b8c221e2c93446e98cbe1ba2193c3270f09106620c8c308fdf310415c818a8d7b128435e47838f06037a35ec6790c8a2dfc92443a587260e9435e47df8be22eaa3e6c48f02aa3f8a3d4c5cb1ec51b4e14185d11ec510669118c6f2415) (ReplayFast.packedGroup 6 0x424c1bd823d0c7e129c440408f83864bd414781031c8200f40474121893e132c26b815109a9031e07e8d11059e43043b68bd703f62c7c5ae81fd185a007c23780b3012e103462983e31216253c09091e711c223942b285f92109021e32b8d11059e4304043876d03f62d740fe8c2d003e00d41ad80b3018e0f2c26b8c53094e025c20680998806087a04bc09701320044372408789520b9c8608d11059e195c29c808706aa149a043d0c11a220b3c32b80868a4f01dc3ac40878a72021c3ac42e78cae3444167852705ce042c96f93568a573c5c2e645279a22149c03b8355010d149e25490c11a220b3c3ac44a98cae344416786410a4e1cec2a3905b06e214ac2548fd28a5734441678d611d163a241f0852a8a8f344416786570a7235847458e8707b214ae41a88e88a4f195c68882cf0a4e0f4c474852b0a7322ec08545278a4e23a429c92df0a564d5c085453985ce14ae6b088351d15149e3508be905ce3a146b083df1d1509ee2d285ab0b4209ec2df445d88ba1ada290d22f027509262f8824889f300c400e90a90e8112a611e92ce892f34441678347068a1adc6018cbf00ed121e5f083e9117511fe6018cbe88ef49b430843d387a61cbc1ef83d91f1d06ee1c593508293052497340bd811231041c084a118be20a433c864518de0e341cd844d247a05340dd91ff0f9e191c66a40b58c1a02d2043c087227e376a043c08701791196070807688bb20dc89f4279941e11748bc878f208e09e428b8587174111765b98517172d10562c7864325aa197c20a803688b31d443d792a881eb1a6c2e3866f071641ca039c3a1092e01cc02a80f4889b128439c80c481eb03d4265404791be190434d85e30cae004481a904f0d6215d40e58727094a41f402344478cf244a499244458a6e02221c2d083070a0e1c4ea422d8caa08b2211c1571141106e0df80fd1b5a003a20cc073001d10365ae881e80ff0b3403f40dd8c8a4162002c0dd0009102e2b48806809322bc024437986f2119457e87d28563123c2e4418b8736062a142c69f0509013e02782b0879f129c295437b89520dea112c64504490ef633e8782877340d404443a59806053a1c8c55f0be21f543eb87d90f221e6c35c91791b720f3c307430786220592081c1c302064932177c1cb0bc90b8603781cb04121a9438742df8396305418342b385b614e2130c47f12d50976628800e8493252c2f48946845b19142e088a90ad219bc851867d0d3a0e9c1ca877305a108ae2e382e08433092491d4215a59e24d20f9c653190a45e20f6c39b18b2015407a41c582f60cfa0a1c0550285069e7228e4b0402355a0d2c295058d068659c87c1218a0a9c2fe417f843e16bc48688d482770c8c87d41358c86446208bc423148a070c54f409b8e0e026a074c68f0c520bba06bc343101d033e17c821906420bca053c5eb19f502960e880a183a6216a030c5e90db501061859250807b0f7c1f08f5720b63d72003c28303ae152c7a982db0506075c2a58061000e00f47a982d305521b4c1e68f630f5246fc08e80410afe3d5c3fa87e30f2e0fa422787151eb2369c1de80d504061d9490b82630d661b1c5f54041910601042b185790f2e1c543948203035208aa020c11d1ea60b4c1548f63014218542bc87970f221c543d786110c26010410440a1a0a615844bd4061800e00f42a5922b03ae001c01e854b237e28943698a29236a492c1e281df0bce462451540418b2e113c06a8c1719fa3d6435f85ab0de62aa47a7403d800e075c14181a100c2172c2e885970082029c08e80d705a60aa40678f1f23f639d47658da701d200f41e68a8f210e1b1403880a1014a340430383eb1eb1033e0038041019d035e0eb82831ea6033e23a833f0ea61f0c59c8a0a814f075c16d8f5308ea026c19f87510ea643143e18b390cca18646e7812f05462a7a020c1a103ae0a0c02082db1ea6026c0988dce813723fc0e18904808301842e883cd0b96068400381d70506029c04d8da700823b2c1e68117081901060208f5707da0fa47ae8f59042a3b2a04dc475038a05ec09a813b0196035c06780d302fe37646a78691009e121c04d413b879a165c09d81a703e636046ef8dd50b4e337c6db86ef0de20694359921716ae07b20f9c40d04021afc51181f30b4e337c77241f399be3b4a0d3c5a50b560aca09dc3cd023a165c09d8d8102b613e41e28dd4827704741e68597081a080435f8a23027607cc0d385ab18f23b4a0f9c45919be305c76e41a7881a1afc51181a68277288c1e683e90276069e63c8ede82771d742cb9182814f05ec0eb82a90c9a0b4c3328f530276373c3e387c908ea03f402f803f01a6103435c8757028a1b0c19d885d02ba22243d5861280c3068400381d705063d8c7df847505b60b4c053806103ae3b8c0ad8f63038a0aa408e8ddd0df6034c0f981a710ae138c55d8cfe834f05344168390822f1afc5118c7880c30a0c7df82db1e6e3b8c169800703ae3d8c23a82a91bba047419f87530f8647ec74b80e9022e08047c282b71f8a059c8a0806116721d5435c8a45038600a4309885d01aa1eaa053c1d71ec6029c19f87530f86199432581a6814f029c6ee41a79482070c54d40a782f63efc0eb8f6300be00fc06981351dc603f40ad86d703be0adc6858fc51f4e01e412e81a71536192c44480a70be6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c155820480a3344434e86550cde17042e290c1059e0dac0058641001a023c1468103129e004401e834723b201941c2812100a2221458992e702350146688865506d60d1c0fb83c925ce02ba01ecd11059e072c860808f051a040c4a780650c8236c401e835500a636a41ed805101c236ba029c3a9075e014c0ce403d929e01940e5869d0c823674096803d00a203cc6d488e5104a0ea2028c72707b60f446d78dab08be046a01ecd9d025a042c13f803d075e36a425e88ec807b024c02d83b304ad00562f583e2802700140098d11059e195434e866f0b82002c006810b0e1a072c6af80af03ad004e0058d11059e190432a869d0cde17142e0800d02160dac0e58d5f23b235a40eb870d1ae206240ea83db06c635bc1e48465023500360e58c5301fa45c438782088017005468882cf0caa1a7433785c50c82002c0068c531a220b3c0e5806500260a94398878d1f36273a009c61b0e15003608588bb093e168496788228017005434e86550cde1904005849f18a61e9407e828b18960bba005cd11059e430403781cb001615fc3cb87332336238a005c06f070e243c94c893a800b00f434e86570f3a121c00590c11a220b3c08580870d3a00f43ce8c75079a198419c8005044e0034206800300ee1f143ac8d60801b3444167810b0e1a1a74320824b00221c3486080bf048e43b2002c077079a075c04d8d5f1cfa39ac72c80d302b600340028e7b0a9213d43818186800b0fac07c80051cee00e473c84510025003673583cd00760602005c03d010e4304688869d18ea0b3c08583550cae1904386800b03ae0e643b681fb036e007c25380988017002c8608d11007a1a7463a8087059e042c1aa800d17fa01441a883cd017e2d7473380c70006033c0728e8b1cb63584094873681cb07a444640cf8e1a02ba063d0c11a221a74167810b06aa0d4405f870d0c82092a05fc3990eda07ec0fe840d0dca007c4244099a1660262028cd11059e042c1a390c111ea264450889a7062207ba006c031180607ec1cc400b9a220b3c0858087007a1a7463a86570c820be400580bf00a20f041e180c7068e375c27c80e5019e053c0068d82819f375c06780c90243065404440e582e205b49aa82f0818f3444167810b00ee23d2028d0c11a22031c17c869d0f3a195c3208151019e01441a2832302d60e62028c2f90cae014205fd0c11a22031c167810b0d3a31d40eb815f1a221a7463a81d72182031c17c82cf02160f3405f82f1027611ba05fcdd71a221a7463a81d7059e042c86080c705f21e7432b8641053a048c179833126aa053c006c5290111002e8608d11018e0be4167810b010e1a7401e879d18ea195c3208121017e03946eb800d00a20fa41e083c3073213e4380800b05e616c40ba93548017086c0058276801b0be432b800d00a3135c31e889105e1003617c867b0d3a1e7463a8657218219041f483eb0786078c1b0800d0c7a129c266839305e1003625281bf036221d40ed828b00a20a94006873122561e342128c8716e21e2456341e39bae0be438086631f660bcc31e84b481cb00f434e879d010e3444167810b0242430406382f90cf6195c3208347068a0c8c1908ebb073205ac1f583c30da2092c072416b8cf6135c26c863d094e301484f86a7195208ec1f7846120c2232a090d0c11a22031c34e8c7503ae04840afc34507310486688869d18ea075c86080c705f21e7432b83cd0c82375c090812305e204ee198813b0731054648b84d8827734440eb82cf06720d54005924f0b76032c0718077013639f472c8d5f1cf639ac0ad803b0419048e31e863b0536135c1f483c107321d04005805a8243344434e8c7503ae430406382cf08de4d541cc8355191601dc04d82491cfd031e3b68bd7163e11ba05fcd11059e238416e810b21820ce411380bf12f6123c2f48eb91d1a07a40f181e714a6296c52b84e10c9e230c86f89750d2a147c0b58be5062e29443a2838922ca472c3d140bf8eda2f5c58f85b0810f1a7401e8c751a220b3c86080fd010e132c485808f21060f8c40b86bb06e902761888068810f1a7401e8c751a220b3c8608381063a242c0479083102e07ca01ecd11059e1a7486086410cae19bc04380fd018e00f404e84cb1216019404781e90e761a841e9845f17d243648f3811b0bd2182c7d08dc307be3e5204ec58b0b99023e471898901fe259a01ec0fd0d3a195c3378d110c8200f40478011013a0d1412385cd017e057c3198356817f0a440a08c82813b3444167865701fa048448590c1018e117447181e90d3a195c33780c70e76023c008852a811f3444167803d018e03f4860808f18a6242c4a7845d11c2219c471408f9a220b3c04280fd06aa036c04e83b718a6242c07e8c53129e01dc41d809b07fa420a01ec0fd0cae344416790c1007a0d5405f812100ee242c4a788e1011e082c09188e525ae1cc4389875925b1048e6888345059e11bc1459355249a147c39590471f760f8a05fcd110d3a195c33785cd0bc21fec10580fd059e048448591e7102e1e2a01ec69d0cae19bc01e82e30b9900f606380fd0cae344416790c1007a082c090845d011f253c47081c3017e1cc492388e2807b03f432b8d11059e04844a792f50a16019409188e1011e070c472813b0c7a135c01e8dc48277195c688869d0c8219ec17c90bb0276) (ReplayFast.packedGroup 6 0x221c05e87cc8063000429a402f8736127c51e8bbf22562c54017803307362efc24f8a3d162a44ac1c6801d001a00443228d29013200c42678bad187a0d7c45f84c88133127c452403387d20f140068033013200b405c816103fe0cd41a28f6a813300345df83c30066021c24f8a3d09862efc24f8a3d00220fa41c68693029a00c410d86e105ea1a140a7879d110e482a043d0e3191e308c2cd824c80672efc1cd849f147a2c54895802f831a05dc61e84c8803b003433d8bbf0cf22f8491c8141065e001424f90d5041e202a006c49f098a127c0068b7b003a00f4629401d801a023c00e8011093e1b242c1846b005e037c1e380330cfe19f433c833725ce232c57e84c50a62448c0bb84fd090a10ec0ac855a80671b241e3865f093e19140d88d2b180607c40dc402f8b061b24235800d011e007432f849f0c8a2efc10783c110ea19f433c833725ce0264263400d810e0114006814d0d922f841b8849f015a083c62986450cbe0074047802f07ce0fa400886f9068235d409980330d0a156c90540ad801a0114047882701f6047a006c49f177e178c5f084c707460032017c02d00fa00bc0e6863e801b00441b6808f003a197c24f84d718920dc428f846b25be0eb4006867d0cf20cdc973879f049e09c446581770909003624f8645001a104a049c057007900ae0158222811f023c7b880250cf219f424f8c53098a0e5491c814101264c341e48c49066e026646584352245024e24f87bd2619023e5f0801d093e04d40c54087800a007432f849f0c8a01142d1807f059a0b0c33e81b7023d0116629849f09ee2f8401ec00d021100ce2b988750057007c2b8401d97c22f8c14c8297002200746298109023e02b405c816f1de1007632f849f17c60a5c14c801d0db200da00ec829016e1aaa006c4ab0532007401580310cbe011400590f9041e021c1f4800d056a31f4019869f02160e5c7b8843518060a140a68325058e2d0c0fa81851efa3dec22488188067002c32f90f907d2003463e84ab041e011414c80310cbe0acc7e7400d801600740188045001a1424085400d801a002c32f90f9076a12ac10784d50a3e01140858397073600cc20b92330ee24d7a019c14d000a482a006c00b0956083c022810b0c8a0e6c01e8033001a42a496a400d8392003438e403d8c8a197c255820f03361c7440e400b801612ac14c801d005600c432f90f906fe0d4c64f803d066e023a01ec00b06a6197c015801d00620dfc87c846b193e024c022810b053200f426d8c03184a16341d087ef120e004406c85ef119619f45ea855a812712ac14c80330cbe4b9c047c135183900f6022800b0cbe43e41a9801d193e042c25580930056300c11682da80170114019801d005600c432f808f0d5e43e41bf803d003a191432f90f90a8a00ac018837f095603c414c85a90a7e0b1c0bb800b04d61bea005c65f0532191487c84ab0a8a14fc16385a9012600ac37d8bcd083a0d1416d935d06660b7400580991da21bdc781409991c2072c20b81d880171b8c093800a812712ac14c86e9039214fa047c643008a007414c802b0062197c08583a121f20dfc417803d06ed0116019801d005600c432f8787008a02641bf404589560a6400e802b0062197c26a8a6121f20f9c1f48045011e1ba45488c03183204cc2c68585082a2f1c83188ca811f00ac018801d0a1e0a6404792e124f1023e022865f21f2023c321858525aa111c0e4408f806200740ed80458cbe43e41f483bb0956298426a802b00620074287804500661e1c08e80f1011e0b24189852501260adc0fc8d0b016609a417b80970d2e001a049c41f06260f3414c8031152205dc0038227002236cc05f8d1b04d617ec0d34045806200ac0198787023a03c414c80e7003a197c15481bf012604cc87c837f08d602641e6850f07d20c4c29280af152205dc02240bf8bc6095c34c80950b35011620f81bf0df6076413580c90196036c0d38045037e152c1138f9f011a346c3668d8f2282044a057c1bf003a00c415b81f91a1602cc13482f7012e1a5c2a540998cbe43e425582990e6a0d4c01e8d2c812706fc047c2990dd200cc00e803100561e1c32f90f906fe11ac9a292e3078a185a043c3c321f2144c26b4077a106071c4a74065a3fa0d9202dc65b06d5014e1b48bfa80a306ac12d400d868e4234973400b9b1e04c47644005800a002c032800d18a63444167805b2182023c470805100de1a7432a866f09ae16ac029869d0caa19bc2e08dc1092e085a029cd11059e014c4704065801a314c25385ae80b7344416788e100a201bc0068c531ae2014e272897080a31a7432a866f0b8a25b2009c5ab0ee9003668882cf0caa1a7433785c10b8a190408588bb0f6a0f242d585a1002600344ba92671a2225d416788e100de13ac35b825108fa381a006c5a102161f745f1805080170014005869d0caa19bc68882cf0c82229c006849f09ae1354629849b00a30424967803d866e0792009c6790429003634e86550cde17040448a63055d002e8608d11059e001432a869d0cde17042e2800b001a042c0098065011e0a34081894f007a01441c2880100ee1812028c0050026430468882cf0016003416f808e807b1a7432a866f0b8217148608d11059e0dac005800d011e0a34081894f002200f48ec81cb068e01443968ded1b0e)) (q (ReplayFast.packedGroup 6 0x1f64c2830b22160cec3aa86b90a76184a03dc9cd0063274c0848005006201ec527811b143a29a42f891090eb60bec14a928312f501ee04e807a806300c404e803100f7266c08981090e36379c4d740318236042403d8031000a28c2018c11b006201ec6fc8a2e80f701f403d89850b2e040c536810882070424149880320aa2c94457821881a7068c4e4407d82121a6c03dc103011100c608d81130212190438d803114622ad461c869b00f500c62f8864f021244243088301061e0c343d787b10f5a1edc86287110f36411c3ab8fbb067e261432c829500620a8c30d859d03be0b1a018c53d00fa047c2cf820708ae034c0958030823f042432c81df0349046e3278109023617c44b68121024626149288295060218440e187b108ee00a438892d9023e0822091c1130212048438d89ae824325b408d81210be2042430881c3130a1ebc3d887ad218a1c4482392d705424b647378ae50516077c18091d2824325b42f8864f262a18440e1817908ee145c28e80fd15e2317c577411f8256077c09f88e88237193c0f485f10c221ec43d6879b208e167c7dd83b50eed044e4b68111135e1a3433f811313961a1478b89550d1a042433f81131396274c2ef86851e2e04440e182830fe647844c285a30236344c2c4848f0fee3d9208dc1bb0ced044e4e989cf0bd6072c9534111800a0422086c47b12e904264e889d3250e273a081c00d130903ee535841b028902d62ef886904ba044411083a1016903e60ca818f090610f41628c5681ef118c35a40e584262312068c5c726a1029604490350809028617d85e101ca028487383010cf6022481a87e513da412c44d40a185f619ec2f080a1001e03da050c0d10296029410d82951d6a19ec05040a581a20a5475a867b05ea052c05285b105f61784127825510420a02068c0d103a6003c07c40d181a203e617d867b0bc203de1dc89ec81a33ad406887690ada18b431c80e5052a0bec00785810b0a0d2c548832b06520d4c1fa91e481a30a5475a867b0c86034400781d10a8503ce3d082eb05122d92068c0d10cb21012068c2fb052a3ad433d85e10c8618fc0798b630a2e2df425784ad01a2086c37040f3852a3ad433d8643021a150a072c0db01ca074c20589ec81cb19ec14a80e50ad23ad432182ac81b703942b482951d6a19ec32180db0a8503c632c935081cf2c743c3856d0b1e00642c840e583a20772012c0251ddd00d614a8eb50ef200d429140cf8cca192c59c80cf001a2f840728a471546220c0c58ba881cb033c5f0838118a603f400686650c32185459c80e501ce29142bb87970e6600341518a2881cf039459c897f1106282a072c0cf167248dc15c89fb167208ca06dc1d31e42003a06cc3c50c4e4c32067cb39011203262888244818f0cfc19d822f02ba12e205fd287119d02f62ef92fc81771bac4d5403180622e4205bc0310a6502ce0188c9a815f14a465240ad839e352c8cd40ab8cca1f0486291c3134102a61d29194813305ec4844095a6a20222048cc7b045232aa043c38d0ef1020650985eb142d01f6031805f040d01ee006808880f3042c3228f0e806320f4419807b00f2176c2f5802d8f42019a011c023001a48dc00e80ab002e21b2011c08101da178c5f0801d004610dc218840f21361362011c00d003a02040768c53012200c4297802300222f8c1a1807d06be13b4054852d012a03245f0843b010e03dc2f1801715c60ac4016856f05b23f9c6f083e11fc900b632d8c53003a1914967802d212a09b2018c08117c210ec1a180ed18a60074006849f0aaa135401893550cb6065c40483e51035024600680870102178c00886450882418440940878cf6213a040cc53003a00345f092130102005c600886c8103003400b920a806f0dc4908403189b21dac26a402d801a004424f86450cb622d414f81af105500ae00880f7003a3c5c36e401d913a00ac006802d08e22f841cd801d02aa123c16b86a2805b314c5f0802b073600c45df839d071a007408480f1012200b45d14033980214a4208403198a600745f0839d021203c4980839b177e21ba016c7b5029900ae5f0801d001a127c002865709ae0fa41688674803b2f845df8031029a0074002802b089a21b2015c02d071a127c51e801124c61c1410d8784803b00b41c6849f147a0044019850118a611345df8031029a0e6c1c0801d0022127c322820f006e135c26a802b07d2147c342879d04f100de5df844d029a195c436403380620e3444c8870806300b41c6839b093e28f400880311bca1c12018c01d0736127c51e86451732195c5df844d073621b4238886e805f00dc3498830805b2efc006802f259200c40168567010d00b601792c90062314c5df814d073600340088033005a020405c80bb25f20264304863b000a32d48058a0f10f2234c8a48862806704141c6849f147a007400687870d26086c3fe803281334af46588d728067462458f81bc8063127c1078c53006600c41f6802f25920e6c24f8a3d001a02640568567065e22fc29a40ad89f6076a04cc10500620e341cd801d093e191441484530f9d00ce018802f07363e5c2e54031873600bc6958031177e0fcc26c813906ce15342494031805e127c6298631071a0e6c00e8645093e21d432b802f259228f4006813307e634a41f884d908c20b2c16983490062) (q (ReplayFast.packedGroup 6 0x275c4fb842700cd00f602983cd12e627e41ae84ef0cce1f043bd803d009a278c87b8ebf037e00fc30e84c107020e1c05189f2807b014c4fc835d09de199c3e090c512e604746298be117c603f401e90b11315014e0228d5300a627d401c8973079a047416880df021601344f189fb09ca17c474a915b1d71014e4b980450d36344c17089f2808b00e490d921d00a601144d089fb051e0224182800d12b605944fb4045808a014e01c89b5131627dc8dc89fa808b01144fd89f100a627dc4fc8659007226d44b985eb00aa0b3447792770a321d443aa89e300b21ae44f9907502ae00c202ac2950581014e18089f713f617ac4b98039136a0cec92880890ea21864862831d0545011606787c90eae1f1c35c8039136a4aa44f8403980aa27c402289f700ca00e403e8057043e1bac5e74045811a27dc34f8039008a014c4fc80cf0f7e411c3e087a113f619ec14a82f9192a0c6437a820b08d20a245ca408d80ca00e4022805313f2033c3e090c513f619240a681bf054202ac14582f9192a06b4612817280fb019401c804500a627e406787c1218a01f451d92d7160901f6032803900a627e438f922a80cb25ec02989f9250e27ea01cc0650d3e00e4041807d12e5020e003882480fb011401c80650d3e1b541648c95232a0a5433d82fd00a627e406787bf208e1f04862814d037e2f2c11d82a702da0374054891301b603ca01cc03912e6014c4fc8065004a05340df89fb0c9202aa01cc9f3008a014c4fc80cf0f8e1ae43e0879113f600e42f184b313ed019602a89f080b3072c352405780a627e44fd8649015606fc05a814c80ab014c4fc89fb0a6e015401884e908fa029c913405581122efc2644053a1820112026c0ff13c50116002804513f101260e981d10bc2037469e832710fd0116026804500a601242fe80fb11b10126024802501fa48740a2846680a70224012803e809b001c02289fb009a022402985af11aa00fc14685df08da2f3c18389f680a7013410f405198b22efc07e8419037e0682026c045009a48dc46c404d808a03ec91b85fc808b11c44f9403f9126278a01cc14d02d2233a013c2a90099004e1ed8030800f00e434480130d16190c003802703ae1a6400f8253180601142cb80570c82191466b8bc51956324c6618a8d19c217441e68051199625041d88cdb19a600fc67b810f242e301c36392da80a3165c0098641078a333c2258273182e1d9408e86b305ae0aa4462403f8026190c322811d025e11fc603403980ae004c321803903ae06b411c82271832016402a8cd7178a2fcc6658c07085a0f7468d812f19b500e60038027802601f45e240078026190c32080070b963382003c59700ae004c345868919c2335c5e285ab0b4e03546678ce507ae00e40038bf3007e093c6618027198e30841328167016e04540598cca807f004c02b8597178a33842d58ccf0b4e339466b800717e600e463d86cf0c8619040c2814d022e107c02b801319ae2f1466783d70062165c1f783b119a633dc1b7875f15c24a1c20440078026338466b80d5007231ec01f83d70c861a2c34186410c8a1a240428257000e06140a6841f01060144048826f26b2022407c806480a302340f086cc8073004c3218641013a0fe402881d7199600e45f9822700a502ce1d88cd2813b01641fc407d80fa0804649407d802631ea02bc0cb00ae190c32087d100262f14018801307b2333a02bc04500ae190c3208d7e80af2f746a083c50d161a0c344803100fa027402b88b902f90276321864507ce2b5203ec3df1a31004e009807d013a0114310862905860d145694013808a189c009807d03be0aa404e83390c8233e41a28355059234246398c3502ba02cc47c8119019e45043e386ff0e26332410340b3824a2f7203ec0d90c86034c0eb809d008a190432280b3030a128c238885700fa228c044407d8c86190401885d100f9036632180d303ae190432282d718fe061404d847110ae139c67a40d3813a09f440680450c86189432080cb0062174467c82d701a61c041e48499235e240a069c645199a0222065c0450c4e083a059c6430c82189c646820f0ba1027606980b301961a243458641008a190c312862704d62f6c2fd81b51456027455984d081a702cc41080450c820b4c67486430c4a1a2c31186830d12005c57180e926b2319451540cba4621904169864303ae31fc23a808b1962045c1858ce8816718a4059826b0a1902ce5d282a9008a19045ed82870196034c06c80311af631cc69d890319f216cc16d82b71a9204746848c35089e099405940d381b2027632086430062174469d8bdd10c203aa022c6430c82172c022407d89c6350203dc5e90fbd012e3dd8ba6808b123c6a480450bba2832022c5e9009500c60848005135e01ec4b6810900621a6c689809d13961a943a887af067e307c309403180fa00c4429808902121904069807d008a0222018c111135e00c403d40d3877a168a018c031011201f4089810901a64d6c2e085691cc6016442a8b1d044a146c3f540d3813a00c44e586a508b102760898109037e4d6c04e4031821201f40188b4f0112044c06989cb1cc615a41d083a7072a2d0411287e881a725d45aa81cb0d4a1ebc30885eb16a101f608889af00fa274a04ec1cb139501f64c2830b00fa25d404480d30fe6128491d91df1395) (ReplayFast.packedGroup 6 0xce00680b30612033a016c00701662f8424f83a118660e5426980ce801b02cc0068033019d00360039237000e2efc00680d30002157c04280df009602b4021400d800e02cc006867b005a0154011402d8166003400380cf09420144069802d060201ec02284c509ee021a022c00101a600c4022851f0fcd01ee0598007001a19ec03d402d894219ec016800100f73bbc011402d98961762006c007001a0314067400d80ae001c0288bbf0062034c05b8001072203bc0068042800f0094059802d000202fc05b85690102032433c8051011a0154790807b23720c6c0218301060a19740038056811b02cc0168001017e02042ef841f010a184402580bb02f2023403d402d80a200942f58561017a0fdc01685d6817b02cc60080c8816f02dc91b80bd01660324012848f1802034c2b285cf00620fdc6358fd1205e0f5481d40b781a602cc59483f7004a02f4016839e8167036404480b3177e02dc2508c5b01fa0e8402580db10820a9a06dc02500a217ac3d9873081b301440598089177e00c405b8001004a0eac3b7847d01b100060008a08814b000405240bb800202ea06cc00114050206000808081a7000450740cf800221b2064c0010b6d02fe0008404817b00040aa40b78002488a059c001241502760008838811f000427940858002258a03dc001137d015e00089aa80a3000450b404b800225f2021c001132900960008a12802f01ec025400f981600e2000c001001e022406c84c8801f0004044923701a5000600780d3246e00040698017001e00943e080cf09121992012d0c50e46107c4b28a15067a28447f9835912fe015c33492d723d2265c02189ad041632544e04017801e034c0128017011e0004064400f80a20b9402880d30cf2005c777800f21b20f3c00b4051800208cc01c4001800202fc0698001007248dc28a928713d500060008511002d0006000819316721f1c35c87c1218a1c8c06980b300a24a1c0e18613085e08bc1538473010a244c05e89dc80a302744b08b390f7e411c3e386b900a102ce59c87bf208e1f1c35c897b00a3495c93a851f08e6315a000c69f0002027459c87bf208e1f1c35c87c1218a037492b842b24e9000634f809d01a619ec17c8521109a003c612808d0b1a234402881ed00024654059814e80a31a7c11b80011882014204ec0d3016e00942f082fd013a02fa05bc0db250e2ce43e48757016d036e069801701b64a1c4668a0c81bb25844bd92d71351036606c80d3011e2efc000865f0d7a1062047cbbf011d03660698f7101a60364047c08f00010366069800f16fe20a433c80d90002309486c84de81b3365c069c0d308e2282a069c471057d032e45e8038816f28544d491a7137902d6695889881670c7c1ff40558bc60152057c455055613c2055c011003d02a65368038808f07dc1f78030806b011c47f4007800e00d2053c0070779028e0038378813f001c428409d800e23da04cc0070b29024600387fe811b001c236407d800e3072039c007268d019e003862e80cb001c61c4055800e4162026c007036d012600390ca804f001c6824021800e0df200fc0070d1d006e4cf80ff12d1000602a80270cc2000400d801f0092050c629401f98a6015400f80010285007e33080230037006c0008055037e013444f401b800201cc0134001804e48dc02a81bf004e00c400d8be1072a162c000848d002e007c01084e912ea01941f08ddd0cc60d3c1a281990e0a268a032c58b0df2162c2c6800706ae3f72010c02700aa2f842c58001091a40dc02a81bf021a447c447401f804e01545f0858b000212340188deb1ff60f847ff4001802e009c02a8be10b161984024869f032622fc04f81630922038c000401b804e007c00d8021074e06e202ac027001e015443485ed07f5015e22d897e80ab001c013800f0bbe005c044802508da12740bf404d806213bc0e0402788e20134013898e809b00c4026805500ae11c443280650f82431484190b1131d019685f910c80ab11c402a8067009a314c07e8eab131d0156032806708e20154026803109d2317c07e80ed0865019e03280af0111019623882af00af11c40268c5301fa110a02ac4a308e20154026808900ae150456d405780ae013402a808908e2263c01884e9027a42fa02bc04d00aa0224238854115ad01562388a0b009a11c44c78a07051a2ce43e087bf208e054c003873d0c921a7c17e85e3010623dc4d280391a8a339c18884010ba61412026c4710cc217440268a9f16721efc823805512ea329428f925712f5015601884e908e219842e8804d153e015c4ba88bf08e6015202bc03108fa0156053897a809b00c433082d7065a2382022c3911f7500fe02c85bc807300e401f89f8807b11e40184039807a011494e898b007227ec18580450d360cec88587550a3e1ae415e8552807b00f44774041870e00c201fc9fb250e27da01cc039136900f608e803d00620104026803f177e05340f689f2807f00fc026803d0082011401889f313c62ca47f984e707ee27d45ac89f6809b11c4020c04d13f2256c01e89fb0062011486689f50c9e00e44da89730be21e4c02089f31316014e2e380f0809b00f4018804513f243344fd8039136a27d432785f1009a26841828b0101321d9a026c9f90072011408e803d006227ec86689f50be203d44f9869b0106)))) (q (q (ReplayFast.packedGroup 6 0x5c03d8033910a1362008c0b100210076015807b0ec200743a380330e910046015801700e211cc03f810b0022238401f88f2802f001c0538016802300ac058807b002201cc003801500ef253c0294011800e00ac00880b1026e0232008c02b00ee02c42f1808d002202ca03bc76123a21c62027c07b0b4a03dc02340058056001405881cb131e46e4503402f805602c4045821d01790056015810b018a089c00a802f011201cc02780cd00a7010c6b1404f83ae152c73a403d80723a52017c089005623840e18015044e042c038802f00a6075c0398e74805f14dc4708227002a00bc08580731ac6013c0e182a7218a1d4439886b90dce00f4063402f8112025c014c515005d005601a802911c2479c00a861102f2107c1b940298052479c1138089019602d484180770086303445840299216089c03980d7102e1fe401440d791c20dcc20f83e302f23222069c007012d02160bd80b880af02a42ab4055812e0aec4f7403180aa015c01680311bdd01566f8900700aa403a02dc05b0b6a021202bcdf300ae4022067c007019d000e069806b0005034e0108003005604cc05c40d19b16011477a40cf81520222013c09b1eb900160028026806b00141304001806a0002006c00500190076002801d0001014e0298000819b034400040a1800a0282065c877000103260028d2e818b00141c540c3800a208205fc005084101d60028074817b001423a40bb800a456a05cd35d000102de002934e816b433400040b3a06a0002058c2cd000102b6336800081531a6c00040a78caa000204fc0051305027600289ba813300144e04097800a26ca04ac0051371024e0028952811f0014197408d800a066a043c00511cd02160028a7481030014490407f8b82000203dc5c5000101ce002828280e30014168406b800e042a01dc0050506075c7ae4017812a0002001ce931ade0014000801700fe0904001823f00f6090c7578c0f00760334038806b023a01cc81a819e80e30014000807b00da171c00b84a50b8a456c7598d031d1201fc1188e91035209040018821044e1afc36087170d9618043d385ad1d59005e73d8e930002001403d806d0b8a171c003807122b6072c00b8eb280ff00141418e9280db001c036808880f73abc03d8ea700aa35ba03dc0051d6235bc03f807b10423a4a03fc00700023ac42d58e890b8201fc6b7837123b245b203fceaf1d4a01146b7407d8456000203dceaf008a01547528bd91d4d0126002804880df0014000808900de26ca03cc00505a200aa038c44500e101ce098812f1ce101c64ba800100ce01be9ae817b0a0501b663e800080cf00144b5405b800a17fc52e404d843616c2005c00503ae045c141800b000a075c08b825e809312045d24037808635c2017c0a9000100ae0008d53004100160028000804f072c4dc4021800e022200ec7610c6617042e286550e9200c43a5834d028244a48d885be8033006400890e70cbe0b1c1a583c5019643e478540198cbe004437e8fb306560bb41df40078002001c629400d9416263c88589b8801701747ae4007801a195c00388bb003a0064002849f09ee0b440e487b90b9a168403c4007803a0064002800d000e002c34d86dd0fba020c015852d065e0522005c49f00421dd40028019000e008405a8105020e127c32b83c709aa002c0a3806717c1002e24f865709aa001400c8007004202d41e38787079204140838011003a0034017832f25ce01f40138037001644ac5f085e3086e095201bc0c3016248c404b80988043127c00e865700420d0c9874021803a006436e40078032075c082849f023a195c002800d0962008429b869b26a2354c5f08873000e1f74099851f0a5a008c26b82831e164d1435b8407011e1df43bf8a230dfe00dc23a81172216022a01bceff1612060c7194021806e00642a58020806f001414140218032075c082801d0cae003424f872700b63d740108049009a02e406b87ec8043007432b849f0df63dfc33684d509ae11ac0108be108d6007400c8005006e10c421c8429003e002c17482fe80b700640eb801d00b61adc02ec02d1b4d016e393849f0cae00340398049009a02e402d8786803b195c24f801d0f3a084426b401d8cfa007400c865703ae0014141849f001a01743e580731efd017633e801d0032195c0eb80050506127c006866d041e01cc37d40198846017432b8d130b8215a402d86850cfa314c848858f0b2209d400c405d8cae00142118d130b8215a4342867d0d0e314c073859100ba34da006cc5300022f84049800d0b461b241dd83e9014d00f601e86128037006c472406b879a01c2018c3d50061015e1eb803080ab0f64018405187ba00c2027c06b0061012e0368030808b0f7c018404380de00c201cc4e5006100ce1e88030805b0f84018402589ba00c2011c52900710086010809e801b354403f400b9a3a14d2003c04f1129000600680070166314c5f1849f17c2196c07e8381005a00040198bbf01da0d0c01c809d00a2008c33d869300ce22d4005804b0aba009402190b10ca20a34395861f09fe31a2011c007016600b40008be10702015c01280450046021441f804a808b02cc003800d0066015c0228025005a00045f0838118a603f432d935700960a3c2be808500aa02040d94045800e02cc01980ed0686003432d849f20f9) (ReplayFast.packedGroup 5 0x2622004c01d004600bc00480031f12001c2f8864f0012000c011802f01fe072c04380171fea147400d88eb0cf60bec2f180b301110026011802f01fe04040e58009132e027c32785f11fea14744c08007130e027c0e591530f2e022428c87570e5202a404180c712a100be18180228013008c2af81cb001203040f481cb096e45c43878202805b376c05d8e0e805717340364023800e25c40038067005618443db80890a2a1d5c19f817b004500ae1c7897e804f01ec03640238046015a00fc01f054e12ec25f8f5f15d63f2a00fc00701121cc486286b90ea2184c19f84730109007600389ee802f001c00a894e8027001c00a89588023001c476400b8152020a004c3832335000e058802a8003001c01580010012005c03d807f0b2e0ea402780470b56000c0058011002601cc83680c90186122c133822704b244ac00e8ded1b9217dc07282ab1b0d0076031802d2046400c7d6901d035218042ea84550e4203943a6804b0c060c543b140139ba600b47e440119f2200b46dd400b8006005c03d807f00020ea47e5802b002e01ec000807f0752013c00190270012011c2d58f9304c640846fd80d500be113c2cb807320da0324061848b19ba089c80281a92256407c30085d50e4203943b1874d062a180a001c02b002e01ec004807f00020ea402385ab009e002c00180511bb63704707807320da099c1138dcd225606a4702854f269a1802001c02b0016005c03f807b000200241d480470b56013c0018fdb1c0e3e7481c906d0192030c245804300963364807912b206202bc068400b802e01ec0048013000612f40374001802e01ec00086350c6e00742d580a3102900060158027000e002400b807b015a029c010843f0aa61254000800b01620644047805b006202fc266801f016e178c048827a80170004003801700f6042c0248015006601dc47040018056005c0138021001202b42a9851f02f60004017807f00f6004400540018042001c00b807b00fe042c02480150066253c029800080670084013802f8bc602fc0594027800e02240158027002e01ec004807f015a05ec2a980830016147c008c02f03ae01cc008803a804f00ac00b807b000e002403f80ad00e2042c02480150106075c4a78053005602c4039809b004e004602e8f5e8013001c00b807b01c2002411a8032801f25c401f89e6801300ac070801700f602b4045845f001207ac0418011011e052405540098056005c677807b08e601fc0bd800903ae02347af80451b4d0026015801719de11cc03f817b03ae023400b807b01c2221403f8f611eae002439a8f5b001e141c77f816d1e15023628180bc8117)) (q (ReplayFast.packedGroup 4 0x8c040800d00da01cc48081c3003d003e000806d00fe00140078039004603fc0358036800f001c485400f800e27a2006c007127100260038b848003001c004802b001e0004001908311e6042c01b4001800e000404480cf0019003e00380cf001200ac00089e70072009447989fd000600362ab851f0019002601580cf000e008401180010ab611cc00781cb00821f8a002c0cf000a004c00882a90012178404c806500ea01a2004c009002900460048011002b001404a4011800e01f40028097013e000c04380350216010c01c8d70800b004c0088003000a00544cb80130022000c002801500c2285200ac0cf0bc244240328074800b00440018009004600544c7800523c100560048a0a8023001c044801100f2004c0048a0b0b2e00ac8848301060a269414a804d003100460038015011200a40084015802a01e4067800700fa00e40098597003a0154182899f0106028200ac007002601f42cb80150086042c6b888170059005606780070bc21d8447d9109060a239417d80830149004e0038023002e0054001801310ce027a009c0170046219c00b8023038601cc036801f0025005e049801b00fa005c00189511bce259200bc00712b201cc0858017007a237a00dc00912bd004e0038012801300242f880230fe2454a009c0130006) (q (ReplayFast.packedGroup 2 0x2e2003c0290041000e03e8001800201b403f8005013a001c001800100da01fc002800b14220014185899080170004003800300da01fc002833b0e9e411c508899125022832003c021000201b403f8023000a003c040894700220034499800b11ca001c16a400d800a0004036807f001e14740064011800a) (ReplayFast.packedGroup 0 0x1004e001401080070006034c0048023007e01642398751038a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34814 : (runProg 6 (evenMask 217) (s34814,get4 s34814 0) p34814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h24 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R (R Z7768 u28 28) u52 52),(R u1 Z3 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1879,(R Z6104 u75 75),Z1879,Z1879⟩,⟨Z2842,(R (R Z6865 u68 68) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5362 u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2052,(R Z6364 u28 28),Z2052,Z2052⟩,⟨(R u126 Z3199 126),(R Z7096 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,Z4779,Z460,Z460⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R u46 Z2302 46),Z6580,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3472,(R Z7316 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4952 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨Z2590,(R (R (R Z6753 u24 24) u68 68) u75 75),Z2590,Z2590⟩,⟨Z3729,(R Z7581 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4080 u14 14) u78 78),(R Z7808 u108 108),(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),(R Z5201 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,(R (R Z6190 u24 24) u75 75),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4488,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5410 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6432,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7141 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z548,Z4833,Z548,Z548⟩,⟨Z1581,(R Z5604 u117 117),Z1581,Z1581⟩,⟨Z2404,(R Z6638 u108 108),Z2404,Z2404⟩,⟨Z3525,Z7404,Z3525,Z3525⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4971 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1755,(R Z5837 u127 127),Z1755,Z1755⟩,⟨Z2642,(R (R Z6783 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3803,(R Z7629 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R Z1974 u110 110),Z6248,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6948 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1390 u75 75),Z5448,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2160 u58 58),Z6492,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3352,(R (R Z7191 u24 24) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4885 u117 117),Z618,Z618⟩,⟨Z1633,Z5656,Z1633,Z1633⟩,⟨Z2461,(R (R Z6694 u52 52) u108 108),Z2461,Z2461⟩,⟨Z3594,Z7461,Z3594,Z3594⟩⟩,⟨⟨Z873,(R (R (R Z4990 u14 14) u78 78) u127 127),Z873,Z873⟩,⟨(R u107 Z1793 107),(R Z5980 u68 68),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2694,(R (R Z6814 u68 68) u108 108),Z2694,Z2694⟩,⟨Z3859,(R (R Z7696 u24 24) u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5330 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z6312 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7044 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,(R (R Z5505 u117 117) u127 127),Z1464,Z1464⟩,⟨Z2255,(R (R Z6526 u24 24) u52 52),Z2255,Z2255⟩,⟨Z3413,(R (R (R Z7244 u24 24) u75 75) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z5712,Z1656,Z1656⟩,⟨(R u57 Z2512 57),(R Z6735 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7519 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5011 u14 14) u78 78) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1836,(R Z6028 u68 68),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3973 u14 14) u78 78),(R (R (R Z7728 u24 24) u52 52) u108 108),(R (R Z3973 u14 14) u78 78),(R (R Z3973 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7778 u108 108),(R u1 Z7 1)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R Z5045 u14 14) u78 78),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6876 u52 52) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4408 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5377 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,Z6384,Z2071,Z2071⟩,⟨(R u126 Z3204 126),Z7102,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4799,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1559,(R Z5562 u117 117),Z1559,Z1559⟩,⟨Z2334,(R Z6594 u52 52),Z2334,Z2334⟩,⟨Z3501,(R Z7339 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z784 u14 14),(R (R Z4956 u14 14) u78 78),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1729,(R Z5778 u127 127),Z1729,Z1729⟩,⟨Z2599,(R (R Z6757 u68 68) u75 75),Z2599,Z2599⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4096 u14 14) u78 78),(R Z7823 u108 108),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5207 u90 90) u127 127),Z1082,Z1082⟩,⟨Z1931,(R Z6204 u75 75),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6896,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4506,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6448,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R Z7154 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z555,Z4839,Z555,Z555⟩,⟨Z1590,Z5615,Z1590,Z1590⟩,⟨(R u107 Z2428 107),(R Z6648 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,Z7414,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z5856 u127 127),Z1759,Z1759⟩,⟨Z2647,(R Z6798 u68 68),Z2647,Z2647⟩,⟨Z3824,(R (R Z7650 u28 28) u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R Z5312 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6264,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z6967 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4658 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1426,Z5465,Z1426,Z1426⟩,⟨(R Z2187 u110 110),(R Z6500 u24 24),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3372,(R (R Z7200 u52 52) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4899 u117 117),Z625,Z625⟩,⟨Z1639,(R Z5683 u117 117),Z1639,Z1639⟩,⟨Z2472,(R Z6710 u52 52),Z2472,Z2472⟩,⟨Z3610,(R Z7472 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4995 u14 14) u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u107 Z1808 107),(R (R Z5992 u28 28) u68 68),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2713 u120 120),(R Z6821 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3864,(R Z7707 u24 24),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6324,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7064 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,Z5513,Z1479,Z1479⟩,⟨Z2259,(R Z6534 u28 28),Z2259,Z2259⟩,⟨Z3424,(R (R Z7261 u75 75) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5727,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6740 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3654,(R Z7526 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5016 u14 14) u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1847,Z6040,Z1847,Z1847⟩,⟨(R u56 Z2826 56),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3982,(R (R Z7739 u28 28) u52 52),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4064 u14 14) u78 78),(R Z7791 u108 108),(R u1 Z15 1)⟩,⟨Z1044,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1044,Z1044⟩,⟨Z1899,(R Z6162 u52 52),Z1899,Z1899⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6884 u75 75),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z4422,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),Z6404,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3231,Z7113,Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4806,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1566,(R Z5576 u127 127),Z1566,Z1566⟩,⟨(R Z2346 u110 110),Z6604,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3510,(R (R Z7358 u28 28) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z802,(R (R Z4961 u14 14) u78 78),Z802,Z802⟩,⟨Z1743,(R Z5819 u117 117),Z1743,Z1743⟩,⟨Z2608,(R Z6765 u68 68),Z2608,Z2608⟩,⟨Z3776,Z7607,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7833 u108 108),(R u65 Z31 65)⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨Z1951,(R (R Z6220 u75 75) u108 108),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4534,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z5429,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,⟨Z3325,(R Z7165 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z564,Z4849,Z564,Z564⟩,⟨(R Z1602 u127 127),(R Z5634 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u107 Z2438 107),Z6664,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R Z7430 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4980 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R (R Z5871 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2656,(R (R Z6802 u68 68) u108 108),Z2656,Z2656⟩,⟨Z3828,(R Z7674 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z5316 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R Z6280 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R (R Z6990 u24 24) u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4686,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5472 u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6508 u24 24),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3380,(R (R Z7213 u52 52) u75 75),Z3380,Z3380⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4922 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,(R Z5689 u117 117),Z1644,Z1644⟩,⟨Z2500,(R (R Z6721 u28 28) u68 68),Z2500,Z2500⟩,⟨Z3615,Z7505,Z3615,Z3615⟩⟩,⟨⟨Z897,(R (R Z5000 u14 14) u78 78),Z897,Z897⟩,⟨Z1820,(R Z6004 u68 68),Z1820,Z1820⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6830 u24 24) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3880,(R Z7715 u24 24),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z163,Z4342,Z163,Z163⟩,⟨(R u71 Z1169 71),(R Z5347 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z6340,Z2024,Z2024⟩,⟨Z3119,Z7077,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4744 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,Z5524,Z1496,Z1496⟩,⟨(R Z2264 u43 43),(R Z6548 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3430,(R (R Z7276 u52 52) u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5739 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R (R Z6744 u68 68) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R Z7548 u108 108),Z3668,Z3668⟩⟩,⟨⟨Z956,(R (R Z5029 u14 14) u78 78),Z956,Z956⟩,⟨(R (R Z1868 u68 68) u108 108),Z6056,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2830 56),(R Z6851 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z4006,(R Z7749 u28 28),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4069 u14 14) u78 78),(R Z7799 u108 108),(R u65 Z19 65)⟩,⟨Z1051,(R Z5193 u90 90),Z1051,Z1051⟩,⟨(R Z1921 u117 117),(R Z6176 u75 75),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),Z6888,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4466 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5402 u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4819,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1577,(R Z5586 u127 127),Z1577,Z1577⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6622 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3519,(R Z7384 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4966 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1750,(R Z5828 u117 117),Z1750,Z1750⟩,⟨Z2632,(R (R Z6775 u68 68) u108 108),Z2632,Z2632⟩,⟨Z3784,(R Z7614 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4116 u14 14) u78 78),(R Z7845 u108 108),Z35⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨Z1962,(R Z6232 u75 75),Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4568,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,Z5435,Z1374,Z1374⟩,⟨(R u46 Z2147 46),Z6476,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3335,(R Z7169 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),Z4863,(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1606,(R (R Z5649 u117 117) u127 127),Z1606,Z1606⟩,⟨(R u46 Z2455 46),Z6680,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3579,(R Z7446 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4985 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),(R (R Z5964 u68 68) u75 75),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2661,(R (R Z6808 u28 28) u68 68),Z2661,Z2661⟩,⟨Z3833,(R (R Z7688 u24 24) u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4289 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z5323 u90 90) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6296,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z7039 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4706 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1445 u84 84),Z5492,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6516 u24 24),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3386,(R (R Z7236 u52 52) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4927 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1651,(R Z5701 u127 127),Z1651,Z1651⟩,⟨(R Z2504 u110 110),(R (R Z6731 u68 68) u75 75),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3620,(R Z7515 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5005 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R (R Z6016 u68 68) u108 108),Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6834 u24 24) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3884,(R (R Z7721 u24 24) u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5355 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2042 56),Z6356,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7089,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4749 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1530 126),Z5535,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,(R (R Z6562 u28 28) u52 52),Z2295,Z2295⟩,⟨Z3446,(R (R (R Z7288 u52 52) u75 75) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1698 65),(R Z5752 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6749 u68 68) u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3703,(R Z7561 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5034 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,Z6076,Z1873,Z1873⟩,⟨Z2836,(R Z6858 u68 68),Z2836,Z2836⟩,⟨Z4024,(R (R Z7759 u28 28) u108 108),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4046 u127 127),Z7771,(R u1 Z4 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R Z5040 u14 14) u78 78),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨Z1885,Z6112,Z1885,Z1885⟩,⟨Z2851,(R Z6868 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4390,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2058,Z6368,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R Z7097 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4789 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1554,Z5559,Z1554,Z1554⟩,⟨(R u46 Z2304 46),Z6584,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3475,(R Z7318 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4953 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1723,(R Z5773 u127 127),Z1723,Z1723⟩,⟨Z2592,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2592,Z2592⟩,⟨Z3730,(R (R Z7584 u24 24) u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4082 u14 14) u78 78),Z7811,(R u65 Z24 65)⟩,⟨(R Z1074 u117 117),(R Z5202 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u46 Z1926 46),(R (R Z6192 u24 24) u75 75),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2950 121),Z6893,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4490,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5411 u90 90) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z6436 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨Z550,(R Z4834 u117 117),Z550,Z550⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨(R Z2423 u43 43),(R Z6640 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,(R Z7407 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z4972 u14 14) u78 78),Z811,Z811⟩,⟨Z1756,Z5841,Z1756,Z1756⟩,⟨Z2643,(R (R Z6789 u68 68) u108 108),Z2643,Z2643⟩,⟨Z3805,(R Z7636 u24 24),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4229,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,Z5301,Z1115,Z1115⟩,⟨(R Z1975 u110 110),(R Z6252 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1391 u75 75),Z5452,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2171,(R (R Z6494 u24 24) u28 28),Z2171,Z2171⟩,⟨Z3353,(R (R Z7192 u28 28) u75 75),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u14 14),Z4887,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1634,Z5665,Z1634,Z1634⟩,⟨Z2463,(R Z6700 u108 108),Z2463,Z2463⟩,⟨Z3596,(R Z7464 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4991 u14 14) u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1796 107),(R Z5984 u68 68),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2695,(R Z6817 u68 68),Z2695,Z2695⟩,⟨Z3860,(R (R Z7701 u24 24) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5333 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6316,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7046 u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4736 u14 14) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R (R Z6528 u24 24) u52 52),Z2256,Z2256⟩,⟨Z3415,(R (R (R Z7246 u24 24) u52 52) u75 75),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4935 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z5715,Z1657,Z1657⟩,⟨(R u57 Z2516 57),(R (R Z6737 u24 24) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R (R Z7520 u24 24) u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5013 u14 14) u78 78),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1843 u52 52),Z6030,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2818 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3974 u14 14) u78 78),(R (R Z7732 u24 24) u52 52),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7780 u52 52),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z5046 u14 14) u78 78) u127 127),Z1023,Z1023⟩,⟨Z1895,Z6144,Z1895,Z1895⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6877 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z269 u14 14),Z4416,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R (R Z5378 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2074,Z6392,Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z7103 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4800,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1560,(R Z5565 u127 127),Z1560,Z1560⟩,⟨Z2336,(R Z6596 u52 52),Z2336,Z2336⟩,⟨Z3503,(R Z7346 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z790,(R (R Z4958 u14 14) u78 78),Z790,Z790⟩,⟨Z1735,(R Z5779 u117 117),Z1735,Z1735⟩,⟨Z2602,(R (R Z6759 u68 68) u75 75),Z2602,Z2602⟩,⟨Z3757,(R Z7592 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4098 u14 14) u78 78),(R Z7825 u52 52),(R u65 Z28 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5216,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R Z6208 u75 75),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2954 121),(R Z6897 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4510 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5424,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6450 u24 24),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨Z557,Z4842,Z557,Z557⟩,⟨Z1591,(R Z5616 u127 127),Z1591,Z1591⟩,⟨Z2429,Z6652,Z2429,Z2429⟩,⟨Z3563,Z7416,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4977 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R (R Z5859 u117 117) u127 127),Z1760,Z1760⟩,⟨Z2649,(R Z6799 u68 68),Z2649,Z2649⟩,⟨Z3825,Z7659,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R Z5313 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z6268,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6969 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1427,Z5466,Z1427,Z1427⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6502 u24 24),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3373,(R (R Z7204 u24 24) u75 75),Z3373,Z3373⟩⟩,⟨⟨Z644,(R (R Z4900 u117 117) u127 127),Z644,Z644⟩,⟨Z1640,Z5685,Z1640,Z1640⟩,⟨Z2488,(R Z6712 u52 52),Z2488,Z2488⟩,⟨Z3611,(R Z7475 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4996 u14 14) u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1814,(R Z5996 u68 68),Z1814,Z1814⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6822 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3866,(R (R Z7708 u24 24) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4319,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u71 Z1163 71),(R Z5342 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6328,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,Z7068,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4740 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,(R Z5517 u117 117),Z1481,Z1481⟩,⟨Z2260,(R Z6536 u28 28),Z2260,Z2260⟩,⟨Z3425,(R Z7262 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6741 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R (R Z7529 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨Z935,(R (R (R Z5017 u14 14) u78 78) u117 117),Z935,Z935⟩,⟨Z1850,Z6044,Z1850,Z1850⟩,⟨(R u56 Z2827 56),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3990,(R Z7741 u28 28),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4065 u14 14) u78 78),(R (R Z7792 u52 52) u108 108),(R u1 Z16 1)⟩,⟨Z1046,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1046,Z1046⟩,⟨Z1902,(R Z6164 u52 52),Z1902,Z1902⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z6885,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z285,Z4430,Z285,Z285⟩,⟨(R u57 Z1248 57),(R (R Z5396 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z6406 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7123 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4809 u117 117),Z514,Z514⟩,⟨Z1568,(R Z5577 u117 117),Z1568,Z1568⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6614 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3512,(R (R Z7360 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨Z803,(R (R (R Z4962 u14 14) u78 78) u117 117),Z803,Z803⟩,⟨Z1744,(R Z5822 u127 127),Z1744,Z1744⟩,⟨Z2611,(R Z6767 u68 68),Z2611,Z2611⟩,⟨Z3778,(R Z7608 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R Z7838 u52 52) u108 108),(R u65 Z32 65)⟩,⟨Z1104,Z5241,Z1104,Z1104⟩,⟨Z1953,(R Z6224 u75 75),Z1953,Z1953⟩,⟨(R u121 Z2958 121),(R Z6903 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4546,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,(R Z5430 u127 127),Z1368,Z1368⟩,⟨(R u46 Z2141 46),Z6464,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3326,Z7166,Z3326,Z3326⟩⟩,⟨⟨Z584,Z4854,Z584,Z584⟩,⟨(R Z1603 u127 127),Z5636,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2440 107),(R Z6668 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z7437 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4981 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5956 u68 68),Z1764,Z1764⟩,⟨Z2658,(R (R Z6804 u52 52) u68 68),Z2658,Z2658⟩,⟨Z3829,(R Z7678 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4268 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R Z5317 u90 90),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z6284,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7005 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5484 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6510 u24 24),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3382,(R (R Z7216 u24 24) u75 75),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4924 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1646,Z5691,Z1646,Z1646⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6724 u68 68),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3616,(R (R Z7512 u24 24) u28 28),Z3616,Z3616⟩⟩,⟨⟨Z909,(R (R (R Z5001 u14 14) u78 78) u127 127),Z909,Z909⟩,⟨Z1822,(R Z6008 u68 68),Z1822,Z1822⟩,⟨Z2732,(R (R Z6831 u24 24) u68 68),Z2732,Z2732⟩,⟨Z3881,(R (R Z7716 u24 24) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,Z4346,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5350 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z6342 u52 52),Z2030,Z2030⟩,⟨(R Z3120 u108 108),(R Z7078 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4745 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,Z5525,Z1497,Z1497⟩,⟨(R Z2265 u43 43),(R Z6552 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3441,(R (R Z7279 u75 75) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R Z6745 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7550 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z958,(R (R Z5030 u14 14) u78 78),Z958,Z958⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6058 u24 24),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2831 56),(R (R Z6852 u68 68) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z4010,(R (R Z7750 u28 28) u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4071 u14 14) u78 78),(R Z7801 u52 52),(R u65 Z20 65)⟩,⟨Z1054,(R Z5195 u90 90),Z1054,Z1054⟩,⟨(R Z1922 u117 117),(R Z6180 u75 75),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4470,Z296,Z296⟩,⟨(R u121 Z1279 121),(R Z5403 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z6420,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),(R Z7130 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4822 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,(R Z5594 u117 117),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6628,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3521,(R Z7392 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4967 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1752,(R Z5831 u127 127),Z1752,Z1752⟩,⟨(R Z2634 u52 52),(R (R Z6777 u52 52) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3787,(R Z7616 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4118 u14 14) u78 78) u127 127),(R (R Z7851 u52 52) u108 108),(R u1 Z36 1)⟩,⟨Z1109,Z5286,Z1109,Z1109⟩,⟨Z1963,Z6236,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z6928 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4570,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5439 u117 117),Z1376,Z1376⟩,⟨(R u46 Z2149 46),(R Z6480 u108 108),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3339,(R Z7179 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z4864 u117 117),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5652 u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2456 46),(R Z6682 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3589,(R (R Z7449 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4986 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5968 u68 68),Z1788,Z1788⟩,⟨Z2663,(R Z6810 u68 68),Z2663,Z2663⟩,⟨Z3835,(R (R Z7689 u24 24) u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4290 u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1141 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7040 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5498 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6518 u24 24) u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3388,(R (R (R Z7238 u24 24) u28 28) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4929 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,(R Z5703 u117 117),Z1653,Z1653⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6732 u68 68),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3635,(R Z7516 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5006 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,(R Z6020 u68 68),Z1829,Z1829⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z6835 u24 24) u68 68) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3886,(R (R Z7723 u24 24) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z5356 u90 90),Z1177,Z1177⟩,⟨(R u56 Z2044 56),(R Z6358 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7090,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4750 u14 14) u78 78) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u126 Z1535 126),Z5537,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2297 46),(R Z6568 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3469,(R Z7297 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z758,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z758,Z758⟩,⟨(R u65 Z1700 65),Z5763,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6750 u68 68) u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,(R (R Z7562 u52 52) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5035 u14 14) u78 78) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1874,Z6084,Z1874,Z1874⟩,⟨Z2837,(R (R Z6859 u68 68) u108 108),Z2837,Z2837⟩,⟨Z4026,(R (R Z7761 u28 28) u52 52),Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4054 u14 14) u78 78),(R Z7772 u108 108),(R u1 Z5 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z5041 u14 14) u78 78) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1888,Z6124,Z1888,Z1888⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6870 u68 68) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4392,Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5372 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2061,Z6376,Z2061,Z2061⟩,⟨(R u126 Z3201 126),Z7099,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z470,(R Z4793 u90 90),Z470,Z470⟩,⟨Z1557,Z5560,Z1557,Z1557⟩,⟨Z2308,(R Z6588 u108 108),Z2308,Z2308⟩,⟨Z3498,Z7323,Z3498,Z3498⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4954 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1724,Z5774,Z1724,Z1724⟩,⟨Z2596,(R (R Z6755 u68 68) u75 75),Z2596,Z2596⟩,⟨Z3732,(R (R Z7586 u24 24) u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4084 u14 14) u78 78),(R Z7812 u108 108),(R u65 Z25 65)⟩,⟨(R Z1075 u117 117),(R Z5203 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,(R (R Z6196 u28 28) u75 75),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6894,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4494,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z6440,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7147,Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4837 u127 127),Z551,Z551⟩,⟨Z1584,Z5611,Z1584,Z1584⟩,⟨Z2425,Z6644,Z2425,Z2425⟩,⟨Z3530,(R Z7409 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4973 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R (R Z5849 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2645,(R (R Z6791 u52 52) u68 68),Z2645,Z2645⟩,⟨Z3806,(R (R Z7639 u24 24) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R Z5302 u127 127),Z1116,Z1116⟩,⟨(R Z1976 u110 110),(R Z6256 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6957 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4646 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1392 u75 75),(R Z5453 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6496 u24 24) u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3355,(R Z7195 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R Z621 u14 14),Z4896,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1637,Z5670,Z1637,Z1637⟩,⟨(R u46 Z2467 46),(R Z6704 u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3608,Z7469,Z3608,Z3608⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4992 u14 14) u78 78),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u107 Z1799 107),(R (R Z5986 u24 24) u68 68),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2700,(R (R Z6818 u24 24) u68 68),Z2700,Z2700⟩,⟨Z3861,(R (R Z7703 u24 24) u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4310 u90 90) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5338 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6320,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7049 u75 75) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4737 u14 14) u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5509,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,(R Z6530 u24 24),Z2257,Z2257⟩,⟨Z3417,(R (R Z7247 u24 24) u75 75),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,(R Z5716 u127 127),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7521 u24 24),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5014 u14 14) u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u52 52),Z6032,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6841 u28 28) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R (R Z3975 u14 14) u78 78),(R Z7736 u28 28),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7783 u108 108),(R u1 Z13 1)⟩,⟨Z1032,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1032,Z1032⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6879 u52 52) u68 68) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4418 u127 127),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5380 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R Z6394 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3208 126),Z7106,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4801,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1562,(R Z5568 u117 117),Z1562,Z1562⟩,⟨(R Z2342 u110 110),Z6600,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,(R (R Z7349 u24 24) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z791,(R (R Z4959 u14 14) u78 78),Z791,Z791⟩,⟨Z1740,(R Z5782 u127 127),Z1740,Z1740⟩,⟨Z2605,(R (R (R Z6760 u68 68) u75 75) u108 108),Z2605,Z2605⟩,⟨Z3765,(R (R Z7595 u28 28) u52 52),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4100 u14 14) u78 78),(R (R Z7828 u52 52) u108 108),(R u65 Z29 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5218 u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1937,(R Z6212 u75 75),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4516,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z5425,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6452 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩,⟨⟨Z559,Z4843,Z559,Z559⟩,⟨Z1600,Z5630,Z1600,Z1600⟩,⟨(R u107 Z2432 107),Z6656,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3564,(R Z7419 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4978 u14 14) u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5864 u117 117),Z1761,Z1761⟩,⟨Z2651,(R Z6800 u68 68),Z2651,Z2651⟩,⟨Z3826,Z7662,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4254 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,(R Z5314 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z6272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z6978 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4670 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1430,Z5467,Z1430,Z1430⟩,⟨(R u107 Z2226 107),(R Z6504 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R Z7208 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u78 78),(R Z4903 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1641,(R Z5686 u127 127),Z1641,Z1641⟩,⟨Z2489,(R Z6713 u68 68),Z2489,Z2489⟩,⟨Z3613,(R (R Z7484 u52 52) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4997 u14 14) u78 78),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1818,(R Z6000 u68 68),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6825 u68 68) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3868,(R Z7713 u24 24),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4322,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1165 71),(R Z5345 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6332,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,(R Z7072 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4741 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2261,(R Z6538 u28 28),Z2261,Z2261⟩,⟨Z3427,(R (R Z7263 u52 52) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),(R Z5731 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),(R Z6742 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7533,Z3663,Z3663⟩⟩,⟨⟨Z943,(R (R Z5019 u14 14) u78 78),Z943,Z943⟩,⟨Z1856,Z6048,Z1856,Z1856⟩,⟨(R u56 Z2828 56),(R Z6848 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4002,(R Z7743 u28 28),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4067 u14 14) u78 78),(R Z7796 u52 52),(R u1 Z17 1)⟩,⟨Z1047,(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127),Z1047,Z1047⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z6886,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4450,Z289,Z289⟩,⟨(R u121 Z1274 121),(R Z5397 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),(R Z6408 u24 24),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7124 u24 24) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4812 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,(R Z5580 u127 127),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6616 u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3515,(R Z7366 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z804,(R (R Z4964 u14 14) u78 78),Z804,Z804⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,⟨Z2612,(R (R Z6768 u24 24) u68 68),Z2612,Z2612⟩,⟨Z3780,Z7611,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7843 u108 108),(R u65 Z33 65)⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨Z1954,(R (R Z6226 u52 52) u75 75),Z1954,Z1954⟩,⟨(R u121 Z2959 121),(R (R Z6906 u24 24) u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4560,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5431,Z1369,Z1369⟩,⟨(R u46 Z2143 46),Z6468,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3328,(R Z7167 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),Z4861,(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨(R Z1604 u127 127),Z5638,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6672,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R (R Z7440 u24 24) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4983 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5960 u68 68),Z1765,Z1765⟩,⟨Z2659,(R Z6805 u68 68),Z2659,Z2659⟩,⟨Z3830,(R Z7682 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5320 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z6288 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R (R Z7032 u52 52) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4690 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1443 u90 90),(R Z5487 u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6512 u24 24),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3384,(R (R Z7227 u24 24) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z651,(R (R Z4925 u14 14) u78 78),Z651,Z651⟩,⟨Z1649,(R Z5692 u127 127),Z1649,Z1649⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6727 u68 68) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3617,(R Z7513 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5002 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z6012 u68 68),Z1823,Z1823⟩,⟨Z2735,(R (R Z6832 u24 24) u68 68),Z2735,Z2735⟩,⟨Z3882,(R Z7717 u24 24),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5351 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2036 56),Z6348,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3121 u108 108),(R Z7084 u24 24),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4746 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z5527,Z1498,Z1498⟩,⟨(R Z2267 u43 43),(R (R Z6554 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3443,(R (R Z7283 u75 75) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R (R Z6746 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3690,(R Z7553 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z961,(R (R Z5031 u14 14) u78 78),Z961,Z961⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6060 u24 24),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2833 56),(R Z6856 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z4018,(R Z7751 u28 28),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4072 u14 14) u78 78),Z7803,(R u65 Z21 65)⟩,⟨Z1070,(R Z5196 u90 90),Z1070,Z1070⟩,⟨(R Z1923 u117 117),(R Z6184 u75 75),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6890 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4474,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5406 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2105 u43 43),Z6424,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3303 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,(R Z4825 u127 127),Z546,Z546⟩,⟨Z1579,Z5598,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6632,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3522,(R (R Z7393 u52 52) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4968 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨(R Z2635 u52 52),(R Z6779 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,(R Z7623 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,Z5287,Z1110,Z1110⟩,⟨(R Z1971 u110 110),Z6240,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),(R Z6930 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1388 u75 75),Z5441,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2151,Z6484,Z2151,Z2151⟩,⟨Z3341,(R (R Z7184 u75 75) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2458 46),Z6688,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3591,Z7454,Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R (R Z4987 u14 14) u78 78) u117 117),Z859,Z859⟩,⟨(R Z1790 u43 43),(R Z5972 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2664,(R Z6811 u68 68),Z2664,Z2664⟩,⟨Z3854,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4291 u90 90),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z5327 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6304,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R (R Z7042 u24 24) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4730 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R Z5502 u127 127),Z1447,Z1447⟩,⟨Z2253,(R (R Z6520 u24 24) u108 108),Z2253,Z2253⟩,⟨Z3390,(R (R Z7240 u24 24) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4930 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R (R Z5704 u117 117) u127 127),Z1654,Z1654⟩,⟨Z2507,(R Z6733 u68 68),Z2507,Z2507⟩,⟨Z3642,(R Z7517 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,(R (R Z6022 u52 52) u68 68),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z6837 u24 24) u52 52) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3895,(R (R Z7725 u24 24) u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4372,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5358 u90 90),Z1210,Z1210⟩,⟨(R u56 Z2047 56),(R Z6360 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3195 126),(R Z7091 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R Z4768 u90 90),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5538 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2299 46),Z6572,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3470,(R Z7303 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z777,(R (R (R Z4950 u14 14) u78 78) u90 90),Z777,Z777⟩,⟨(R u65 Z1701 65),Z5766,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6751 u68 68) u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,(R Z7566 u52 52),Z3725,Z3725⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5036 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z6092,Z1876,Z1876⟩,⟨Z2838,(R Z6862 u68 68),Z2838,Z2838⟩,⟨Z4030,(R (R Z7763 u28 28) u108 108),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4056 u14 14) u78 78),Z7777,(R u1 Z6 1)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨Z1893,(R Z6126 u24 24),Z1893,Z1893⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6874 u68 68) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z266,(R Z4406 u117 117),Z266,Z266⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5376 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,Z6380,Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z7100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z481,(R (R Z4795 u90 90) u117 117),Z481,Z481⟩,⟨Z1558,Z5561,Z1558,Z1558⟩,⟨Z2310,Z6592,Z2310,Z2310⟩,⟨Z3500,(R Z7328 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z783,(R (R Z4955 u14 14) u78 78),Z783,Z783⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨Z2598,(R (R Z6756 u68 68) u75 75),Z2598,Z2598⟩,⟨Z3754,(R Z7587 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4092 u14 14) u78 78),(R Z7814 u108 108),(R u65 Z26 65)⟩,⟨Z1076,(R Z5206 u90 90),Z1076,Z1076⟩,⟨(R u46 Z1929 46),(R Z6200 u75 75),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5419,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6442 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨Z553,Z4838,Z553,Z553⟩,⟨Z1585,(R Z5613 u117 117),Z1585,Z1585⟩,⟨(R Z2427 u43 43),(R Z6646 u52 52),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3531,(R Z7412 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4974 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5853 u117 117),Z1758,Z1758⟩,⟨Z2646,(R (R Z6795 u24 24) u68 68),Z2646,Z2646⟩,⟨Z3823,(R (R Z7641 u24 24) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4245,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z5306 u127 127),Z1118,Z1118⟩,⟨Z1977,Z6260,Z1977,Z1977⟩,⟨Z3018,Z6962,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4648 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1393 u75 75),Z5458,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6498 u24 24),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3359,(R (R Z7198 u75 75) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z623 u14 14),(R Z4897 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1638,Z5680,Z1638,Z1638⟩,⟨(R u46 Z2469 46),Z6708,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,(R Z7470 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4994 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 Z1805 107),(R (R Z5988 u24 24) u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2706,(R (R Z6819 u28 28) u68 68),Z2706,Z2706⟩,⟨Z3862,(R Z7705 u24 24),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4314,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5339 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6322,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7057 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4738 u14 14) u78 78),Z387,Z387⟩,⟨Z1476,Z5511,Z1476,Z1476⟩,⟨Z2258,(R Z6532 u24 24),Z2258,Z2258⟩,⟨Z3422,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5725,Z1659,Z1659⟩,⟨Z2530,(R Z6739 u68 68),Z2530,Z2530⟩,⟨Z3651,(R Z7523 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5015 u14 14) u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1845,(R Z6036 u75 75),Z1845,Z1845⟩,⟨Z2825,(R (R Z6843 u28 28) u68 68),Z2825,Z2825⟩,⟨(R (R Z3976 u14 14) u78 78),(R (R Z7737 u28 28) u108 108),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4062 u14 14) u78 78),(R Z7787 u108 108),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5049 u14 14) u78 78),Z1038,Z1038⟩,⟨Z1898,Z6152,Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6880 u68 68) u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4420 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5381 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6400,Z2078,Z2078⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7107 u24 24),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4803,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1563,Z5570,Z1563,Z1563⟩,⟨(R Z2344 u110 110),Z6602,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3509,(R (R Z7351 u24 24) u52 52),Z3509,Z3509⟩⟩,⟨⟨Z794,(R (R Z4960 u14 14) u78 78),Z794,Z794⟩,⟨Z1741,(R (R Z5785 u117 117) u127 127),Z1741,Z1741⟩,⟨Z2607,(R (R (R Z6762 u52 52) u68 68) u75 75),Z2607,Z2607⟩,⟨Z3775,Z7605,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4102 u14 14) u78 78),(R Z7832 u52 52),(R u65 Z30 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5223,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1939 46),(R Z6216 u75 75),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2956 121),(R Z6899 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4524,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5427 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6456 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z7163 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z561,Z4847,Z561,Z561⟩,⟨(R Z1601 u127 127),(R Z5631 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u107 Z2434 107),(R Z6660 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z7421 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4979 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5868 u127 127),Z1762,Z1762⟩,⟨Z2655,(R Z6801 u68 68),Z2655,Z2655⟩,⟨Z3827,(R Z7663 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4260 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R Z5315 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1987 7),Z6276,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R (R Z6988 u24 24) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1439,Z5468,Z1439,Z1439⟩,⟨(R u107 Z2232 107),(R Z6506 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3376,(R (R Z7211 u75 75) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4921 u14 14) u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,Z5688,Z1643,Z1643⟩,⟨Z2490,(R (R Z6720 u24 24) u68 68),Z2490,Z2490⟩,⟨Z3614,(R Z7490 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z882,(R (R (R Z4998 u14 14) u78 78) u117 117),Z882,Z882⟩,⟨Z1819,(R Z6002 u68 68),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6829 u24 24) u28 28) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3875,(R (R Z7714 u24 24) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4330,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1167 71),(R Z5346 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z6336 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u108 108),Z7075,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4743 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,Z5522,Z1495,Z1495⟩,⟨Z2262,(R Z6544 u28 28),Z2262,Z2262⟩,⟨Z3428,(R (R Z7268 u75 75) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5734 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z6743 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩,⟨⟨Z954,(R (R (R Z5020 u14 14) u78 78) u127 127),Z954,Z954⟩,⟨(R (R Z1866 u68 68) u108 108),Z6052,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2829 56),(R Z6849 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z4004,(R (R Z7744 u28 28) u108 108),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4068 u14 14) u78 78),Z7798,(R u1 Z18 1)⟩,⟨Z1049,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1049,Z1049⟩,⟨(R Z1920 u117 117),(R Z6172 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4462,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5401 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),(R Z6412 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7126 u24 24) u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4813,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1574,(R (R Z5583 u117 117) u127 127),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6620,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3517,Z7367,Z3517,Z3517⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4965 u14 14) u78 78) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1749,Z5826,Z1749,Z1749⟩,⟨Z2613,(R Z6772 u68 68),Z2613,Z2613⟩,⟨Z3783,Z7613,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4114 u14 14) u78 78),(R (R Z7844 u52 52) u108 108),(R u65 Z34 65)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨Z1957,(R (R Z6228 u52 52) u75 75),Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R (R Z6913 u75 75) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨Z2145,Z6472,Z2145,Z2145⟩,⟨Z3333,(R (R Z7168 u52 52) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4862,(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨(R Z1605 u127 127),(R Z5639 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,(R Z6676 u108 108),Z2454,Z2454⟩,⟨Z3575,(R (R Z7442 u24 24) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4984 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R Z5962 u68 68) u75 75),Z1771,Z1771⟩,⟨Z2660,(R (R Z6807 u24 24) u68 68),Z2660,Z2660⟩,⟨Z3832,(R (R Z7683 u52 52) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5321 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z6292,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7038 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5488,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6514 u24 24),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3385,(R (R Z7234 u75 75) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R Z4926 u14 14) u78 78),Z705,Z705⟩,⟨Z1650,(R Z5698 u117 117),Z1650,Z1650⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6729 u52 52) u68 68),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3619,(R Z7514 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5004 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1825,(R (R Z6014 u68 68) u108 108),Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6833 u24 24) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3883,(R (R Z7719 u24 24) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5352 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,⟨(R Z3123 u108 108),Z7088,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z5530,Z1499,Z1499⟩,⟨Z2268,(R Z6560 u28 28),Z2268,Z2268⟩,⟨Z3445,(R (R Z7287 u75 75) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6748 u68 68) u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7557 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u56 Z2834 56),(R Z6857 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z4022,(R (R Z7752 u28 28) u52 52),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4074 u14 14) u78 78),(R Z7804 u108 108),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z5200 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z6188 u75 75),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6891 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u78 78),Z4482,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1282 u90 90),(R (R Z5407 u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6428,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3306 126),Z7139,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,Z4828,Z547,Z547⟩,⟨Z1580,Z5600,Z1580,Z1580⟩,⟨Z2401,Z6636,Z2401,Z2401⟩,⟨Z3524,(R Z7400 u24 24),Z3524,Z3524⟩⟩,⟨⟨Z809,(R (R Z4969 u14 14) u78 78),Z809,Z809⟩,⟨Z1754,(R (R Z5834 u117 117) u127 127),Z1754,Z1754⟩,⟨(R Z2638 u52 52),(R (R Z6782 u24 24) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3801,(R (R Z7628 u52 52) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨(R Z1972 u110 110),Z6244,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2964 121),Z6939,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4586 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,Z5444,Z1389,Z1389⟩,⟨(R u46 Z2154 46),(R Z6488 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3351,(R Z7185 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4879 u117 117),Z615,Z615⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5655,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6692 u108 108),Z2459,Z2459⟩,⟨Z3593,(R Z7457 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R Z4989 u14 14) u78 78),Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z5976 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6813 u68 68),Z2665,Z2665⟩,⟨Z3858,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5328 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z6308 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7043 u28 28) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4734 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5504 u117 117),Z1461,Z1461⟩,⟨Z2254,(R Z6524 u24 24),Z2254,Z2254⟩,⟨Z3412,(R (R Z7241 u24 24) u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4931 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,(R Z5707 u127 127),Z1655,Z1655⟩,⟨(R u57 Z2509 57),(R Z6734 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7518 u24 24) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z917,(R (R Z5010 u14 14) u78 78),Z917,Z917⟩,⟨Z1833,(R (R Z6024 u52 52) u68 68),Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R (R Z6838 u24 24) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3958 u117 117),(R (R Z7727 u24 24) u108 108),(R Z3958 u117 117),(R Z3958 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4374,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R Z5361 u90 90),Z1222,Z1222⟩,⟨(R u56 Z2049 56),(R Z6362 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3197 126),Z7094,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,Z4778,Z456,Z456⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5541 u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u46 Z2300 46),Z6576,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3471,(R Z7309 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z778,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),Z778,Z778⟩,⟨(R u65 Z1704 65),(R Z5767 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6752 u68 68) u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3727,(R (R Z7578 u24 24) u28 28),Z3727,Z3727⟩⟩,⟨⟨Z969,(R (R Z5037 u14 14) u78 78),Z969,Z969⟩,⟨Z1877,Z6100,Z1877,Z1877⟩,⟨Z2839,(R Z6864 u68 68),Z2839,Z2839⟩,⟨(R Z4034 u117 117),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34814 ok34814)
