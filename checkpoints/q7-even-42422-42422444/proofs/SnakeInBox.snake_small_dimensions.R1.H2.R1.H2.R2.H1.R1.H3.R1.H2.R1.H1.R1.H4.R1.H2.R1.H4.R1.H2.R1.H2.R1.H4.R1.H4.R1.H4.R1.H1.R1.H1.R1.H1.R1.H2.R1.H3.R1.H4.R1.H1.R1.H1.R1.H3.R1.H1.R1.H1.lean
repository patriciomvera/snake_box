import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 12885639232) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 1103473177566429196) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 693631313797922828) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 112159515197516) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1117002670965456950) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130534358689366042) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 882786896194338836) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 8412670144302153367576) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 954868682575216704) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 134702523826218) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 909828290939273254) (lf 3408183) (lf 3408183))) (node (node (lf 12819112095) (lf 819749697295401004) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 1035951066443415642) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999717) (lf 134705073340496) (lf 16711999717) (lf 16711999717)) (lf 3375461))) (node (node (node (lf 1597579) (lf 1138778) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 134699570298892) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269))) (node (node (lf 385031) (lf 123153758814219) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 1026920777712959542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 137999447359520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 6272631660065350516762) (lf 3195149) (lf 3195149))) (node (node (lf 1499295) (lf 12885426216) (lf 1499295) (lf 1499295)) (node (lf 9224227824150619963546) (lf 1026932878649098316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025212065) (lf 138000521101360) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522881) (lf 107764488208452) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454623) (lf 1117002670294368300) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 126452293779558) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 6124985639985762959368) (lf 58830516477995) (lf 58830516477995)) (lf 3211631))) (node (node (node (lf 11074084997) (lf 100064887291958) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 15301640282) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1103478675661520916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161204) (lf 6051252713483388846100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 109963646058554) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956297240) (lf 1103490771363348516) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3375389) (lf 828753601639006240) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 102260621656104) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251527134608856825886) (lf 1117018065336205412) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 16845832280) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 11208532131) (lf 1008900882987483180) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 1130488177992351752) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676909) (lf 8191093033839028895752) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 9739988966106397196292) (lf 105561572507659) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486564) (lf 15436071014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1130534358286712852) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 8191093040436098662420) (lf 2007277) (lf 2007277))) (node (node (lf 11879587985) (lf 8412535036313332006936) (lf 11879587985) (lf 11879587985)) (node (lf 12416639143) (lf 1035930177333149754) (lf 12416639143) (lf 12416639143)) (node (lf 6241869901) (lf 134702523793446) (lf 6241869901) (lf 6241869901)) (node (lf 3457321) (lf 855785095276511268) (lf 3457321) (lf 3457321))) (node (node (lf 6241394715) (lf 8456585256) (lf 6241394715) (lf 6241394715)) (node (lf 175926223028272) (lf 8412724216084984234060) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 1130514570298343492) (lf 65427854647335) (lf 65427854647335)) (lf 3277145)) (node (node (lf 125905692565637) (lf 136351656640566) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558381068294) (lf 1130514566271811592) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 958563) (lf 828743704692031500) (lf 958563) (lf 958563)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 94565113888779) (lf 286731) (lf 286731)) (node (lf 126456052433063) (lf 12885770304) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385855918090) (lf 792710508083281932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 828750301761896460) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 116555346771979) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8412634131997808754742) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1130494776672829472) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 909808494495481876) (lf 3318163) (lf 3318163))) (node (node (lf 83572884127876) (lf 8486511163792654336024) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 105561572720704) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932668928030) (lf 1130514568553513002) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391803) (lf 1071957877524906022) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 7527109346167288709164) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 126450951569498) (lf 5033730115) (lf 5033730115)) (node (lf 16711999689) (lf 134706147213400) (lf 16711999689) (lf 16711999689)) (lf 3506533))) (node (node (node (lf 873787397950750852) (lf 1138794) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102816082665643) (lf 126457528238156) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 1130525561656688652) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147495) (lf 101164465717260) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 126452293746699) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 100064014712886) (lf 11879702701) (lf 11879702701)) (node (lf 1827027) (lf 1130534359092019232) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 828755800259641370) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233365) (lf 15033172008) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685107373) (lf 112163608838220) (lf 12685107373) (lf 12685107373)) (node (lf 15101313184) (lf 1130525564072607792) (lf 15101313184) (lf 15101313184)) (node (lf 3227973) (lf 111063023091786) (lf 3227973) (lf 3227973))) (node (node (lf 123708011454609) (lf 8265060173910305767468) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 137999716098084) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176132714901618730) (lf 5903651732698609958920) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1008908577555300359) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1032282) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097415308) (lf 1103486372243030036) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056315) (lf 720657309608706068) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 116558433779736) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 918836587021303866) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 134701180911652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 909828290536620064) (lf 3490077) (lf 3490077))) (node (node (lf 3959676955) (lf 13422510120) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405471) (lf 13422805098) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076771388835266596) (lf 138004682702958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 11476983971) (lf 1035922480751755308) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833839) (lf 828759097586614280) (lf 61030076833839) (lf 61030076833839)) (lf 3375485))) (node (node (node (lf 83572548509828) (lf 123158724870155) (lf 83572548509828) (lf 83572548509828)) (node (lf 8707709976289488437388) (lf 837769592289312822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1130494776270176282) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 765693306419363860) (lf 1941693) (lf 1941693))) (node (node (lf 3422773267) (lf 7822284261949826400280) (lf 3422773267) (lf 3422773267)) (node (lf 12819292327) (lf 1008916280579457088) (lf 12819292327) (lf 12819292327)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717)) (node (lf 3260715) (lf 101166076330020) (lf 3260715) (lf 3260715))) (node (node (lf 1279072873855795212) (lf 112161729380396) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691421873) (lf 1008918475173527628) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 1130525565414785092) (lf 16040911075) (lf 16040911075)) (lf 3473755)) (node (node (lf 125355399856260) (lf 112162668904506) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512067) (lf 1103503963624030216) (lf 13490512067) (lf 13490512067)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931)) (lf 10201686040)))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 14228717652) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 138001058463756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 720652912099065868) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 125351037190155) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 954863185017077814) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 138001058627616) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 11543085096) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 9150611986836148224064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269275294) (lf 1130534359763107882) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211583) (lf 909828291610361904) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 837764095804915756) (lf 1318945) (lf 1318945)) (node (lf 6644392003) (lf 8486529217773582450784) (lf 6644392003) (lf 6644392003)) (node (lf 2040009) (lf 5682227753418909384712) (lf 2040009) (lf 2040009)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 1032203) (lf 2483101701) (lf 2483101701)) (node (lf 837765199746654346) (lf 14227816532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939107644646129676) (lf 1103469879568367636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 136348771008632) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 8486367067296275890234) (lf 11879686289) (lf 11879686289)) (node (lf 2023647) (lf 1130496975964553252) (lf 2023647) (lf 2023647)) (node (lf 3326223) (lf 7453340374375221149722) (lf 3326223) (lf 3326223))) (node (node (lf 10805780629) (lf 1032232) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244535) (lf 1117009269243183188) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 134703329247300) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 130854232637528) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079184) (lf 918828890439909420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940565911115702276) (lf 138002266234954) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315742765) (lf 7010456377123196321800) (lf 7315742765) (lf 7315742765)) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 102263910383674) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 136354475212896) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 1130512368053829652) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1008908577555562554) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1103503965503078436) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 882793493800976416) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 1117004865827602472) (lf 50031738740763) (lf 50031738740763)) (node (lf 7084410014100092207262) (lf 8486457149184428113996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 125909316706469) (lf 138001460625470) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)) (node (node (lf 15235113123) (lf 13423263798) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 1103478674856214536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584176538449985582) (lf 101164197281800) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473789))) (node (node (node (lf 109961364504713) (lf 954875280517398604) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228259887) (lf 864791190053584950) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252525584) (lf 138001058578458) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 69826975227967) (lf 909828289731313684) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 954873082366558232) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 8486421113790339317824) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 134701315194918) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 8191264186018032074788) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 125355869110316) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1035940072937799756) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 138001997496390) (lf 16040911047) (lf 16040911047)) (lf 3277151)) (node (node (lf 56628003282983) (lf 125356808634426) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 1103463281961631756) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (lf 94560953106439)))) (node (node (node (node (lf 1335429) (lf 12886040640) (lf 1335429) (lf 1335429)) (node (lf 58826892337187) (lf 15436677222) (lf 58826892337187) (lf 58826892337187)) (node (lf 113263322349706) (lf 1103490769752735756) (lf 113263322349706) (lf 113263322349706)) (node (lf 991349) (lf 828753600296828940) (lf 991349) (lf 991349))) (node (node (lf 918828891447050372) (lf 8456454155) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 100064014581814) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 1130512368859136032) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681))) (node (node (lf 1302681) (lf 94564040146984) (lf 1302681) (lf 1302681)) (node (lf 105015911211163) (lf 1116998269160849472) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1130507971886301232) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 104465953325118) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 918844286689706028) (lf 6510092321) (lf 6510092321)) (node (lf 15235326147) (lf 1035953267077333092) (lf 15235326147) (lf 15235326147)) (node (lf 59930565173291) (lf 6493884492663606050824) (lf 59930565173291) (lf 59930565173291)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 100064886997046) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 14227947604) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1103473178103300116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 7010456383720266088468) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 7084324427007554584600) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 109963645763642) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 138001058660388) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 828752502127362080) (lf 3244315) (lf 3244315))) (node (node (lf 12416458905) (lf 100061598367784) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 136352864600154) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 8191264204709729747014) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 1035922479141044268) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1130480481410842632) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 828750301493461000) (lf 1941733) (lf 1941733)) (lf 3408249))) (node (node (node (lf 1122313) (lf 105559156588555) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 136354743648356) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 134700107235348) (lf 7449731147) (lf 7449731147)) (node (lf 1711434936395595868) (lf 7305649324896429572116) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805715085) (lf 900819991233216536) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 102263037837370) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 1103475378334548006) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 747687704002871332) (lf 3162407) (lf 3162407))) (node (node (lf 102264984453258) (lf 1026943867054456872) (lf 102264984453258) (lf 102264984453258)) (node (lf 864796144030826654) (lf 1035940071327088716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 55528357404677) (lf 123157516910646) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670172896167501956) (lf 1103486371437723656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407076245678) (lf 6051198665889813790732) (lf 131407076245678) (lf 131407076245678)) (lf 3383707))) (node (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 918844287360794678) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130514567479771162) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 1071957876316946452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1728659) (lf 109961364357144) (lf 1728659) (lf 1728659)) (node (lf 136352328261814) (lf 8265096213702441074752) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 792724799788285990) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 116556688998484) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 138002265931850) (lf 15503777959) (lf 15503777959)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 12483280954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 1103469879031496716) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056437) (lf 6493947545257412608012) (lf 2056437) (lf 2056437)) (lf 126450682626059))))) (node (node (node (node (node (lf 155653) (lf 819749699509993516) (lf 155653) (lf 155653)) (node (lf 100067236438178) (lf 123158187999296) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979607107) (lf 1130494775330652172) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 693631314334793740) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 116557561413716) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 109963377623094) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1103472079396962336) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 882786896731209748) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 954846691000483864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576115755) (lf 1008911876090445888) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451359) (lf 138001058709546) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424567) (lf 101166210482214) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 819749698637578284) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 123152416637018) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023753) (lf 138003608223824) (lf 15504023753) (lf 15504023753)) (lf 3391845))) (node (node (node (lf 1335443) (lf 15033524320) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 13690945612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 137998105182220) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 891813890684928012) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 125351439925259) (lf 385055) (lf 385055)) (node (lf 11215908654132681310224) (lf 9150611981338590085174) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002017000365523092) (lf 134700912541728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 6493992588950267789338) (lf 3244301) (lf 3244301))) (node (node (lf 100066162573458) (lf 1638440) (lf 100066162573458) (lf 100066162573458)) (node (lf 9224218816401005428890) (lf 1035940077903855692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101313244) (lf 134701986283568) (lf 15101313244) (lf 15101313244)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567))) (node (node (lf 106113677861009) (lf 109962706534444) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 136347898544234) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 6493920521460625080328) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244399))) (node (node (node (lf 13221568645) (lf 918836587893719098) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 15435874394) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1130500273425743892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 6125039689778361270292) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 918836584605384762) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987481624) (lf 1130512369127571492) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3391773) (lf 855785095008075808) (lf 3391773) (lf 3391773))) (node (node (lf 101715631349897) (lf 102261695397928) (lf 101715631349897) (lf 101715631349897)) (node (lf 96114251522628260181950494) (lf 1117019164847833190) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162274341) (lf 134705074077790) (lf 59930162274341) (lf 59930162274341)) (lf 3457357)) (node (node (lf 11476967587) (lf 1026915280154820652) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 1103469878763061256) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906480301) (lf 828753600028393480) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 9740061023700435124228) (lf 105562445430848) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 16643981418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 8781388850795878055956) (lf 2007261) (lf 2007261))) (node (node (lf 792721505079361672) (lf 819738703521300504) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16577405111) (lf 102263037968442) (lf 16577405111) (lf 16577405111)) (node (lf 761947) (lf 138001058676774) (lf 761947) (lf 761947)) (node (lf 3162411) (lf 882806693040783396) (lf 3162411) (lf 3162411))) (node (node (lf 1812111373) (lf 100067101294636) (lf 1812111373) (lf 1812111373)) (node (lf 175926223028256) (lf 8486511192379956658252) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 134703328395332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067)) (node (node (lf 94569074278532) (lf 12214845494) (lf 94569074278532) (lf 94569074278532)) (node (lf 1468229558850871302) (lf 134699301863432) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 958547) (lf 7010429357724455305228) (lf 958547) (lf 958547)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 94567328989228) (lf 548875) (lf 548875)) (node (lf 1035927981531652258) (lf 136352327729216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 7010483400919983849484) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 116556688949259) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 9150503894947532996662) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1130496975696117792) (lf 48933972369429) (lf 48933972369429)) (node (lf 3350935) (lf 81369766690836) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 1008889886529028120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 1008911876761583680) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382577569822) (lf 138000118448170) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440955) (lf 828759099868315690) (lf 3440955) (lf 3440955))) (node (node (lf 1564831) (lf 7822257251347178405932) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 126452293746778) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 138004682096728) (lf 2040037) (lf 2040037)) (lf 3539301))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 13691076684) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 1103512759985618956) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 1116992771602710582) (lf 12953460911) (lf 12953460911)) (node (lf 1728711) (lf 1103473179177041956) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 7010528444612839030810) (lf 3244303) (lf 3244303))) (node (node (lf 48929945329673) (lf 15301640232) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 1008922878186094676) (lf 12953559213) (lf 12953559213)) (node (lf 15101296800) (lf 1130534360165761072) (lf 15101296800) (lf 15101296800)) (node (lf 3342661) (lf 111063023157322) (lf 3342661) (lf 3342661))) (node (node (lf 864779649745617040) (lf 8412634126500250615852) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042086981) (lf 138000521404464) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 6051225685288554807304) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1026922976333217803) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 125359358771296) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 1130507970007253012) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 720657310145576980) (lf 1040507) (lf 1040507))) (node (node (lf 2214731785) (lf 10201284632) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 8265096210403906191418) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 137999715794980) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 101165807829024) (lf 3522845) (lf 3522845))) (node (node (lf 6107160603) (lf 123158724870184) (lf 6107160603) (lf 6107160603)) (node (lf 106115691372719) (lf 136352864649336) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604257418382180388) (lf 1130511271360757822) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3244369)) (node (node (lf 12013854883) (lf 94566456573996) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1103473177297993736) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324271) (lf 792708307113869320) (lf 69826438324271) (lf 69826438324271)) (lf 3391869))) (node (node (node (lf 900803498022609028) (lf 123158725222496) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 837769593363054646) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1130496975293464602) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 828759098391920660) (lf 1810621) (lf 1810621))) (node (node (lf 5570256915) (lf 864774698452910104) (lf 5570256915) (lf 5570256915)) (node (lf 16577454263) (lf 1117002671636545600) (lf 16577454263) (lf 16577454263)) (node (lf 6241820749) (lf 1130514568285077542) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 999900283352629284) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873453092876) (lf 116559775957036) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691421857) (lf 1026932872340865100) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007367) (lf 1130534361507938372) (lf 15504007367) (lf 15504007367)) (lf 3490139)) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 1130525561388253192) (lf 13893181639) (lf 13893181639)) (node (lf 974899) (lf 666609716033650700) (lf 974899) (lf 974899)) (lf 864774695634010119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1638490) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 1130507969470382092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 828752500785184780) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 126453166162010) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 1008906378532306998) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 1130507970812559392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 6272613645666841002010) (lf 3178761) (lf 3178761))) (node (node (lf 116558434312324) (lf 819749693805658152) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559979) (lf 1035933475868033088) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 134702523875376) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1071957878195994672) (lf 3244351) (lf 3244351))) (node (node (lf 4362346527) (lf 837764097147093036) (lf 4362346527) (lf 4362346527)) (node (lf 13356277955) (lf 9150612004428334268512) (lf 13356277955) (lf 13356277955)) (node (lf 136354878750920) (lf 5903588682303826657288) (lf 136354878750920) (lf 136354878750920)) (lf 3539303))) (node (node (node (lf 4630585349) (lf 1138814) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849541) (lf 1130491477332590612) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040055) (lf 6125012668180596998164) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 774702701744554008) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 864793390150582330) (lf 12953460881) (lf 12953460881)) (node (lf 2023623) (lf 1103478676735262756) (lf 2023623) (lf 2023623)) (node (lf 3195157) (lf 855768597501820954) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 837769590141796392) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 116561655349332) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 999906875724660804) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453030032) (lf 8265096202707324796972) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342723) (lf 16845283408) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315693645) (lf 6051252706886319079432) (lf 7315693645) (lf 7315693645)) (lf 3473779))) (node (node (node (lf 73735) (lf 102263910547514) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 15033417824) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1103492969312894996) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 828752501322055700) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 10201415704) (lf 5436088337) (lf 5436088337)) (node (lf 1396180759832092722) (lf 1035930175722438714) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 104576584825608357357961290) (lf 1130525563267301412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326241) (lf 8191237162221244547104) (lf 3326241) (lf 3326241))) (node (node (lf 85232590957989897410068490) (lf 116556688949288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 954875278302806092) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15906676901) (lf 134702925807678) (lf 15906676901) (lf 15906676901)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 112162400469046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1130500272620437512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503584176538181550126) (lf 1071957875511640072) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557))) (node (node (node (lf 1138699) (lf 112156226453515) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8486367065097252634678) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 1130507970409906202) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826975096895) (lf 101165002522644) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161191059) (lf 1008916277895102488) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 918839884214009920) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305037) (lf 137999850078246) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 999889283538616356) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1117004865827848268) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 1130525565549002822) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 6051225687487578062860) (lf 679987) (lf 679987)) (lf 94567328481320)))) (node (node (node (node (lf 1597573) (lf 13691347020) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1638506) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 765688908372852748) (lf 958565) (lf 958565))) (node (node (lf 253969) (lf 9329164378) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8412724203990356328502) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 1103492970118201376) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 720660608143589402) (lf 3293449) (lf 3293449))) (node (node (lf 1499289) (lf 1116987273641295912) (lf 1499289) (lf 1499289)) (node (lf 102816351084699) (lf 954875284611039308) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 1130512369932877872) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 104465953390654) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293657) (lf 954873083708735532) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 1117018059967381604) (lf 13624729795) (lf 13624729795)) (node (lf 59930564976683) (lf 5682263782215928414216) (lf 59930564976683) (lf 59930564976683)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1130494775867523092) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 693635711844433940) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 900814493674995736) (lf 1695903) (lf 1695903)) (node (lf 11289668611578869858322) (lf 1008916280176803898) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526426865689) (lf 1103486373316771876) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277083) (lf 738678305724858400) (lf 3277083) (lf 3277083))) (node (node (lf 12416393353) (lf 1008906378532012072) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705583) (lf 13422805082) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 16443179088) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 8781560015069509140550) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 94565114265644) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1103463281693196296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 828752500516749320) (lf 1941709) (lf 1941709)) (lf 3424633))) (node (node (node (lf 22541129293829) (lf 105562445135936) (lf 22541129293829) (lf 22541129293829)) (node (lf 103915460010125) (lf 15301853284) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 137998642118676) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 7453223277486374420500) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 7527091320773662916632) (lf 11879456909) (lf 11879456909)) (node (lf 12416639155) (lf 1008908579568877626) (lf 12416639155) (lf 12416639155)) (node (lf 1810525) (lf 1130496976098770982) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 765702102512386084) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 1035951066443415592) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 860289795624386718) (lf 112157300310092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808365607) (lf 1130534361105285182) (lf 61029808365607) (lf 61029808365607)) (lf 3539285)) (node (node (lf 10773096719422698307588) (lf 125356540198966) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 1130507969201946632) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 6124985642184786214924) (lf 1958065) (lf 1958065)) (lf 3408255))) (node (node (node (lf 614411) (lf 112157300195339) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 954873084379824182) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 137999044706330) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 7453340371076686266388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8412670166292385923136) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034767) (lf 1130534359494672422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326257) (lf 855785095410728998) (lf 3326257) (lf 3326257))) (node (node (lf 6375858207) (lf 6863008545114027376684) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118384) (lf 1008922873220038740) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 1130525565817438282) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 88859811120685952419553286) (lf 13423345728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1130491476795719692) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 828747003226963980) (lf 2007267) (lf 2007267)) (lf 126453166161960))))) (node (node (node (node (node (lf 286725) (lf 918828891312324652) (lf 286725) (lf 286725)) (node (lf 126455515504802) (lf 125357211287616) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 1103475376589717516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 6051252709085342334988) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1008922874092453972) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 918834385582129206) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 1130493677161185312) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 891794095985967124) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 954846692342661144) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115739) (lf 1035933474257322048) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 1130507971483648042) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522871) (lf 101166210547750) (lf 3522871) (lf 3522871))) (node (node (lf 1302683) (lf 7084387488397454164012) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 123153758814298) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 138004682096720) (lf 2040039) (lf 2040039)) (lf 3424613))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 123158993305676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 134699570364428) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 909828289194442764) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 125352782102539) (lf 647199) (lf 647199)) (node (lf 11215908654132547092496) (lf 1026920779055136822) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1098999269653250196) (lf 1103503965234642976) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326221) (lf 828752501724708890) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 14227767336) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 112163608674380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 138000521166896) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 108863999836230) (lf 3178821) (lf 3178821))) (node (node (lf 123705863905425) (lf 7822338316140471222316) (lf 123705863905425) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 137998105485324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609002) (lf 828743704423596040) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 102260621656075) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 868442) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 134702523645972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307144792) (lf 828750302298767380) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214731789) (lf 13423018008) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8486421110491804434490) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189259) (lf 1103492970386636836) (lf 52233044189259) (lf 52233044189259)) (node (lf 3440925) (lf 882806692772347936) (lf 3440925) (lf 3440925))) (node (node (lf 828750302635262088) (lf 102263037575208) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405495) (lf 126457259999334) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604257418382426180) (lf 138003608961118) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490125)) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1130491476527284232) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 747672310840082440) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 9740061028098951421958) (lf 112163608944716) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8707709976289488486540) (lf 1032298) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103472078994309146) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 6494001592850987663380) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 900825488791437336) (lf 1204243) (lf 1204243)) (node (lf 12819292339) (lf 1116994970625966138) (lf 12819292339) (lf 12819292339)) (node (lf 6510321749) (lf 1103486373450989606) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 891813892295540772) (lf 3195179) (lf 3195179))) (node (node (lf 2214764557) (lf 105564659515436) (lf 2214764557) (lf 2214764557)) (node (lf 1441187619047604256) (lf 1008918473831350348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219110) (lf 138001863278660) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 125355869642914) (lf 105565599039546) (lf 125355869642914) (lf 125355869642914)) (node (lf 12027736546106338197510) (lf 137997836746760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735)) (lf 105562444922887)))) (node (node (node (node (lf 286739) (lf 94567329153068) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 12885934144) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 1130500272888872972) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 7305631306099873546252) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 116557561708628) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 954863182601158710) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 1130500274231050272) (lf 51133264076869) (lf 51133264076869)) (node (lf 3449251) (lf 999880487445594132) (lf 3449251) (lf 3449251))) (node (node (lf 116558434312338) (lf 9150593950447406153752) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957909018) (lf 9150593972437638709312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321423) (lf 138000118513706) (lf 15101321423) (lf 15101321423)) (node (lf 3506491) (lf 792726998811541546) (lf 3506491) (lf 3506491))) (node (node (lf 1826975) (lf 837764094731173932) (lf 1826975) (lf 1826975)) (node (lf 5570617411) (lf 8456585306) (lf 5570617411) (lf 5570617411)) (node (lf 1876169) (lf 1130534363252768862) (lf 1876169) (lf 1876169)) (lf 3359079))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 136353133035596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1130534357749841932) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 855760900920426508) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 8456585227) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 864793389076840506) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716423) (lf 1130494776941264932) (lf 16577716423) (lf 16577716423)) (node (lf 3260687) (lf 855785094605422618) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 868392) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565801365676) (lf 1035944475950366804) (lf 105565801365676) (lf 105565801365676)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 12348751952) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821472912) (lf 918828889097732140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953868503918561476612) (lf 138001460928574) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742821) (lf 6125012661583527231496) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 102261695397895) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 8191075026037589147668) (lf 1007723) (lf 1007723))) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 8412670162993851039802) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 134701180977188) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 101165807894560) (lf 3178785) (lf 3178785))) (node (node (lf 6107127827) (lf 136352864600104) (lf 6107127827) (lf 6107127827)) (node (lf 106115691372703) (lf 954875277229064268) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789637) (lf 1130512370872401982) (lf 15369789637) (lf 15369789637)) (lf 3260753)) (node (node (lf 15235080355) (lf 102266795671606) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1130494775062216712) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438291503) (lf 855785093397463048) (lf 69826438291503) (lf 69826438291503)) (lf 3416479))) (node (node (node (lf 109960827576452) (lf 13422911594) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 1130500273828397082) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1126034063100707004) (lf 792714904183635988) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1220755) (lf 9150449835259330035736) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 7822338327135587500096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 134701315129382) (lf 761941) (lf 761941)) (node (lf 3326251) (lf 891802891542118436) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873855746060) (lf 11543461932) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 106115691389105) (lf 9150611993433217990732) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 1130514570432561222) (lf 15504007335) (lf 15504007335)) (lf 3539291)) (node (node (lf 125355869642884) (lf 12482986042) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503794375) (lf 1103512759717183496) (lf 15503794375) (lf 15503794375)) (node (lf 1007715) (lf 666609716570521612) (lf 1007715) (lf 1007715)) (lf 109961364463640)))) (node (node (node (node (lf 1138821) (lf 12483387450) (lf 1138821) (lf 1138821)) (node (lf 1333091880732491784) (lf 15034024032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 113263389532298) (lf 1103489670241091596) (lf 113263389532298) (lf 113263389532298)) (node (lf 9224480056518695862450) (lf 7231862344203410636812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 7114276875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1026920777310224438) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1103489671583268896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529))) (node (node (lf 12282175635) (lf 837764092583575592) (lf 12282175635) (lf 12282175635)) (node (lf 105015911276715) (lf 1116998268758081600) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 138001058758704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 882809992917844030) (lf 3277119) (lf 3277119))) (node (node (lf 4362346521) (lf 7527136367765052981292) (lf 4362346521) (lf 4362346521)) (node (lf 13624713411) (lf 9150621011627589025888) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 6051162634893771505672) (lf 61030211084363) (lf 61030211084363)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 864791193341919286) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 125358553464916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1103472078591655956) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 6272586620770541846548) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 10200875032) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 9150449853951027707962) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830104774) (lf 1130500274499485732) (lf 135254830104774) (lf 135254830104774)) (node (lf 3424537) (lf 6125057710773940551712) (lf 3424537) (lf 3424537))) (node (node (lf 12416393365) (lf 864791188308672552) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 125357748158554) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 999906875724726340) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 954857686116761644) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 138003608412254) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315693613) (lf 6125039683181291503624) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 319495) (lf 109964048203783) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 126459138850916) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 134700107169812) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 7010501419716539875348) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759832092710) (lf 102261695660090) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 104576584825608357357961242) (lf 1103512761596231716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195173) (lf 8781650066171335786528) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776339) (lf 7114276904) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299327646) (lf 954875279644983372) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369543845) (lf 138001460691006) (lf 15369543845) (lf 15369543845)) (lf 3391829)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 134702523547656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055)) (lf 3539325))) (node (node (node (lf 106507) (lf 112159514902604) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 864791191127326774) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791076880) (lf 1130511268944838682) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 69826438225983) (lf 101165002588180) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269907) (lf 109961364193304) (lf 1269907) (lf 1269907)) (node (lf 136902151184537) (lf 9150503900445091135552) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 1103503965637296166) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 828755801064947750) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 11543593004) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 112158642618444) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959)) (lf 3342687)) (node (node (lf 56628540203047) (lf 12483117114) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 1103466580496564236) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 6125012663782550487052) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 327687)))) (node (node (node (node (lf 1204363) (lf 14228217940) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 16644636792) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 1103492968776024076) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 792710506137124876) (lf 958549) (lf 958549))) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 8486511180285328752694) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098999269653364932) (lf 1130514567882424352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 720660608680460314) (lf 3326217) (lf 3326217))) (node (node (lf 12282224787) (lf 94566456066088) (lf 12282224787) (lf 12282224787)) (node (lf 9224227824150620029098) (lf 112163608543308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517664) (lf 1130514568956166192) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440961) (lf 1071961177267748926) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919787536) (lf 1026930677746794540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 125352782151780) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801067) (lf 5903624711100845686792) (lf 61030076801067) (lf 61030076801067)) (lf 3506539))) (node (node (node (lf 9463472261) (lf 100064887128118) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 14228111444) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 1103475377126588436) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 693635712381304852) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 7527046284777389129752) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 1035937877941076026) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1130507971080994852) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293467) (lf 8191093047033168429088) (lf 3293467) (lf 3293467))) (node (node (lf 88520954912905) (lf 100064014286888) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672799) (lf 1117015866312949856) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 16845832272) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 999910174259544138) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 8412724198492798189612) (lf 3422904355) (lf 3422904355)) (node (lf 117111747322053) (lf 1130484879457419272) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941677) (lf 7305649318299359805448) (lf 1941677) (lf 1941677)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 1008911876090232839) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 15435907174) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1103503964429336596) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 738671708118220820) (lf 2056413) (lf 2056413))) (node (node (lf 10805715081) (lf 7822239225953552613400) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 9150611983537613340730) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 1103478676869480486) (lf 6510321755) (lf 6510321755)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 2214813717) (lf 1117015860944044072) (lf 2214813717) (lf 2214813717)) (node (lf 1581121) (lf 1117004865827717196) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 1130512371275055172) (lf 65428391780391) (lf 65428391780391)) (lf 3178841)) (node (node (lf 10773348923200854310916) (lf 126456051843126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468216364241534982) (lf 1130511267736879112) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1941681) (lf 6272559594774731063308) (lf 1941681) (lf 1941681)) (lf 3441023))) (node (node (node (lf 1155211) (lf 112159515033676) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1008916279908368438) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 137999044771866) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 855765298966937620) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 918817892907712536) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 8486457142587358347328) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825498701915) (lf 1103478677137915946) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277107) (lf 882806693175001126) (lf 3277107) (lf 3277107))) (node (node (lf 10805829787) (lf 7527091331768779194412) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118368) (lf 1026937271729553492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870067985174806694) (lf 1130534361910591562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 112163071557696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1103472078054785036) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007251) (lf 7010456379322219577356) (lf 2007251) (lf 2007251)) (lf 9329000488))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 126456052375714) (lf 126456722931776) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 1130496974353940492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 6125039685380314759180) (lf 2023603) (lf 2023603))) (node (node (lf 5167751181) (lf 1026937269984591883) (lf 5167751181) (lf 5167751181)) (node (lf 16040468655) (lf 8265060179407863906358) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 1103473178908606496) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 909808493958610964) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235077) (lf 83571340165144) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 1116998268757950528) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130512369530224682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 999900283486847014) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 900822191598682156) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1117018059967332442) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 134705073340504) (lf 1892553) (lf 1892553)) (lf 3457381))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 96218878664867) (lf 125358016593996) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132458688525) (lf 1103503963892465676) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523817079) (lf 101164465651724) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 1117019160754192486) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 1035927978309894198) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 1130525562998865952) (lf 14967005383) (lf 14967005383)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 18143619751945) (lf 737320) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559227) (lf 1117004871196672076) (lf 12953559227) (lf 12953559227)) (node (lf 123709958095008) (lf 1103503966308384816) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195205) (lf 108863999901766) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454617) (lf 918828888023990316) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 137999045009434) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 666607517547266056) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 102263910252602) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 16643981402) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 138001058529300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437688) (lf 7010483405318030360596) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473613) (lf 112160387203096) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 918836585679126586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52233044189211) (lf 1130514568150859812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3473693) (lf 891813892027105312) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 105561572507688) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 136352864600170) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382426148) (lf 134706147819630) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178833)) (node (node (lf 15235063971) (lf 1026915281496997932) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324327) (lf 828755799051681800) (lf 69826438324327) (lf 69826438324327)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 123158724870151) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 16644030584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1130493676758532122) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 828753600833699860) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 7527136356769936703512) (lf 1812111379) (lf 1812111379)) (node (lf 12282388647) (lf 954873085050912832) (lf 12282388647) (lf 12282388647)) (node (lf 6510321741) (lf 1130507971215212582) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 909828290805055524) (lf 3244331) (lf 3244331))) (node (node (lf 1279072873855795220) (lf 13423181868) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 175926222913568) (lf 9150593979034708475980) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 134703328460868) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 1026915284114751620) (lf 13423296570) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113812943986883) (lf 134699301928968) (lf 113812943986883) (lf 113812943986883)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947)) (lf 83565568262155)))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 13691846732) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532354) (lf 134702523580428) (lf 113263389532354) (lf 113263389532354)) (node (lf 1859795) (lf 720652911562194956) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 123154631229530) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 134702523744288) (lf 51133264076821) (lf 51133264076821)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 1008889887871205400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 1008911878103760960) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321375) (lf 1130525563669954602) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 101166478983210) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 8264979109117012951084) (lf 14966841503) (lf 14966841503)) (node (lf 5570650179) (lf 136347898544218) (lf 5570650179) (lf 5570650179)) (node (lf 16711983305) (lf 5460866824533992112136) (lf 16711983305) (lf 16711983305)) (lf 3408231))) (node (node (node (lf 1409359877) (lf 1032199) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 13691240524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 1130488178797658132) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523800631) (lf 891789697402585100) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 9329164394) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 8265006138411358617658) (lf 12953460909) (lf 12953460909)) (node (lf 1827015) (lf 1103475378200330276) (lf 1827015) (lf 1827015)) (node (lf 3293455) (lf 101165405241370) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323049492) (lf 16643981352) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1564735) (lf 116561655185492) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 138001461477438) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 122058139484248) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079192) (lf 9150503889449974857772) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940561512599404548) (lf 138001997799494) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742797) (lf 6493947543058389352456) (lf 7315742797) (lf 7315742797)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 102261695397899) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 15033253984) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 1130511268542185492) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 6125057704176870785044) (lf 1007707) (lf 1007707))) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (node (lf 1396149973036711974) (lf 954865384040333370) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 52232909840411) (lf 137999715860516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 882793493264105504) (lf 3244321) (lf 3244321))) (node (node (lf 6107389979) (lf 13422805032) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309487) (lf 8412670172889455689804) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789605) (lf 1130514569895690302) (lf 15369789605) (lf 15369789605)) (lf 3293521)) (node (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 1130496974085505032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503516619794991923246) (lf 909828288926007304) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441021))) (node (node (node (lf 109961364447364) (lf 13422911614) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719399) (lf 837769594705231926) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 134702523695130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826975227999) (lf 855785094202769428) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403094675) (lf 864774699795087384) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 8265060184905422045248) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 137999850012710) (lf 761933) (lf 761933)) (node (lf 3457325) (lf 8191246171619522560036) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 1026932873683042380) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577847527) (lf 134703462613062) (lf 16577847527) (lf 16577847527)) (lf 3162463)) (node (node (lf 30239724216359) (lf 123157785346106) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177416278210) (lf 1130534357481406472) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091)) (lf 83571339624459)))) (node (node (node (node (lf 1204357) (lf 12885426187) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 15302459492) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1130511268005314572) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007157) (lf 738667310608580620) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401546) (lf 9329000538) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365801) (lf 1116992771199811638) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726246480931749908) (lf 1130511269347491872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913))) (node (node (lf 1253523) (lf 864785690750451752) (lf 1253523) (lf 1253523)) (node (lf 105015911276699) (lf 105561572851776) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 1103486374122078256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 909831590682116158) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 864785693569187884) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 1035951068054077536) (lf 14161584323) (lf 14161584323)) (node (lf 61030211084331) (lf 6124949611188743929864) (lf 61030211084331) (lf 61030211084331)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 954863185889493046) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1130493676355878932) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 828747003763834900) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 94568200896536) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 864793391492759610) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 6493992592248802672672) (lf 3195163) (lf 3195163))) (node (node (lf 10805780617) (lf 954863182198259752) (lf 10805780617) (lf 10805780617)) (node (lf 69823350956087) (lf 13422641242) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 134703731900490) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 909835981749305414) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 1008900880974168108) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 138004682154094) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315497005) (lf 6493974564656153624584) (lf 7315497005) (lf 7315497005)) (lf 3375481))) (node (node (node (lf 581639) (lf 954868683447631936) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 15301689444) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 137998642053140) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 7231862348601457147924) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 10201579544) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 1116994970223067194) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 1130534359360454692) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227941) (lf 828753601907441700) (lf 3227941) (lf 3227941))) (node (node (lf 86871821664394) (lf 8456454184) (lf 86871821664394) (lf 86871821664394)) (node (lf 864796144299262110) (lf 1008918473160212556) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074083391570215076) (lf 1103503967247908926) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 55528357437477) (lf 12214550582) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 138001058430984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911023) (lf 5903624713299868942348) (lf 16040911023) (lf 16040911023)) (lf 3359103))) (node (node (node (lf 221195) (lf 1008918476045942860) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 9150449851752004452406) (lf 4228243499) (lf 4228243499)) (node (lf 1513262256791060496) (lf 1130512368456482842) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 14093884496544902529118) (lf 999900282278887444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466515) (lf 1117002668952191000) (lf 1466515) (lf 1466515)) (node (lf 105565532897432) (lf 954868680159297600) (lf 105565532897432) (lf 105565532897432)) (node (lf 123160135106764) (lf 1130525563401519142) (lf 123160135106764) (lf 123160135106764)) (node (lf 3244337) (lf 828759099599880230) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 1117004866230616140) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781927) (lf 134703731048522) (lf 16577781927) (lf 16577781927)) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 136351925076026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 1130488178260787212) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 6272586616372495335436) (lf 2023669) (lf 2023669)) (lf 327691)))) (node (node (node (node (lf 1335435) (lf 737291) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1638526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140427) (lf 1130514566540247052) (lf 51132727140427) (lf 51132727140427)) (node (lf 2040053) (lf 855785093665898508) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 123152416636939) (lf 385035) (lf 385035)) (node (lf 11215841098488869093392) (lf 9150593966940080570422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364884) (lf 134700912476192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 6125057707475405668378) (lf 3178765) (lf 3178765))) (node (node (lf 1499283) (lf 12214255656) (lf 1499283) (lf 1499283)) (node (lf 9224227824150620029082) (lf 1008918480139583564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600452128) (lf 134701986218032) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3506497) (lf 909834889216999492) (lf 3506497) (lf 3506497))) (node (node (lf 123705863954585) (lf 109962706370604) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 1117018060370149476) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 6051198663690790535176) (lf 61030076604459) (lf 61030076604459)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 1116992772475125814) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 15033172058) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 1130496974890811412) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1693419988264583256) (lf 8191048004439824875540) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 927837191354318986) (lf 100065759117336) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388643) (lf 109963645894714) (lf 12282388643) (lf 12282388643)) (node (lf 1549291054346960920) (lf 1103489671851704356) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3326235) (lf 6494001599448057430048) (lf 3326235) (lf 3326235))) (node (node (lf 101715631349909) (lf 864793387331960872) (lf 101715631349909) (lf 101715631349909)) (node (lf 96111964126363120197550110) (lf 123158725116000) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1035953273856082082) (lf 16443179096) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342667)) (node (node (lf 6644129827) (lf 1008900881645305900) (lf 6644129827) (lf 6644129827)) (node (lf 125907840344261) (lf 1103466580228128776) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676941) (lf 738665111585325064) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 105560230330379) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 1130525562193559572) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 738671708655091732) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 819738701105381400) (lf 11879456905) (lf 11879456905)) (node (lf 12819308727) (lf 1035930175990972474) (lf 12819308727) (lf 12819308727)) (node (lf 6241869909) (lf 1130500274633703462) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 792723700276658212) (lf 3326247) (lf 3326247))) (node (node (lf 2214813709) (lf 126452293746728) (lf 2214813709) (lf 2214813709)) (node (lf 35738356162593) (lf 112158642487372) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1103492972534120516) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 125905692565667) (lf 12214681654) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 1130512367248523272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15973843120) (lf 6493920523659648335884) (lf 15973843120) (lf 15973843120)) (lf 3473791))) (node (node (node (lf 1269899) (lf 1117004865827602439) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1026930678417883190) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1130525562596212762) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 954868681233039424) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690034719) (lf 1130500274902138922) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 8412535047308448284716) (lf 1319071) (lf 1319071)) (node (lf 869299194305052832) (lf 1035944470984310868) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 16442392656) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1130493675819008012) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219)) (lf 11543085067))))))
set_option maxRecDepth 524288 in
private def p36655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72411a50339fce35247fac65306da0b741a94fe786aa335c8148fe719f63fd41078bef1a9200f4803c13b00d13fd61aa8cd719f606dc02a8581046e197c32d8653200e026c051816f1fea32a480b8d2b04c20a2c1ad835720630b241ae902ca01f3e2c14e500786aa335c67d81b700aa40a403e8fe70b02194c8078d2b050a0934688807904ea40c4803835b059207dc36d87b50d5602fc22580a8a00f1604814824d1a2209d403c80550ca6063c6c68fd901521aac34286db1fe20b248035031a01e34ac80b9003a00632a2803d00706a5403e1aa8cd719f606dc814807d0b0208dc32f865b0ca60a54130828b046a008c8078c8100ee40c47f780d1195240446a45031851640a403e8fe708963f6405f818f1b193fbe13780550ca602a47f686ab06ba1a141a986db059207da1aac18b0ca60d547efc28f1f930ba41ad43559a920d547fc8ca886ab40a42c082571a56093c6888cfb00aa3f241368079046e194c7fa835506a60d747f74fc99fee3204814858104ae34ac0238fe71f9233ec1088bef1a9201a47b881411fbe32a27e4c28f03823f24101502f838201b4102858303d140b614e8f8b03ed40ae3e286d8a05330b42c09027202e32a48158187205140ae2c09027050a194c8038356a053057c64050278cbe196c329826504d2020414590249fcf160432f865b0ca602ac05680af06ae0ab47f3826504d240960e182349fcf160432980ad015e0d5c1568d2b06ba3f7405880ab046e197c04680d901ae10546c28ca907062fbc6be8ff505ba014c03d8cfb04de08447f350238f8a1cb2810c44f00ae05e480fc0a90d564076342873107b9406e05486b720331f1c35450178302194c142901586e20d5a2c0c5811a913f6e32f86531fb540367f486cc9fcb3f940af807d18591606329900d0b0234ac1b68357202702b415a50118ca606041b783568b03401468885810472335c11d8c2d008e01f404882df1fb9403e0c38fcea01b16048028d11015e02d41428d2b047208ec66b8c2d2017011c0484fcb81da048a359c7c70d6516068068d4906da34ac0c58fcb0b02194c0f28cd7041a33ec80582dd06b540360c5865306ae402e7e58581051e0a1467d8d2b041a079466b50098fb21eb2803c36d1a91401632981ed810207b2801c0d31b093df60418f7ca0031a2436e4fff8fb63ff63e687969fdf3f9c6c24fcb8ca624543f9891903163fbc7e54ffb8dba02a434486ae9fdf194c7f741ed851608c20f2c1e5003207b27fcc65305be0dbc1a94ff78ca63fca7fac16f0ca605c46408ff380fe3fba7f8c1bb03ed3fbe07a815a9fdb0a747f5c0a90de63fa63e286a69fcf035414e86f30cfe1a9c054844d089e2eda7f2c15d02be31846168fe3808a02427ecc45b08ae2ede6ba8f951af916062c083551fba2edc324832f1fc60a3c1428cfb1a563f6448d8f4912393f661088bef1fb216340364fe386aa194c7f0c18b06b53f7e0ae8c609fbb194c459c0ad015e0d6a2c7c1c104051606329835506a616042c780191fb2081c5f78cfb1a920bd41b6836f1b1634ac654812d042222ca2c7c58f0ca60d541a98fdf1a920bd41b6836f1b16078c6958ca903823f740378cfb04222fba7efc65306a6335c6a482f506da0dbc6c58d2b19523f74109806f17dd3f76459806f025a2fba7edc0af01be0e0c1ab4fd98cb618242fc80410086155a7ebc6271f8a19e27eac01b004e078a7e9c62d1fa319e4348c7d70d221f263e486589f9f194c7e6c07f02b53f2e0a78c809e93189c7a44fc985ba35221aac2df1a910d4e1aa80b906a51c1631183bd09ea1272347c68f0e093f1e31186468397072c0e686149f8b1f5c34887b70c7d3ec62748fb09f8718a431f4fc1829e059a7dfc6271f691a363dd868d0e3a0d82178c6350c3e0bc43234fbd9f0200a27ddc62f0cf53ee6348871906c53ede1b182d30e321bfe3ec86fe9f6b192c33d4fb38c3218ac3204fb1832e14723d8c7b10be93ebe36287578f7a1d5a7d6c76b0efa1c327d5c7530ec71f643b14fa98ec61f643db4fa78d1a1c0c1694fa58ca60c7c19082c3045d3e8e15982ab017d3e86144822e9f3f1eec3de87789f3b005c01283d09f3707140e18f889f330c7c7c4808103860a2c1174f9781be01a2208c39b08213e560418461073610627c9c1311f2303b40844f8f8212008c0f44f8d853e3e2e36c87c50de50c8e329832906453e2632983229f0f0cac3364575816202ec0d6456b87de15ac2ba86149f0b186c2a58f838cb21e143de87ce9f0307140e386149eff020c5f58f7d88c610627bdc13f02113de606e817f026e06aa7bbc46b017d3dd6279844488e711342394f7381ba05fc09b81ac9ee303740a180688edf1f143b74f6f826203b408541b389e611220d7c1b3015a06ba7b6c65315c53dae1fb806c9ed311bc7b3c72d1ecb1f143a34411810611842084f6397c2133c5f54f61830606b4290866c9ebf19641b087cb0f9a1c6a7aec4e10c9e10042d78f5b89a619643b18f598fb21f227abc28d04613d5630c86410a8e3d4e3dc87838f9a1e0a377c6590dde1eac3e84f518c1617f42e18f4f89e619b27a6c64f09c2100426c4f4b89ba13527a4c6410cf23d1e3db8f458fb21f5a07ec0fd02ad190e30c862b0c853d0e240848300513d0632882b906620c2a79fc1c90512082a31fc6190c7d) (ReplayFast.packedGroup 6 0x4ac6924cf380963e4a394c7b50e5130ee092863d19c630ec0768cf3025a32248808cdf042632b40258f7aa22b070c132511381da42a2888c37f05fd443e38b8736a21b01f4329824d0461442e20d8092a21341c40544c3b987604ac6795107808e093c0e181e2a20b1f1c881c6a9015144061bc82fe9ecb02a423a8f650d4d43fe67f83071a3143f60408c7ca1f743641b34c1182be436c60850f98ca602041248232a1ef0abc1324fe783823f9a87ac163182543ce016802f186e2fcc86d8c42a1e3057c60150efa1221a8a876c307043d43ae1428356a1d301e410f50c38c32430a86ed0ad1259435e14d8366a1630cd41b050a78cbe196c329826904ce3ee6140823498fb194c86b47098f9a1c22617c7a50dd124b6853892d21ba31b46178bc104223ee46384c2fa1d2437463e8c2f0cb600fc03480af2162177a874c11b214d437663e8c2f21ba00fc06f90e1826601a286ecbc121c22aa486e50df855e078a86ed0e118fa30bc86680ed125a4374634820f21bd439e3a890e58e2e1a92870d0e10ca60a14871c18b06ad438663e8c2f214e24b4306860121ba0bb4634820f01da04d486fcc670096042286ed0a705c231c27cbc0db04ae0ad263ecc7d18e204e47cb8c6d01fe31c4853909521b6319c1708c7d18e224b4634820f02762f027cbcc63214e31f463882ef14120d7c7cb50db80fa036c12b900aa1b31eec38e468b8d161d4263ecc7d214e194c4fa8a65141231c419a8f9785be31ca63ed0a7125a31c44698f9718ce43641bc8c63025231f286ccc6d041a3ee61708c689f2f43645e08c7101fe3ee47cb50d783920a2411a4f978cbe435c7b88f9706fd43668538c71125a234c0938c6305c20de4634821118d9435e07f865d0bf2182c02784a311a6040451c50d58506080a869c64121a319643dc87cd0f951b863d586e0a19f1804863c60b0969429e4ef90c7214e0ce453250cd8cbe04d4098837ca1970a0c2c750c99f3e1472863c65313e9429e32990a713e94316329836d06a5429e85389dea187189c32050c18a56144285fc57904111d963e68764a14f299485f8649214e1c0285fc2b90c5e0b4a853c7cd0e12425a7dccc2f06de318c0938bc10082429a383cfb90e0d1eee3de87baa17b1abc0544f6da15a31ca58bd0ad18e11d563e6875494eb08d46824a6b86ba194c53a8a6b1ed92aa61b68c7094eb29d41988339162d29d6554833514e929ae19b8a6aa1773fc419b82a2a16701fc32990b2a16f061c1ad50b3846608c401180b91f9d42b60c28ff6a12f0ae419c830ca0bb036481a47d78fb21f5c7df4fdb98d6167c63c45018a02425a7b1c0ad01ba3f6a3f9c0dd026e01a2280d0b3052a197c329829303160d5c1c190b70a02338c106821119722f5c020813721591fc67b18bc08a0340140c582930ca642cc85b8ff7207242d432f829506ae0e0c1ae891d122a24643f987f12176176405f8559018206a482e85110a02053c63f50bb8896119423590b91fda03546c18d79099e31ea85cc1510a0631fa85bc6530526062c7e450b584da09bc66d50b3852a411c14990aaa16300fc856508d88b6115c84650ab8ca6062c85550af81ae40ca7f1c0ad01663f8a84ad095215e2fcc0ae8bf6a15f05940af8c2ea15b01a403780b10b0e1762854c18b21513fbe2ec844b20793e36149826f00aa06ec7f7844b0bb215647c6905aa1570b7c1ad50a985be048a853c13b05be3f7403450a582de322c0b88ff718d5425e14a9046a03302a480c86e48dc71f143715081a12e420460350a181ae01a2342cd091f2a341a33fc05504e602a435586850db61a9c33f86f32141428e040828b0ca608c411a8237036a3fba850c6531fe20b241a9835d0545427e0dd855f03f9427681f8ff0a1371ed436d5099841a08445e45097848208ec658509597f630cc0b18c62a127057461f46cf8d9e42463da8696a11f2f847ca8bdea11b33ac7ca8ce8a117035405450898fb21c1a843c0bb06b542167ca8d70a10703440668bc4a10308e45ff507f99d6157c6b646a18f8e1a827f5cfeb053d41f61648ff09eb331a463c855f1f2a31da348c5f50cb23d643d6467b8d2219ea83dc6190d223efa83ccd71095e360a83bcc1b095e30a2804c5470bea40243c050758f8e1b9281fd03f0db541ce02a905aa0e31a9c3e2869ea0df012404a503380fa40ca836c02d0d12018c0fc8693002219fc39683dea0d7116422e8d6ca0771cdc345c0a90d161ac2344c6d90dba19fc34486930e6a40ea834c6ab0151419e05486a70d5619fc34286930e6240ee81d8062a0cb0e1c05483df0d56418e3da8730a0bb062c7fb865306ae0d6c1ae82c905461bcc33f86a70db202a40fd905ca0c31b743b98734a0bf015402b8ce8a0bb05446344ff9994e3fe46a2505b837607e282cc55f20af0e2c1f250558abe0f7a829c0230469414602a865303ee3fc40da8cff051608d2827cd1d1f2a346a826c59f0716133c205504b9f2a35ca824cc771f2a31e2823c65b0bbd411601f8068a087057c606504182be322a81fc7b50d5540f605486af05421be634486f8a077001c1ef503980ee01e4635503781aa03345f249738b8e25ca81ac07d1fc540ce01e8090a053017c7f4c0a91fd21a4a7f3c28f05ba080a2c0c7a50d750d5632f865b0ca61604814807d06aa3f9c147903304c2)) (q (ReplayFast.packedGroup 6 0x17642ac817f215a05bc05980530ca643e48128c63019641248788235004e06d420c8ffb00f631e2878d03918d606ec7fd504988ae116c8245025a1f23f6405d80b902c217642ac817f02de014c03b902521e244447fd845708b64472878c0b90166194c0da81bb22894096065807721f229d47ec816102de014c2ed915b21e202a41af9024a2b702ec05c85d90166194c22b845b22a60d7c8a381b5037608d434251538ae2346a87cc1610b8a05fc10890f90bb6032c87884511a4143c68568161229201dc0bf85c521f23f640b780530d1643c28a4c5db18d943e687c8c8ca1e305842ed91231a4141561838ad094eb3f6405d80b902c217642ac817f031606340b780531eda324c53a8d5900ee032c82a8ffb0422176c68c505588ae116c6a78f951a993f6605c817f03163f6413d826f04ea3db46498d0522ca34627ecc0b902fe062c8568c691912339c13b827119b6337c88690f082c3062c0b08d8b9b1609f413f8ce69b1733ec13d8d5a82c3454c0bf818b031a42b40b780b90166014c329816119f632046548d5b1b1a3f6403b80a90d4e1f1434990551a2208d40e18cd7227604b46c55055a15a320403b816f00a63f6405486a90f8e1b9405683070376218610f82371fc905868a9818b031a42b40b08cf71ab231fc4308d0f060e415422c845d2097412c6bd505590c2343c0dd90ad18fe01dc0b780bb0166014c05486a90d561f1c3da86e50e6208942cf8d7b1f2a10646b9838520a921868568c7f00ee05bc05d80b90166014c3298235004e070c20c8cd31af6083c018845922d105868a9817f031605bc029865f08be45841bf816110c201dc05486ab0f6a1cc48ad91491912339c6758cdf0cea45aa8a4c0b922e24524108820f188545c632f818b02fe0dfc05c80b30ca606d40db8a75046a310c33a8c8b1a1245ae1af84cf1611452622f816f00a601dc05486ab0f6a1b6c35387c50de6197c0c5817f06fe07dc16491710cea45ac8a48c9d099e29a28b8c0b90166194c6828d19046245be11b829ea2d719d48a4835f22d629a28a4c07708be2c248a4916b899e3472430c65f031605fc1bf845f215a05bc6348c7318c631b433a821106be21848a44161831605fc8b0845f215a05bc03c816118d231cc6318c6d04220d7c8a4516188be454c856816f017602cc029916121ba31a48b5903918d63f6c054859f1f2a10643558f5918ee0e143da916d8e620f7a8b5d0ad02de02e4029910d1ef62fdc6338075005a083c8b4c0a922cf1a9c3e2869300c5458622f915302fe062c0b7805300ee02a435586ad0f6a1e94398877102c2456c8b08c9322be32728b0c45f22a605bc029807701521aac3da873102c2456c35687a50ee2062c05c91670cea45842678d09221a057c60f5167817234148b2d10d22c7057c609516182de142a8afc675099e142a8aecd051a1219d42678b8aa2b702ec05c80b300a6194c1fd8419004e0e1411a8cdb20aa1a120b0d153016602ec0c5817f08be05bc029807701521aa43e386e50e721ab43d2871502c210641c28f950d561ed4398915b1912415464c515b831a05fc32e8527016602ec0c5845f02de014c03b80a90d521f1c37287390d5a1e9438a8161082a106c35387c50e8e194c8ad8675060e0d040cc8adaa2b7354428c846e82c301dc22f816f0c92194c8a8915919ce29d45d68d4f099e167c56a8221171a102420583090cde05828acc6490ca619d41838ad906862b8c26784cd098e16742cb8ceb1762455e16682cb0d2145463299151192545562cf8ad4a2a705fc88b5151993a0c1c2cf84cf15a93fee7fd81f882c316dc1c7839102c21a428a7cf8b03f545366818f7b1971452e2cf8d04a29309f402980cd2189402e11c8c13201632f28a3c26f017602e42ec855903f23e2e7c582a2a28b08d464551438f9a1ebe3d785f492670cd4499514183760c1c89fc237043d29a63298a6906620cdc56c4a718ca629c45848339155944f611b8fe2a277014c107803100bd44e6183833ea26f424437b4a75817202cc32981b5037629d289ac5590bb144ce6888f7b19ad44c613b826d1a3144be05d80b908aa11646b98d8d225b15ec2ec512b8b3e35ea894c27f1a21449e1af82a2a24b156410251238a3211d2890c0bb0172447e2b985d8a07f117c7ec4a99a07e07ea534c65315320cd4534511d993a3e5464c511b8f4a1c5288ccc8b1ef6321288bc0cb2223033c65050f98bb632a2806c0a9201a0672862c0a9204b1a9c3e286f3054533ce1ae8cb5846e0ad261dc457015130ce30686010ca6049402e8c3b0422083c6198cb91a2a3dec6818cb5016a02e405e8285050e34bc1768d49162e048c1838023002e009420c8d3903c6167c1538a6b94d62aca65acf7b1a0609d40dd812500a618343008cb51922405c0708d2f05da01e40bf8b17024605dc1838023003a005c05f844b03c602a411b86af043e333e3b986ea996b04b46a04c438ca632d467f8081204930ce61d8211024a18f432f8cf3186632340938c432226444262dc2df218930ce31e8c3b19e6083c61980ff024e321485690db212930ce667863d187633cc0928c5b21f230ca62dcccf024a04b462d90f980963e42692cd2519013dee0e190f8999f18f461d8cf3041e32140968cce99e7083c1088125220233ca692c3071a2133ce65a8cf31886) (q (ReplayFast.packedGroup 6 0x1dc0298d79019e114405486ab0f6a1cc489285d90ab246042b88d6ca30311448bcc05307c5449603b84cf1af2033c0bc805308a202a435587b50e621aa43e386e50d4e1f143a380b7016211a46b6912522f2087a8bec00f07b9449602981b5002206ec1ef912519d545e632e865b046e45e40488097009210fa8bccd7908a2197432d8653088a307c0438ac909fa11ba88bc4cf02f201dc8bc912f22231a1488b9110a2f335e422890cca2e708e42805167a15635128b0cd4f052642ac69c512f8ca644ae040828d046a009c2328418a22f116c267807702c2197432d90cd0106119420a8419004e0e141ca8449222e036481080bf051a342a866c0530ca634246bc808118fa0a3406790cca223116c267807702c2197432d86532222020c23284150832009c1c283950892445c8108d0b051a08d2810c077019e408288bc65304d609c405f823501b633fa888c0530ca6327468480cb010231f414690cd846a33ac0e1827b2127331c628c0a9041e00c48b3416182fe05822fcd12d1ae1058688b8161215a02ec05c85f918a231dc7ca912d22f931460bf8c50a11b0c1c0a94fe588a64212628c18d02c243f4628908d017202ec2fc904d06aa09e48888c5f9fea340a628d08d02c244442fc912f18be42b487e903902de014c054818b0d5a1e943b886a90f8e1ce437286b7207205bc05680b3120e2c246288d4d19263e540ae815f1a9e312c609859f008a442c2044c518ca60c1c6288ad915aa3e5433a912a961332a46ad8fe5060e08dc0a9800d043d241e6828c8b2126343c68886750a0e06640cb8b09219a241a358c6b10151317e0bf8c5ea2a3138c18386490ca6167c26784d108062b8c1118225080e2ed43389160a27b36342678bb69fc743f4683912d1fc54136826827704f235348968d5aa09b43f46828d07225a44a262fc18d18bd3f8e34284591a21325e894904c98a332640ae815f18a2306c86d8fe3192e330a62fc1610bf2317c897c0bb017244f481f8d73225e451289ed12d1ae611446b84c5f82c243f42fc8c4f031643cc13b8307215a40e40b7805301521aa435687c70f4a1b9438a908d227a35cc6c68ca71f2a05740af8d7b18be30a42cf8fe3046e088a89ed0f304ee0c1c2678bb70cea0d0489e8c991f2a454289ec65d0ca606642928adaa1e735346ac8f95099e353a627c685099e343a2fcd0ad02c243f481c816f00a642348b985f9190231ac62782790151413668282791ab517e62fc9173211a42b40b090fd207205bc029818b224234146ad827901521aa43e3873921e641346a750f3a15a058487e903922e605bc02985f9211a356c6828279015202ec05c80b3182d142e33a850a8bf3058484690ad21fa40e48b9816f00a644a40548c4f02fe17e2627d173211a058405d80b9016645f460bd179083117e6856816121fa40e48b9816f00a6423489480a90d521f1c37286b7222202b405c80b30bf2305c84a9093060e33cc0a9800d01ce087c627823700920242849d0931915305e2fc90ad02c243f481c917302de014c846912901521aa43e386e50d6e305c1838153001e003410f82372301305e856816121fa40e48b9816f00a6423489480a90d4e1f143a38693222202b40598d0b1916057c60390db008a024c658841b006211bc0cb80608bf342b40b090fd207245cc0b78053211a44a405486a90f8e1b948888295029e461460b85f9000a00c48798cb117fe44f410f45f98cba17e489fc18d0a4d17e60c685f8992f06e489f4c1782be322c64281b9047e087a2fcd08d22e642b40b090fd207205bc02991290152053c0a686a90f8e1b9434080bb016619742fc865b0c16325c0ae815f231203b460b9187231612741db8419005211140da8fe3002608dc1c5821f1a11462e0768110a313194c62b8c6118be146433a8adaa30f02ec05680b3082a024c60f84cf1851305e0b090fd211a44a48b99111215a40e40b780ad017201340228c0719e6305a64bc16121fa4234894832f22e64444856903902de02ec05680b9016632a46458ca719e6454464b8395083146160b090ad0172070486d8205212a012c8c1c57f03d14606856816121fa40e48b9816f00a6423489480a90d5a1e9438a86ab0f6a1cc488880ad01720f7c2ac917f84120ad4164835d067d33ce02980a90d5a1e9438a86ab0f6a1cc435487c70dca0e1c1ef8559040a08240da82c9043e33cc19f517d82c243f4856917ba1ba3f6c640440b8b3e102a894c277225145e635587b50e620e14013805322ef44941ef517582be30a28b9d08d22e311742278d849ecb14647b2516b9fea35128b2d0910e95410e8218c8ca2c306fc0de85b70d21100e13b8307001e00440a984030449419e0299066a2b740ec1f151459f2a35ea835d06b1aea11546be5121831a356288ec6a7015126161af8307130944468469046a1f315fc0f2508da24205827ecd13104e2341253ac0a91fd61a9c3e286f3224e341411c8cbc82c342b40b780b90166014c32f865d0ca606340c5817f1fb229d46348c8919ce33dc8468077019605841bf8cdf06be40f411b823119b6149c6779025860e146455741618bb6058253ac0b902c205fc0c680b300a6194c53a9025194e032c88885db1a520d7c8a381b5037643e2888d02502c2063410885db1a5143e611a8d0ea04b3f6405d80b902c2) (ReplayFast.packedGroup 6 0x250c13c845d00ee014c0dd855d0abe45447fd50bfa21a01dc0bb8307208e3e546c68d7308ba09e402980a90d4e1f1435587b50e6242fc35687a50e2a1aa43e386e50e8e0a0c6c1912522ce15641028209036a0b2411285c706854496041838522c142fe6c68d7308ba014c67b855f07c5156e11e84c71b1a090c7ca8d7308ba020c03b8d0f18fa33dc13e855f217e156c6ac8177224942fe2638d0f019a42fc1408d28a24b020c63e8cf71f2a35cc892906722a30844694512581060a0455d4243898e090c886c0cf1b0542e667b8d8d0c1218043298d73176b15f44b0c55f15bd19fe140910c848708f42638d8d1af611641218d590ab6343c2cf867f128733dc8b590468cff08f42638d8d0ab6343c03b81470ca61574694821112c219fc85c89428abb05843298285224a0d5a2adc07702c2014c329808118fa0a2c8028cf7046a0d6c1ab823704fa06d40e182c906ba334c10781f70dba1b643b987c50d5e1bcc054829d02e234a480b8ca6848708f42638d8d08b201dc029817704fe02a435487c70d6e1b9439c824321fa45446874243847a131c6c6845900ee05dc029827f01521aa43e386e519ee090c687859f060e06ec1124243898e33dc11e8d8d08b201dc0bb805304fe02a426484d1232234a4108808104fe02a435587b50db62ed432486531fd608dc11981b503863fec0fb8cd30aba156c16582430d21464604086a90f8e1a0435387c50d3e131c03b80530ca60a048868231046a30a411b81b5005a0ffe84983ff2041463e7fa8d3ca31b02a435387c50e8e1aac3da8731010611c420d83dd070a105a8c5cd4d06ae0db469a518982c2194c863cce7218e0d5a8c3c2c906b546161ca80db0891431e1b68ce29ab70d546ad44c78c02131c7ca90c69a57014c67d8d2b1ad608440198062a2c3105c20d8470a17f033406180cf1a1634848868c22a12700b4044506f827206aa7b3c0a90d5e16763b987a70ba513366be86090c02194c2ce44c7847a133c6be903f02f201dc0298d79019e131c13580a90d5a1e9438a84cd1a123d9c6a7828f050a33ac68e82110cfd3d9e32d8f670506177a7b3c4cf20de35f22cec57d20fe2b82266c65b0502177a263c4cf1af2033c11e8d7d098e133481f817900ee058402986531ece424c684827901521aa435586ad0f8e1ed43d286e50db61c542ce90bf22af3f246a750bf9afa196c32983070cea214c05f8adb01c2177a56dcd790cba194c2938c9d0a322b6a2cec27902c2194c675859d1a9e0d6c1ab82c922b1167667581bb04f22ec40bc80770c920c1c33a821f044a0d0c2d8859d22ad424e0298653010231f411a8ceb038609f48494f67899e35e4067823d1afa40fc0bc807702c2014c329846d07b63d9c684827901521aac35687b50f4a1b6c38a90bf21e60d6c1ab82c922b233ac16e8d38a2b3014c7f882111a720db468e50bf899e35f413c8179060e19d41a182c9217e41be0bc827922b13d9e05b823d099e35f481f817900ee0584029865318fa08d46758023036a070c13e8cc70152083c01886a70d561f143da86930db6017c0fb8d69824a29d61648122847b29d411e80831f2a119420a84191ae6106c1c283951ad200cc6c1807700a6033c2278c5104d60a1c14882931a5233dc6ac821102ee45a2628c44f019e17642ac84711ece459a11eca751af613242688bb5029e01dc02986491b06033c2268c5104d60a1c1488293051a34a467b8d591a1e08440dd817701521aa435587c70f6a1b9436d8feb044a3fc411e85a122ad314653a8d7b1b061134067816100a6194c62891611a1e41bc051817702e23564653835b06ae405c16482e906ba34a467b918184223e2a837c5d90ab229d46bd81610ca646146ac835b20de460482bc44d00a6415a8c2c5d90ab21134067807700a609dc05486a90d561f1c3da86b70dca1cc42019167230315c46b9516780a60f7a8b0ca751b06033c03b816100a6194c0408c7d046208d467b8237038602fc66982b1041e34a4137814b1fd5314653a8d7b1b0631448b38d589f173e2c7f8512586da3512837cd7b089a033c03b80530e621ed435580a904ea0ba467b5021829a004a628ca75016202dc22680cf029e01dc02981771576343c13b80a90d4e1aa43e287c70e8e1b94238841b0802107421182231ad230a4560c23720dd2aee029865318fa08d467b81c304f631446694a7594ea0a4c13580bd016a133c55d90f31a9e354420c838520412aee53a8291050e09ac05e80b5098e13342678179029e01dc0298abb15823e5420a841908360e548928cef1a4235c46b28211019a116c0199168a24b05e403b8053019e1144888c0a90d4e1f143a384709583014c3248bb11af2347467580cf08a206ec10880a91ff61a9c35486ab0f8a1f1c3da86f30dca1b6c14f822503ee16c42999156957729d414684cf02f2444253ac14f02c2197432d91250bb229d4041841508320e5405f844901b2149c2c38653158213f455d4a7594ea133c8b0512594ea133c2329160a22f307c13289858476261253ac32f02f2053c03b816100a6197432d9117042e09dc89280831f2a119420a8419017e1764013801b070a0e54060844901b2023406d85730afe079c8c08d7119d2326468d8451042229d28c0c17900ee014c22d9021199633bc6508d21041e29d2892c4cf02f2)))) (q (q (ReplayFast.packedGroup 6 0x8f40b085110a26014c55fc38b07ba1b9e39687c50e8e11d21ffc23d0cb611ac2ef8161017a194c02c823d08ce462c11e846b0cb6177c0b080bd0ca601641ff8d5109930d5c1b68d3c87ff08f4235865b0bbe016411e846309920ffc6a78ff51a710ffe0a784c900b208f42358d5b07fe09e422580bd00ee014c1c5859f157e08140da8225203a1b9a55fc6530b0e2afa264c059047a0ffc23180bd02c2194c2648ac71a9e0d5c1b68d38958f08f4235860108ce18242be80591ab602f40b086530b3e2b7c2af90c68993016411e846b1ab60ffc13c8463089602f403b816100a6194c0a880a90d561ed439886db231206ec2af905703fa461c6a743ff847a11ac32d85df00b20ffc87e8c5f1a090ffe02c823d08d6356c2318467089602f405b807702c2014c30486010afa053c56384c907fe19fc6828cdb202e09f482c90a520750ffe02c8c1307fe405c0b88bfa8993197432d8085084611142644ac78ca634246a78231055e0d5a264c653158e2b242e38ac487ff016411e846b1ab6118c2258c07180609f41ff4059847a1324067805917512af62338d7080b3132406180cf184601f40668d211a560c1c060816100b21824300865307b62ed488685db210a36142be841519de10d42af83f91579443614180be976b08f42318bb4a10b176c36ccd791b0a167c36c4d2b984619fc6854bb58992033c06180cd013a08f40298fe51af23484611838b0cfe342c0df87c70e5e0f720dfc6b70dca1ce40df46d987b618243008653176a33ba264c23d09920fec231910d0db234ac8428d6588a6447c5db4d2b810608f42318419072a3e546ae81610a22144c20a841b19d234ac2ed8d1b210a0844019805300c61a5c3da874b08ed34ae7ca83fb176e114c6b846d9a21a08f426484631a5611742278d85223e19f6041846308320e541c280250bb609dc03b816100a633bc6908d650376084401980630d261f1433e86d900263fc407382c918ae048c09a8d3ca21b08f40b084c908c61444289808308320e1420a841b1a5609dc0bb807700a602a435386ab0f8a1ed43a38731226611bc8424f5b810610641ca84150cb60a0c05f80db0365132611e84c9221a3d6c5d2512d852244b27adc23d099244342268ba9895e35c2367c35f156519c6367819c899334ac13b8177047a01dc02980a90d521f1c35b86e50e72132433881bf174919c6264823d09a245ac88f8671174b12bc6b64671847a058426885110a2634ac13b807702ee014c05486a90f8e1b9435387c50e8e0c1c27c91a303760894200847320f1158602985591ff608448a944d188ce11ac6ba44c99a5609dc03b817700a602a435587b50e621aa43e387390dca1adc183823d09f219242b081bf17620f741c6c6e500ee00441c6822509c6165c7ad41bf860e09dc0bb80770c92194c26884c90806167c203822510a2088c571841b0b6e06e40df81bd046e19c40438691174a2ea402380988ac308f42b091711afa1e5e235911e8ac34644695827700ee05dc02980a90d561ed436d86a90f8e1b94183823d09f21924329917119d634740dd8211044a087c82d85b10a66168c2b087970f9a1f6c33b8944a32345c42ed8d7ca2e334ac13b807702ee014c05486ab0f6a1cc435487c70dca1adc20191329fcb11ac6c24d2b82ee08f403b919107f634ac8ce912f22e23f945db519d87f61a1489dc44f1a1541068208c069a57118c0418419072a0e140138f95065e014c329919d18fa44bc11a8d8b050202a435386ab0f8a1ed434987311a5644cc89d8ce8a33b058423185110a26020c20c8385082a106c1fd868522661cb43e2874708de342a8c8d191233a114c22c8d78a33b464413f8177047a01dc02980a90d561ed4398919d21fa34248b09192a33b464413f8177047a46541ff919d047a05dc03b919f234712bc674519f84fe014c05484af2277020435587b50db61a9c3e286f30d2609fc0b080530ca6346c108919f046e08cc01181b5038607dc66182c9227646860928122a33f09fc14f519d84fe01dc0bb805301521aac3da86db0e620f6c8cd8ceb20fe347410881f900220f928cdc07700a6466605486ab232f1ed45ffc73104850ffe040807700a602a411e81610ca60a047bd867f046208d411b81b517fe40841ff8d6ca04319742338511017e038429543ff8d521f1c34086a70f8a1a7c03b80531986306c01883fe97ff01dc02980a90d521f1c3408bff0062465c675838b2041465e029855f041e3fea5ffc6a90f8e1a0403b8053198e2ffc1c5802d2041465613f807702ee014c05486ab0f6a1cc46848cdb20b2464e2578d06a0b3014c82c5191847a131c6be9191095e41aa8c8cd11010231f41978d8b02ee01dc02980a90d561ed4398916122d712bc6ba5161871644ce02983dc94eb1aac3da86db0d4e1f143498d11010231f467d832f1b160584029865322660a0410781b7227608d40fb8125004629d2263c46b098e447e148911e898f176c7fc84c7095e45468868d6d224b11346b8510d88aa113c6bc4ff984e209ec66f44c78bb611ac0bb807700a602a435587b50e621b6c26384af1a0e156c146913492870a342b885d88ab7014c3298ce91a0e346c040828d046a08440da81f8898f014c866824387160f7211ec23d098e090c7ca8d730ab6443485f8d59128605c47fc49439b1a) (ReplayFast.packedGroup 6 0x176c5db469f87fe1a7c2ed8d8b095e306a833c081050202fa60dc1610bb601dc0bb805301521aac3da87311a921aa43e387390dca1adc35387c50e8e1a4c288851319d235d4237841b183635b46aec0830829306e02c8077214a108c2058c1b0cfe341a6a4c05320b11a7e0bb83ff00ee014c233846b08c6362c05486ab0f6a1cc434f8ce922c233aa34fc07702ee014c05486a90f8e1ce437286b70d4e1f14349846b08ce118c02c869f1ada357485284048d3f01dc0bb805301521aac3da87310d521f1c35b80590d3e0c1c686d17d02a51a7e03b817700a602a435587b50e6229d48ca855f1ef6419c82b820f198d0ffe02c807700a60ffc661869f1ab2339c6a681791f2a353c2ed8d8b1ab602a435386a90f8a1f1c349873922664502661c451089a412a34fc1770d3e0ffc02c807702c2014c32985db1b1602a435687a50ee245c46618cf719f619d456c889b0a0e0c1c28c8cdb19120a0407080be998701dc0bb805301523e5435487c70e721adc35387c50d2605dc02c807700a6194c8728cc3060e2b640a9800300c20494686840b219934360b0905522323522661cf950d5a1e943b886a90f8e1ce40bb805900ee058453a8cc30cea141c28a91571a19439635487c70d6e1a9c3e287470d2605dc02c807702c2014c003800f00c2018c0a98125041e0c1c8a690e52233038488c51718ca635cc6ba867515b20c1c68391578502455a8adc05301521a9c3e2869300c600147fd51578ca60204118914f856202fa55dc0e103591a7e1ff805900ee014c32480b7017a112c55d8d59175a35340bc8f9508d2353c6c58d5b01521a9c35487c50f8e1a7c35b86e50e724504003800f00220e3c1c88153229e3414184859f171a0884204866f0b6e454e20f8690a29f194c33f8231182608dc2118088a283102c2028d05084619fc60951339f2a353c029865d0cb60e14003838900c6352c1078cbd07e2155402790db088a0f4a866c6751af5330e6bd8d0f080a19fc2118c2895770ffc0298059219a112c03b81771b1602a466186ad0f4a1dc455d9132985b1aa43e386e50d6e05dc03b8bb714ea100c616513382ee112c67b850b19f52aee8998aba985b1aa43e38739089602c405b805900ee2edc202841b083a108c6b58c2d0092024a55dcf950d5a1e943b886a90f8e1ce402c8653157629d418383eb15712aee0bb844b017a02dc02c80770a162aec6bd840b1a1d44ce35487c70d6e1a9c3e287470d2605dc22580b100b201dc0b08053000e003c030806302a604941078307229a439488cc3790355439688c819708e9330e02c86531ae633a46ba867515b20c1c6838f7b1986083c4ab50cd82ee112c05e80b700ee194c23284691ada33a413d80a90d4e1aa43e287c70d3e1adc37287391aba101400384031a0e19fc1188c1b046e02226aec27b016202dc03b841b083a108c6ae8c1b0cfe01246839141012942960bb807700a6001c20180631a0e083c7bd8cc287ff01dc029844f07fe176c6c590cd1ab205e485250cd87fe176c6c5844f00ee014c0bb90a581521aac3da873120b1415632e852700b2194c6c68ca914ea146482a505987b60f741f183850716317c83f8d7c87ff113c03b805307fe356467381790bb6356c6c5855f22b51cde609867f1a090ffe22783db00ee014c0bb83ff1b1611b405486ab0f6a1cc435487c70d6e1a9c3e287470d2605dc05880b7089e016403b816100a60f741f18385000e003c20b806102a6106c092830708de29d428981970abe06b464443ff88ca05dc05e80b7089e01dc0298653047a02a413b827b219a336c1c5867f04620f7460182370e6e108c8729092847b014c35486ab0f8e1ed435b873107ba052e0bb805900ee003c1c58153060e433202cc0590296032c06680cf1aa2348480b8ca082970ffc0a5911f208e0ffc11e81610a2219748529058829708f40b083ff0cb6052c82c85df218f144432e90a5a02e14aa0a5c14b07fe176c852826b0bb215c48a9826f19d142961ff85db02964164842c16100a6194c149835706b617641ae82c90ab215c48a98ce90422453a82cc14b047a016437dc4af1a99052e1ff814b0df6447c823501d81521a9c35587c50f6a1a4c3988061176b001c1ee46fb8296411c1ff814b176a016480e908502c2014c32985d90ab235446778d2120b20d5c10883e106ba1bea842ccef04de348237dc73705461c5c37d5059870a0e2c62f8d78a03b0a4c6a84bb5829608f40b083ff0a22144c02c90471593113c0298ac905261b9c1ee83850716317c6a7414b847a05841ff851100b2052c2078bb49feb194c0b88fc919252ed632e852a8297052c1418161047a0ffc2888f5b00b2194c8ab805307fe08f40b085110a26113c55f4ac9889e17642ac8ac8881f405c6a8414b80b20ffc2ed8d5b08ba01dc2078bb500a62b1c39887b50d56052c0544ac788ba0f6c0298ac7070a0e2c62f907f07c5317e0418418976b09f46774ac788ba44ca207c05907fe176c6ad845d047a0584288851300ee014c563840f176a157c62f8ce704f2405c054817119112ed602983ff047a0584288851300b2176c5da8d5a98bf0f6c329907f0abe020c20c8cdb004e3ee25dac45d15931b9c1f1440f88ba0f6c35386ab0f8a1ed43a3873108de0f741f1841b070a103c83f4ac780b20ffc2ed8d5b08ba)) (q (ReplayFast.packedGroup 6 0x3464211841d04223fac6098ac11a95141e23283ff801e01dc0298cff1a0a09c40a4c23d0151003e0b083ff21fa0a0c007844b0292141c7f185f9207e15746ad8459081d157681f805902c2194c20f83071ae2211c81045078292112c22a845b081f360c6bc8f5b0a210526225844f08a611346618bb70a2244b47ad8d6c801f0ffc14181610292003c0bb840f1fe9003e1ff828302c2194c7e4800f02920ffc14190fd00b20cec2fc8d510cde342c2858d8486772af419d8d0b0a0e354420f850b8ca60c1c33a8ad88a0f361419dc4691ae1003e0a483ff231e003a184c0a9214a1aa2007c14907fe43f403b80530612176c64b80a91aa2003c03b805307fe43f40a485db192e0cec054430982920ffc87e807700a60c242838c970152354435487c70e72052428383ff21fa016403b8ac70a16118c7f2838f1af1141e2358d82861305241ff90fd00b2014c1848c971aa201dc02980a902920cee02c865313720c1c56c86751b090c2603b86490ca611946bc8d511766342c1c58277060e02a456a8ad90d52166c2d086730f8e1adc39c855d02a505261ff828300b20584329833b061205dc7fa80e1017e0524423430987fe0a0c0b086531f920cec1ff828300b205842838309223e19bc6ad8d591a9a3e5481088971a9d19be14190fd00b20584329841f0a2245ac7ad9193060e2b54423859f204235b220fc6531ae6343c6c68f95060e45546bd430980ee014c19d83ff0506141c82680a90d521f1c39c90fd00b2192432985db083e2eb46828d5b1a9a3e541848d4e8a0f0cec1ff90fd00b201dc0b080530a0e176c64b80a90d521f1c39c800f1a0a356c6ac838f0a223d6c6a7400f8d561ed439886a90f8e1ce435b83ff21fa016403b816100a6142c2888f5b07ba2a64007908c8a17016403b8d8d1a1e42fc1c78d7a8a0f0cec1ff828321fa016403b80530bb6325c05486a90f8e1ce420f8d051ab60e3c6a78083182d107e19d83ff050643f402c814702c2194c20f80e1017e211c44d86751a49107e35687a50ee213e41ff90fd00b2194c82a867515b2141c18385191915102627c821d1ec90cee1ff828302c2194c7e4833a872311a469a438f8716102a19dc69f067605dc26484671a990cee34f83ff21fa0cec64b805900ee014c324865301521aa43e387390a162eb46828d4d1ab63e542338d4f1ab20c262cf914115aa2e34204838f07220c24337841f08421a42285c3ff21fa0cec64b807700a602a435687a50ee21a7c02c8653185a142c39d830715aa2b642cf85c715a615e46b984631ad91cee68784671a0d1a7e19d83ff00b201dc0298a7502ee13246ad84631a9e0e2c8a0873b0f6a1cc434f4a7587fe43f419d8c9700b201dc02980a914ea1aa43e38739175235646ad84631a9e0e2c8a04ba987fe43f419d8c9700ee014c05486ad0f4a1c5435587b50e621aa43e386e50d6e29d4058828300b22b1c1838153001e00348b3821f0ab208dc8bf4ac7a1fa343c2318a998d561ed439890fd22c2342253ac33b07fe01dc02980a90d561ed43988a750d3f1a7c6974a7580ee014c05486a90f8e1adc35387c50d260f6c27c846d016202dc1ff828300b2194c4dc830715b233cc55c81530cea35ac072800301ce0e540308c61082e049402683bd021526e635687a50ee201642858a748d3f0a0c17082090ab20f8a19dc3ff21fa016403b80530c92194c235846508d2132419d8d4d175e341c6b98d6d060e09dc56a8ad90152166c2d086730d521f1c35b86e50e72054c201855d8d3e1012264c17702f2356219dc07700a61324054833b0aba09dc697455d87fe43f419d8d02843b19740c885190a4e0872264c33b08ca08f4697433b87fe0a0c2ea82e1041108763298ad1170a2e0c10e833b1a09052e35587b50e621aa43e386b720ae459c0a58d4e87ff05841ff84c90aba176c1aa903f08ba41e22aec44b089e431c66144c989922a6432983ff050a05841ab901700b2197486385270aba322467b8519111e3e8a2aed01713720cbc2ae85db1ab52a6654c84c987fe194c142816109912a6605b83ff050a058480b8a99158e05c44dc902119312b1e54c83ff0bb60d5405b8653050a05841ab836d19c6194c142816106ae0db42ae90211a6915765828ac70ab92c160b082850ca60d5c1b6901719212b1e03b805304fa3d9254cc3ff02c20a14329835706da405c54c817119212a662ed83ff06aa194c142816106ae0db4671816107fe0a14329835b05920d5c1b6901700ee014c13e855f1532083c6488c1119712a6654c80a8937305e40b88ca6912f02048a588969127356c67386090c02194c1ed855f0afa224c5c48ad3017e0a0468282a9043626e21ffc3ff1aa20ffc02c8161158e2c142ed8ba908ba3612582c44b0bb640fc6c6845d08b245148b84ac798360ffc582817700ee014c2ed8d8b01521aac3da87311a922b1c5d44d4980a641648b54b0580b218243008653016e02f4233846b08c63f9455e8cef1af215f42af8b8915a62e2c2cf8335232a2c141578230983705dc03b805307fe176c6c580a90d5a1e943b88d851b0605dc02c850a8d3f13bc07580e90d210ffe60d869f19ce0ffc0b090cd0a22176c28986fb0dce3522866c05900ee119c23584631a9a356c6a7855f0716415c8a0872f214b1f1c39c469f8d3e306e2278453089a) (q (ReplayFast.packedGroup 6 0x2a4018842320e202222fcc5db215a17e2337cd110abe336a2fcc0cf0896000c86e8053190209fc2fc90fd20723f6c2318059231917e60018c8104fe033c22590dd18d2157c3378fdb08c617e2337c00300a63dec33f8c6717ee083c83645f980063204634855f07b61804304857d04fe033c225805300b231fc33a88a90ac302a435587b50e6245e22aed0ad18f5156e13d8cda881f44b47fb8c7687ff000c0b080cf1fee31ea11ed0230d25029e00181610ca631dc683905302b501660bd90ad18fd0036029807b2076415a001c003019a033c690800d0006032c582400f99ce356c30486010afa35342af8b88801b058402c8003019a030c067800d0c1218043298d211aa2361469583070a162b5456c8d830b3e171c6bc8ad31f2a118c207857c801b000c06780c3019a03040b08d2118460a1c03e80bf08d611a48674003847a003c001800d07fe029c22580a500b201dc3298d21223e33bc1088f8d1282086c4aa40a7814e34821ffc3ff0479141e1af8aac87ff0ffc00680031aa2141c6b88f951af2115c83c4507801a112c88f800308aa116c6bc867d1b05131e5348a7087ff08f400680eb1a0a44ec34283fb08ae131c68740eb889644bc4a19150801b003c006904681d3014c1088506814f342c14580e8801b003400181610ca60a4c1ad80a705d233ba053c0a701d609b40b0800d0723194c152c29306b60b241ab835d0487014c8c040eb801a0a4c053800301d30584329835b05920d5c1ae80531a16020463e9005046a33bc11b81b5042209bc816400d847a000c075807700a6029c00780e921fa3f6405486a90f8e1b9435b82431aa2000c02c80770ca60c1c4238153001a039c10f8237047608e462b8c231996447c02580b10121090e87e8d0a81d303a411ec00f208d052602980a90d561ed436d86a70f8a1bcc10890ba81d705dc6a840e981d2029c00180590ca633bc0758d5081d3029c001865319de342c6a8827b01020a3411a823102ee06d411b80e8814f000c0078d208007003c001844b014e113c229844d19862edc6b29085209e12bc229844f089a2edc02c865319d235346b68211225e15748ce40eb84221572001c00f0cb6000c2ef40e980ee014c05486ab0f6a1b6c02c82111fda07dc1648a68800705240b0865300060a4c1ad80e9223e0b741c840e9801e03a40759085216a09bc4a18ce881d70584329829306b60b2403b805308d611a46748d73042209bc0bc90a30152427468340e99a3611a44a1912d210a17e467f40038292003c02c807700a61924329823d000643f488f8fd908d6119423484c9175e35b46b98d4d1a0e02a418386a915aa2b643e3859b0b4219cc35b86e50e72100c0a9840501d603a48a940038292000c0bb86fb0991000e0a4823d054a003c03b8053000635346738943042209bc68281bb0ac2176405a80af1fd608dc11d900a8007052411e807700a609c405486a70d521f143e386930d6e090c18380028487003c03b8053029208f413880a90d561ed436d82a504860a344a185d90ab2156a152c05900ee014c32980b7017a11ac23484c919d2353413d821101521a9c35587c50f6a1bcc36d8feb054608dc534823105923fc4683423d8b8a003c02c807700a619243298d191a362eac0bb8f9508d2250c68e912d19fe43fc66f8ff903762b5456c85610152168456986a90c5a1f1c2b186b70f1e054c3e680eb01d21eba0a4c00f0cb605242ef414b8cea157c5c54149847a016432485c502920cbc14985d90b0e15fc2c28b3b166a2ce430d8f48829308f488f8161029205dc26485110a262b220a4c00f00ee014c0a4913101521a9c35486ab0f8a1f1c3da86930d6e1cc40a58003060e339c1088bb500c5000e02c807700a6194c55c81530006018c030859118662b5a0a5c07700a6003c89880a90d561ed439886a90f8e1adc10b805921fe34320a4c00f0292052c7fc826f19cd052e0a4823d00ee014c0548243225e0a3489a814a848701dc02980a90d561ed436d86a90f8e1adc35387c50de61a4c02c8cdb1a0a08440318003000a054c0fb8331054505260078d1919fe44bc0a4423d801e196c2ef82a5017a0584329846b047a3f24264423d854a02f40b086531f921194007807700a60ffc89880a90d561ed43988053047a090c6a743ff88ca0a9487e83fe854b003c32d85df017a003c0b080530ca611ac15280a302f2132467b8d2906ae0d6c108835d0592141c7c58d0e8a0f02f405b8653046a08c40da823720590a9600782a5042e141c85a85f984ea337a283c2a502c202f4329850706b60b241ab846500ee014c05486ab0f6a1b6c8cd915919d50a9632980bd02c2141c1ab835d08ca02dc007807700a617e411a8231038608dc337873b04de32b4018821300c61a5c3da86f705491cee05e800f00a6337c68e8c43071600c4107869f80c61a4c3e2872d07b919be05e80b70ca605841ab835d0bf208c411b846500a602a435587b50e621b6c3378fef1fda1564108905719d519be0b080bd0ca60d6c16480b719be310c10790508bf3014c67f8cdb04de0844862455d860e2502283c465017a02dc007807700a6194c2ae8507046a070c0a48ce71a3232f41378211006245a20a4c00f00ee014c7fc81488abb119405880b7001e01dc029913101521a9c3e2874708e208f420d8ce71a9e) (ReplayFast.packedGroup 6 0x356c2cf85f99ab2324c32e85271aa214645c1459b895e0f6c8bd9039060e166c2fc85a1209517e618384af07b6194c22c859f109a2b5426781bf194e1f1c35480a901a641e22cdc4af07b644f41c6cd8d0cba0e32266c55d099a156e7bc81370c1a18042ad44cd8c0218242be855d01be194c2668d4f19ce35346ad88930abe167c33744cd8cba0c1c2cd8d7d099a19d48608d7a8b371974860840f860e194c207859f15c619d485c440f8cba3634267838d8a4e166c6c2433b8bb60d5432e855d06760e34233840e871b1574236850d1ee50cee1aa85db0896058481c86090c021924329833b09f212bc82f857d0bf2353c5d88ceb1ada13146be83070abe02a456986a90d561f1c3da838d22d919ce09d80708bf318042ed860920720d5419d84af0afa13e40b086530bf2339c6a68d5b0abe167c007866f829e2b7a2fcd05f089602c432983070cde17e456a859f1952034c05486a90f8e1adc3728b088cdf1b6483c45f9860e1804304857d20be112c32985f90b3e06fc56f87c70d5202a40698c890abe32622fcc44b016233ec65481bb01a602a435487c70dca218219dc46d07b60cec6a78d7b1afa0c1c2d0c67515b50cee32e85270896058419d8d5919ee36346538d83083e01540699105037d0cee267833b0b36324c6ad85190b3e2e0a2cdc653060e142c56885191951157600186090c02194c5e68bdb17c22fbc183859f15aa1fc4257857d12c22f7a2adc37905da134609180170fe513166bc80d319390ffe6a880d319250e460018bc501a62f921aac1612072000c5e78d0919b601542ed8d1108b20ffc09b839106aa02a2207c5231ee50e466848d1108b2336c02a86ab0d5a1ed43d287310ee20e442078d0e872334246888459072231aa1aac3551a1511f668886090c02341c2be866f22b90ffe68485db1a22116466d805518d6058481c8c8b07fe02a420cc0d31a150ffe688845919b6015435587b50e620ffc207c4af1a0e0e2c33783e487ff1ab43d287711a22116468784cf120d0e468af8d0486ab032460382a5807a42820b0c16104ee09d467341618ab634120adc4cf1a8903a626780a78a321412001c65302c2029c7ef85f9054a020c207815b0136028c053800302c2194c6348c6d06aa31ac145835706b608d41ae82c9004e03a420c4355881e000c6368c6904220a947ca8c7707f6056c052809b0146029c029839106aa3d64344905a8723056c04d80a3014e05841c842a58bf2103c0ad809b0146029c001816100a6194c6348c6d04220a940409005051608d411b835706b606d481842a58006056c04d80a3014e058432984d1054a31aa0adc1611fee058405383ff098a17e423e840f1f2a029c00180530c1218046348c7718da0844137815b06aa15f422e855f21e21fe4851447d82c23fdc053847d02c21316329828f06b60b740018c7088fb0ffc0b0847d1fee194c053816104d60d5c0018c6904de2aa4636447d8bf2103c0018c6d18f231a423e844d18f511f6108800318f201ec053816100a6194c05490a30d56134463587b505261b6c83e835a881f029c00181610ca60a141ab836d162d05262258455225a3532053c003014e17e463940a7814e05242079047082b119488f440f82923e54053800300a6103c04d80a500b2118c62f8385072a42b463a8c6d18ee31a401982110d3d103e0a48f950006103c8568c76881f029c0a490ad1ff2056c1fd800300a632046368c691eb21174066821122b61a2400481f882b73e54001816100a611948978c5f004a0e547e78c7518da31dc63490390066033410880630d261f1435380a9089e31ea0a4c0a7208e000c0b0815b082a103c20a815b014e05847fb81488597245c48a8335123905267fc800318f231dc63484af000631dc4a18c6b037643742cd85a100f631b410880cd174e014c324865300b231fc8248ffb0152052435587b50db63fac7f8821b0c620b2c56c84cb098a1a4220ac1611fee056c0018c79223e0e2c22a80a7000631b4066841502c21444289800300a60f743738c7a882b000c6348211082a0a3463581bb08aa01ec13880cd21ba014c329805901521a9c35587c50f6a1bcc3a386db053e0a8c0fb8c7b04360cdc238840115b110561c5800321ba17642c38c7b18a210044a442cda2623f6467f415b814e42b4001846b00b20ffc234844b00a631b463c8c7704e201ec8cc40a780063db42ed81610cba196c053815b21fa3fdc2688083082a10648c2910c82b7029c00181610ca60b3423e80831f2a106463b802502b511f62ed80a702c23fdc0b0915709a10b362ed8d8b014e000c0b080530ca615741fd8083082a106420d8027004a0e141ca8fcf18ea32046348f59006611741f2872d0e5e1cd43e287c70ee61c9434086dd075e0eb47dc800321ba16b42988ba700a6192481c8c6b0376416c84f8013041e0b34165847d201115760b085db1b163fdc2ae45f982c23fda2aec3db20d6000c0298c8118d231e4268855f07163dec1f28c670e6a06dc10787730dba07e2268c00322f5029e05380030ab9029e2ed80030bf2029c02c84d121fa44a433944d1800617e405380590bb6362c33940a7817a02dc00190dd02c213448108463014e167c6b64673a15a033c22580bd016e000c86e80530ca631dc6408f951fb631e47bd867f046201ec6338bf7046e))))) (q (q (q (ReplayFast.packedGroup 6 0x11f405680bb0bb21fe410f8003179a2f14841909900aa0d7c8a347f98032000c10f8bd288fb196c32f8081051a194c1188235038609a400c82371ff205dc03b800301d611f423580bf01ae1fe45e9447d8cbe0dfc7fc817700ee19743d787f901ae02fc234852720be211c6778c8908fa33da423c07702ee3fe433e86a70f8a1bcc42384cf0cfe131a423cca719a6034410691268ff3000c5e68bc52106426402a835f1fd91ebe32e8653191a34a426785271a4214645818ad1066a2e120b0c00f02c21ebc0bf800317c202ec05c85d9015a197c1bf8c9d081e1cda3d7c16102fe058405d80b90bb202b40c6865f001e0dfc20f8507081f00f410fc58700d905860078ff902ee01dc001840f17c233ac684805503760c1c0b0821f007a3dc469c421f9a1234740018be10cbe197432d865304ca307c11d80c7043e1b943e386a9015235e4222844f131235b4216898707e635820b0cd09060e347432f865d06fe32741af81610e77194c5568ab70cba35ec27e8525155d1cde6848d1d0cbe196c32991168dbb00f47b846af84c20252342c6ad015119fe09d90a08a0f197c32d865304ca410418390430a0e133c65389851851141e3298aad131a0d7c11d8bfa883f000c3298bcf17a62f143f883070a0d103e007840f083e336c183867f0d0a00f47b88ce28d0b337c66d8cef0cbe197432d865304ca111460184230476262233fc41f19b60c1c0078cdf0cbe1974329837f19120d7c55684cf02c233da20fc00f081e3fe40bb807700aa107c33f86dd007a1a1418381bb0e7608dc39b821f1ee21bac3b986af1a7a1134845473b81ba40ca39bcf711a291a167fc817700ee33fc68580d50d091b7623585110a2613e402a8ff90cbe197432d865304ca111436e83070e6e3484611823b1322263439cc40113111cde02a817700ee113439b8c0d01aa02a435587b517fe41da39bc44d00aa05dc03b80c908461cb605486a70f8a1bee3a3846e8dbb3fe40bb807719fe301c68580c70d0b113405484af0d56465c683467f80aa3fe40bb86850dba0c1c0dd86fb1b06113433f46fb8d0a00f42678f71098d19fe06e80771a52035433f80a88dbb00f468786d9899e131c34bc14321411a1632f865d0cb6194c13284450d0a0c1c36c86971a42360c11d84cf13191b6632f865b04ca194c6068c29099e263484084c70d3f01047b844c78cbe183430082ed06f6131a34bc65308462624561823b099e34a2342c65f0cb6099430686010ca633fc6038d0f1a16133c21189a715862d7c840833900823dc41768a84883f003c2078ff90cbe19741bf841f02c2035c02a817700ee133418381bb0cfa19fe35487c70dca087c11b90328cfb19f46908ca11b06034461d467d889a02a406a80d31919133632e852719fe322c6878d0b08fb0d7c26785191605107e32f800f06fe197432d844502c2197c32d82650cba194c293841f060e11f42678ac315a22ab44c6808703322fea20fc65d0a4e33fc6038c8b1a1e342c211835f0a322bba207cff902ee01dc0018bcd17ca2f3c5e9805501aa113418381bb01521aa43e386e5043e08dc11d823917722f2403e8047081e0364048440f860e1974207816188d64302007c65302c202cc05c816f001e31cc63c8c6900f6015413d841f22f632047bd867f046211646338bf7046e00dc2668355018a05fc63144cd884631ea20fc2952291003e0b080b90166000c329800f083e2f6c33e84cd1a0919f60b0841f001e353c2ed8d5b0b3e05fc0c6833a883f176c20f8d7d00062f840b080b90166194c0bf818d1af619d433e83071a1208d42ad8d388cfb2b6c6bd466f8b3e29aa2cdc00317de1fc45f58bc50a162f3c33f815f1771107e0b0818d02fe176c6c5800f07b605bc05c80b30ca6166c090841f099b192411a441f80ee194c2668307071a363420f8ca71b0611642cf81bf01a61f1c354884d01510e36267850b0719166e32e852700062fbc3f88beb17ca2f142aec6750a322e12266c65d0a4e194c6858c8b189e343c28c8a93170a0ce4568447d9852057c653440f8cba149c00186530fe22fac5f28bc502971464568400f82c2052c6a785db1ab605fc8908c93099e003c2cf815f0e6d052e30081610bb618242be814b1afa41fc6bc865d02fe063464e85271af6146433a8b96829705842ed80b90166197c30686010ca605fc0c6814b081e11f411a855b05da0df426384cf194e19fc8ba447d88fa343a0b0c4cd00062f04329816101020a0411a855b18e11336266860100062f6c0b0865301020a0411a80230cfe18342cd44cd80ee176c329816101020a0411882370cfe3dec0bb855d0999192606f80190bf30fd403644cd800613345f0455d82c202043298281046a157400c80df017e0fac03644cd80062fbc22c8bcd00aa13322adc0df0ab515760bb80770c02176c835905f0ca605840408281046a008c11882370cfe3dec306855d0b37037c2ad82ed024604cc09b909482971804304857d00062f345f78bdf0fe2052c5f5455d800613345f0455b8032401a266c003179a2f945e48bb904f600dc21180c906ab442404441618c12180432981610bb645ec0bb84c91a9e339c6828d5b095e167c2be8d4d001e157c0a88ade86770f6c87985f882c30d542ed917b0aba156c1aa85db22f60cec26684af07b605842cd8d4f21e6) (ReplayFast.packedGroup 6 0xc5ed80dd028601a401f803d21ea312a053c09d01d2029c7bc421f8306148a053c09d01d2037400780a70cbe0dec10ec14300d2005c0a4c17f05c2048a074c0e9060e029c04e8149208d06fe0e081be8293003c0df801921fa052406c807d0cbe196c0df81c104c202420dfc29102b715cc102414980062f4c5f0865f0cba196c3298265177208ec4c8898d088a1ce2074c09d001e43f46818003179e03740a180e900d1029e04e800f21fa176c64b80a702b605220b0c03d0fe5056e07082830fe6006410281370b0e01c20a4c307050605dc87e90390006194c5f08bef08b2131c2cf818315aa21440df90210f8e2f7c35487a10716103c0018be501922ee43298bef0b3e214422c80e10506052415a82370446173c37585590ee6081439e80192216101a0a5c17f017d0526001837917ad029e007809d21fa000c5e780a701d300fc01e8c3f02c6301a053c00321fa2f3c07080690286340a04ec0a71a9e003c87e9039013a411c0a48c9302e2346406890fd059a03ac6a6805701521ab43d287711aa2447c23580e91ab1029e32f809d06fe003c87e80030ca6029c5f08d1d193a342439b835f060e00f406b8ab715661cec3cb8d7d0b8e087c55840a7813a411c00780eb0522027432f837f014e05dc87e82cd2072197432d911f016e02c42358507099a052c3d7803d0cfa1aa435587c70f6a1adc37287310806056c036820507ee070421f86ae82b743f4075814b02ee15640b083df1ae635c464c84cf01aa1022053d0fd00062f4c20f879702b5027604e8d4f001e43f468285db1ab6167c0018bdb01be324c32e865b1aa2458c01e806d07ee3554295843f1a96146c20e8b64813b029c04e838d00062f8406f800f0bb635f487e8d0902ee325c14190391af2131422980a9043a0b2a1c6c05717490b2e06f82830d521ab43e387a50dca1c54876838d1969087687e8d0900062f840da81b9040a331c020821e813b176c00790fd2072087416583ff060e027406f90fd192e0a0c32990030b3e2b540df87c70e221e841c685cf0cde156410284198032046c03443ffa1fa106464542cb801e43f481c80a70bb6087406f8177192e0b2c18383ff081e119c2fc83f50af211f600d83ee881f194c83580a900ae21342cf8d7487ff0c1c06f82830d521ab43e387a50dca1c541c682b5046e088c87681b50372081410f80410b3e335a1c6c30701be05dc141835d055e44e48bf82c9043e006486a42cba1fa325c1418d1108b20b2c6838649067715e410242cb80ae466210ec17721fa325c001865317de2f3c22c859f060e2b5442681bf0f8e1aa41c880a882c3115489240a7801e43f481c86010c1613240538d4f1a0a356426781611ab6167c19d84b482c3356422b8c9321fa03ac6a883ff1a9a087428c805701521ab43d287710a09029e00790fd014e35ec684830702c216846be41618c02182c07584b4814f1324007828321fa40e42ed859b01be43f40538041205d029e1658161194e034c22680a68597360c1c68d0a814f197429391290ca6029c0b08d8d1a1e0c1c2cf81b9109a406411241618cba149c267838d1a221574645414b8cba149c32980571a0e35cc6b88c99060e146442440eb88d244b2053c6531962334c6428307099e052a007c00f014e31e407582cb081e45ec638800302c22f02207cc69030611ac288851318da31ec06a844d00aa12bc55f8c76859703ac0538c7900f6003c6398c691ff2103c6388c6d00062f0432f865b0ca61a7c0b08c6718d6098410682390595103e639805918da015463f904900062f0432f835d06f61a7c633820d08fa1b745fb40eb814e31e40078c731ff231b432f837f18c603ac8238c7318d2103c22a84af18ed103e03d80d102e6015405486ad0f4a1c5435387c50de60d7c3299127207a08dc2078c6b0d2f02047ab440f80062f044968653043608ec19f8bf703e6035c2078ab081d7003c0538c730cbe0dfc6348ff918da318c0688c7900f605cc02a8c7f209202a435387c50d9a0d7c63f8c6301a2000c5e08c79125a197432d8c7b0a4e1464581819d0802049457782a50889029e007865b01d6353c05385df19ce346434b81831aa211ac288851301aa113402a84af157e353234bcce71ab2133c6978d1900062f6c34f8cbd041a058468c8cbd0cbe196c682826104722462053c0eb001e353c8238ce70d2e029a36cc28d0bb11b3e020806c8d2f11ac649800317b61a5c05c80ad0bb2103c8b146978cba4302053cc9302e201dc68c80d100aa09bc6ac845701521ab43d28771099e029c6a8466f8ca60c1c337416181ba020432981430d3e0584034450b81b206aa263c003179e1fc42858bea88fb09040638fec82c3006401e90a7046503ae00780eb208d056e001865317de2f3c5e2859f060e1b3a075c00f0006197c32d865302c202041468231046a00640e1826908fa056c0758be10d2e34e20adc17f08f903ae32d865f001e0584040828d0ca608c411a81c304d211f406c80191ff205dc03b80eb017e11ac234905f0db21fe434b815b098d1fe6329828d010208d40e18231046e000c5e6903721323faa36cc00317a61b64694447d82c2194c1468081046a070c1188237001e3fe40bb807708fa33ac68e8cc7193a0154106835f01a203ac7f6447d801e0584040828d0ca608d40e181b50032)) (q (ReplayFast.packedGroup 6 0xd8a5d9c73d0db52ec60e1822e975f01ec03c8ba6975b434431f4bab89d201dc03a8ba9833205a25d3c5310b4d2e9623d84d8971b0a2c18c90b68013015439a9063200241a400481f8971701f406c80be9713005c0f145f58aca1cec2fa4b3b8092024a59ccd5d18be0e540d94b35809607a258bc3e5047a018a19fc27106be0cfa584c62103d12c16063842500720d52571c03307ca2b7e11e8060898b3ac42628e7a95b713cc0ab801701252b6601e8092881303d42044ad7830a3fca569c0df15a3010c7b54ac9828a048a563c0ef158705f47e64ac1819200e42168088957f00c40314abd957a114422d8f36957b3cf42278f38957314fc30a4ab782fe2ace07081aa955f02e40d54aad84b219b2554c66b0a450b8e16d82e3073b0e7c1ce86149533443c1ee4a9386ee19b253ac47f093929c60bf81aa94d70fc41f74a6988a21c8a4dcc18b017d2526070894893130dcc336498780c2261634e871508e91eb602587ac929305fc4a44961831a048a4a4c37920dd250e09d90a9002e01a2496c18b050a0db416f8350923b13743664917850e0ad2483c131035522a62299110912f112c0a5489389ea19b2430c359057a3e22426c349017d1fce0c787f2909311fc38248478a3611ba3fcc38707b91fce1498f768fe3153c30a47d989ea127a3eacf8103d1097612e825b0cd91f4e0f5802707a51f4639186b10d26443c031800707b91f3e84880628f9b04e477347cb808201a23e3c36f05ed098e0c58fca84bf098c334825e8f8b0e4c1f883d48f7b011c06c825b01211ed614983588f673e0c2a447b186020d741a843998cb21c841b1439787320e5c30a47af82f21c8a3d6c0ed0f5704d408447a9a0c20f92374c6e922360cfa1aac07506a91e9e02a8ffa8cf7192c33d400d88aa0032121c26f04851a2602b868881d3015407447a580f243b23d0c0cf08dd1e6e22891228f2f09c4893440b80f6102a1c7c07b071d1e5602b909e8f23192c83d478d8c963d223c3c04b1f1d1e163298f988efb113c8b3477b80ea424a3bac651212d1dce3258fd68ee3192c7dd406380a6018a02fc05300bd0186029806080cb014c03245a98c9a16a22d3c64d0b4d169632685a48b4719342d144d78c9e135a269c64f09a5152630d854883ef01540fb408980ea0222110c0790441054e03b815287c3015c1f0440780f6101a1eec05707b90f9602b83e487c7015c1f141fd80aa07f20fcc05503f107ee02a81fa880b01ec20244978c3a125a24ac61d0929089603c82248c83186432046778c9619da185c6510615136632784d889ab193c26a476b8c9e3d2a188c65106210c3e328830e861b194418646458c321912249c61d092519e632586788a97186c2a545458c3615122a3c61b0a8d052609c81488ec31ef43d847038f7a1c0a35ac7bd0d691d7e3de87848dbb1f3436e47418f9a1d02361c7cd0d851a0e3da86828eb31ed43af46d78f6a1b5a391c7c522391c8639187208e1f1c8c38746f18e461bc2365c7230d951d463be877a8e8b1df43b547438efa1d6239fc77d0e891b263be86c88e7b1eac3cd473b8f561e4239cc7ab0e851cde3d587868d0f1f6434347318fb21e52395c7d90f191c5e38b87a88e4f1c5c3ba47158e2e1d42389c7170e551c463b987a685771e9415d46fd8f4a1dc2379c7a50ec11b463d286d08d031f1c34046eb8f8e1c9a36ac7c70da919663ea86588dcb1f4c32c46dd8f96196236dc7d10cb11b363e786588beb1ecc2fa46878f5a17d215dc6fd0575004e34380128d071a0c00946818d02004a35dc6331f8d1ade0408fa0813301f404c409580fa0252209c0830825105e0418416846b020411a422d810208b2117c081045d08c6040823084670204119431f8ca60c7a24fc623093d024e03e8092812301f4048409780fa025a2abc6210aad129631184a48943188c250449d8c461272251c6230945191e30f8646864b194c19243218ca60c8218ec653063903f603f80fc82af01fc0ab415980fe0562053c3fb014d1abe2278cc280b305dc02c46ad8006423a355c13522251aa60018bee8d4f000c5f5467f80062f9233ec00317c119be0018bde8c93000c5ee45a180062f4a2cdc003179d15760018bcc8a0f000c5e4450580062f12268c003177913360018bb88993000c5e044c780062f6a262c1631c55107e0bf8139024510660bf81311f950b2e07682ca881f0cac130440982fe04dc09144038b8609821ffc27101a20d7c14e43e782fe04dc26843df807a19fa1c6c20d053d0d0e06e803f027a01a2166c5c3087d087603b821c85970114084421d82a6089461786ba81d309ec0bb83071fe20d0c36d87b50e25029e856800f050a194c7f080e901be08740408419014d0876074800f0596405c06f821c8597037c819800f03160a1406f807d017e00f430686090c16095c850806d03a60454014809307ce0ecc1d242238e2e1cfa10ed09501d700fc87040e9813a316c007d0ad001d02a601283d6814f194c7dc409d80062f5a007c00f21fa027463c917b01d631dc22a838b014e02a463880031782037410e40a9a1fa40e46398c6302e603ac63b805718d609dc63680d101521aac3da873106be0a4407481c122ed03a663680eb18ee015c14890fd18d640e463382390ae63fba053c09d001e43f42ed917a813b029c69780a7013a) (q (ReplayFast.packedGroup 6 0x1c442e74d2f9a5e185269ac1a90a4d34be23283a3082534ae36d873d0b4534a639e876898770c9c61d4d25919e040451a4d21840a007c05f4d1d8f721e0c2a24d1b8ca60c9c3364d1988fe18ec30a4d158a621512688c18118e5341e31d84b49a07137427e84d28153005c0544cff8b6a075c14d824699ef0cdc1b14cf380920262675cef51e02167c78445f583e617d263ac01f04052f4e63a851c90b713cc42d4bc1834e0e0a5d9c74309251fa62db87e8915f2f0424e488d8dba21f63dc864490c7391471b815f1bc1216e2dd880290af18ac420c61921a5202e2d7880a907f01f400a8081003e07a4133483d80fa0204132825f0b8220da380c32b00fa02041578700907313c45f247118e2242f240ece4102be3762408c2950bbd200e041807d08890b4e03e808100fe053c04382d31bf208e46fb47e98b6221f22b4c47b092913163f4810110390d4620085a685a701f4040807f1be63a8411d8ea280e702d4059807306b60074059812305a601f403f83511d5a106467b42d78ad21852169c139026a1312039c81505ae2054059801d024601cc16948019612099a380c5bd04c90b4e169883f067222c2169c2f51a0907ae36d87370a8901ce38088150166007403982d3065e136c0918841102207ac40188010672203441e808100fe3aa409c88569007053c41c48018c32194440188010cb21c3c188883d843620f242bc07d010201fc6fb8e9302ca38d2420c81505ae0b4a41ac73d0b491c061698073102a1c0416bc2d710820cd441a483d907a0ce4457483991360ce441c483b84ce20de00a801f03d1206e5d985a48e0319ac333807d010243da169c2d300e602cc05a835b0e01206632886dc8e03007405981230e022046335813508320df2380c01d098a107c1a8c07d00fe33ca169c811016602d41a8881519de0b4a262c07d00fe1c0440d42d39a220b4a0f5c2b9102101ce0598815016a07ac03982d306b602cc00e883917ca048c26283391135131603e84c50e02069c41d87e59cfa058c716470199fe391c0b18e0a898b01f403f8eb31c7237f441d8165034e3a5a169c815107218ac15c80b5016601f41a8885b066234341698cff061a1c243804073816600740f58be5102a02d403e807f10320d440398835029e210419a8e391bfa059474b841f1d5901ce00e80b30246049403982d786620ce44314073829e138c31582b9010601f4039808100fe13141868e391d5637f4385870d006a059438187451a1a3a5c16b88570fca3de413a847b1b62135443180c300c2115c2818fe8903302cc00e8123103220860d3852a9037340c74b4819803a07ac5f2881500fa01fc40c841f103620dc675481b904618ac15c814f1042007420f8be50672341c25b888c903307ac5f28815103620dc0a788189037208c0a7862b17ca206c40e481980fa01fc40c8e3c903712dc5e9881a99df18ac15c814f10430c347d3870a9037137403e807f08f612dc24a88199d3a059470141eb816602d41ad882103d62042400c5b1107907ae059801d102a048c09a814f03d6106440c41eb81660074091813519de0054195811108fe127403f80811d5201f46fd8015003e2004043823f10363a941e381ea99df106400e80b3024604d41be8811103333bc40c4d11883200740598123026a20e4677885a9a1f13f426a4883805a0184877877a9077220c25b888e906f20dc25b883a9a1b18ac15c83311f6d342e0b2815d1c01342619582af07052f3e5e786cc9a0f01f403f8cea9a0b18cc3234d039c7205946fe4cff82ba057c6f14cfb82c63842679cead1c3e058c7374cef80fa33cc6778cf79c3e057c7614cf380fe3ab4677c331066e214a675ce751d5e058c7144ce9851207241024ce78506332a66fc64b0b62171c7e94cdb839e074430a4cd78eca1ddc28e4cd380f209b485e4ccb83820812535c39314d5331e07083790569330e2af83e2997b01ec22b8722997314542844cb19962145428d8ed299633cd428c8ed0995b061c18c8fcc995318b433c4ca781c232860c080be993b038464cc183017d324e0e1822c992303743e547d78fae1eda646cf530c81152629885489917108c20e8de4990b18cc6424c8995be0f72642c2f70c8d0b5606c8dea859f0b3c2f582d498ff133c2024c7d8096043a63dc285056931d63a886e48ba3167c2e84c7381020a2c05f4317862e0d4a638c71b06c531b60278c678aaa07a2631c04f0051318629d86390c29316e156832b0b86315e046826498a3155c2df85c10131313e05e80b1040a00640364c1188c23042625c5a518870cbc10b831c987f036c04a4c3b868a0af418e4c338672190c7a38fb4985f0a141ad4c2d834e30a6278852a984714bc2a34c1f8e561e0260dc4f10cd9305e278849c822703bc7e6410d8226005c0864c1385160d62608c39b07dd30363af879887b316e433643cf879e006c1ec4c0789fa137428e4baf8b5a2eba601c7550f0615142f7849297ff13ac1d5843097f70cd41874bf787862fbe23f84a097d71b6c39e85a697cb11fc24f4be1878e155a5efc32f063d2f7636486e497b73e7c31f4bd789fa135a5e9c7430f8218fa5e7c75709292f36313863e97931ee431f4bc58eee1de43aa87bb092a17a431f4bc1874e15125dec5390a6e00a25dcc2a9229d2ede194866c974b137c5d24bb5a1b2) (ReplayFast.packedGroup 6 0x164c6b0857d05d20d6275ecd11058a03d46b04d6b8b8e1dca688c11f06b132c602781e88a870d2462f83a3072a414475e824d0562092459c85571da6198c6b5824918be0e8c1d0822b0452194c10b83fb20723b5418a8d110c2a150c65890609dab317c1d08f9520a935ae62f83a3072a09242ab82b1045608a410b808307f640642a189b91fc208ac11482171ac235ac15b861d0b0a3ccc2fac61d1256290452d8a5513b611ec299862d0b8e17d22a1c3fb042e406430e8c5f004a006c0888395010629145048a4f14ca150c23d84fd194e340c6b5874513be1f843b84ed398be0e5412684489d7b400c1158c5f003607a47ca8c5f074241441948269010608a40469059017d32c68259039042e066479986371482296c36c8a5509fa2f4e2e38ed48a873f8451c8a451412293c52b8a65196213f40cc8bd31d7a150c76950619e66281282dc4fd0de941660c590559ac2181c25a4fa99f523f0a829c01b03d1414662f8025030a055a827cfa90c8141362fb866ca0973ccc5254349865208a4157904918be009400d904b069209a4157822b200607a21a4c2af2092194c041808d086e02fc7c383490bfe3582825c31902ae05f41bf504988ca177a823c61f0cd93e7e7cf86448faf1f5c31f50438a66171c2d450418fbe19e281fcbb50c8540f61e58e7983c2155a73bce6f1cf219d473b503b8f76430a81cc6190c3a28ea819c17d035540c615785dea05f171c2bf8a4ca05b1b74810c7b921852fae3268bea9fe3196436d870f0e7a3fc280ec6271ea9406651a8a392023186c799500b8332059a804c1c9051208d2801c5df051a15fc2ec4ffb82fa06c27fcc1c303d13fde14685de9947328c28a851b19493a3651a8a391fd2186c7464f338c9a3a362d68e8c9d9f27d4532877513bd3a362988bea9c9b192c3138bac99633a3428a851b196212447264e8d9d1a3ccc28b8ece9feb189c31589e29fe3169c2f88531062227c27f7c9f517f629927f6ca090b5a28127f4c6510c9a27d2651cca30a32361a7f2c2f91a7d3f8e25b8a1c9fc3192c7efc64d14c93a362488e8d0a2e39227edc4b7097223526acc0cf1ab130ce3178c329593063456441038076040a7e2c0cf1ed9200633088009ae7033c6b94cb988a232e2006c0cf0019090e06682428a9316b42a44f7f82fa055a71cc0371c711a0602a86809a8b05e46a24d198c463462661c45d1985329e1428ca697af13745eb47a584ee1e923cdc0d30f351e5e068879688171164205438f88aa0e3a3cac2790f291e3630c878c9ed7013c7b54405889a101279cc1891e7132060c4815698f3062c7ef4771866e1dc23dac18f0f69250e06f894298ef037c2fc477b81861dea635c0031efd31a603b807b18f23e5463b807918d643f4634912f190218243008fc49da315b4768480b8b6e202a69cc03d1a713f661ca84a29faf157c0fc4fd38bde13627e7c0af016208bc01384129f9311ac7e3c28d017d3f162af857d104d2266325864f11313f0615e82ec9f77341c20c4fb983ae16d46114fb785060822081c49102053e9e011801703d1322680e8001001632227d0c0ed002e00947ccc3d51bfe0f4a7c7c1c1040d3e3600583dc962f1f047e143e1870e0f821ffc23907fd07e658b81f89f1711ac0c7851083fb06ec0fe4e03809604422a4c3ab0a911f963f28eb299f7380c67d8e9c9ef713c424f4f7781c214a23c2cf8904921e127b6c51b08e92b6606b8ad8821700fc076813302153dae1248f5b8aaa070c0f34f598192114c1aa4f5789c63f027a5c53d005139f63138e7c880b0e2420e84049e930d6c1ac83271f1135462b88d508d6f072435b4f3d99b608d25c6c2df1719241e0bf80d9120d3ce623185109e6f03d48544f3580360422773c18b06b13b760e0820a9da3180c2fd86090c1e072c14182049d6301240484ead885a00e4064844f070e1fe439790630dd61d2c1d684b908dd3aae83183dc9d53010c1fb806a9d4b3e1c0d54ea18b66151268ec6290a5e34743204e998a5e19043dc8783228619542a24d5b8abe356a74bc4f509453a4e26f847b092539f67e286768d1306dc3444e7b81fe20e2346c68d0c89391e0f1855699a743a46678cd29c0705940ae8e028d0301e40dd8680894b13d42524e398482022271ac1b703ed38b610d8f409c5740440074e2983761e9a70fc27520e51bd63eb90c28dab1b5437a4689841a1a22708c47f182d38368b9859a814f029c33e456989be15a2705c4f514e9380629885ad0a8d37fe27a8be49b5336a474c81631c1936a60b2815d1bfd0f6631083d8955b10ec5564d9d8c4e19da6cdc4e90a39364e19a8fbe9b2336446ce8d8f02be366a6c8cd911b26058c6d44d9182ca05746c84b178022001458b4dfd88360f5a6fcc4dd0cf537de349902307b9372e2e0866c95c70e1c5714db1841a083c6e54d8da26e0a7a6c2c6eb0759360e19b87711afb0d846bdc7210fc535e612482b49aeb08441078edc900319944004d738d321ccc6b8c3dd1adb001c030433f82e60cfa344c26f0f4d07e634481f89ad708d41178d65857a3586194831e9ab709f40fc4d5988de1f3e3e7874a9aab00f406b806a9aa311a41f74d4f816202bc2ec4d4d886a352e1ca84129a93072c1014d45899e054a69ec0d9012107f613a81fc9a73035c03646ed84421bb438b85ce8e23)))) (q (q (ReplayFast.packedGroup 6 0x18747ca83fb0f921cc484f914d0afe155c2c6914f06b20c8410b8ebd1431453e19482bd0f0a41228a6c64d0c3a452e3e4873114b643ec2d48a54a13f28bc51390fb213d41060ab861d0b5e431c87b8a2f144615fc1948a292082085c430c8610641448e51084ef0c7a445c89150e189da3f8487051498c9a452c2e38a29229229528a5c64d145e296c8a4c4eb0e7d451e39587b6a28b16b42d88970a25b149c89689fea283075c492502d8c9616c4816513da21a177a89dc58b0afe297a89cc58b12ed44d60868c34a25b0c9c68d8d350bfe06847d180bf0bbe0d1c146831c9f87277425b912c93bb3f0c32189dca17f42fc50651318c3a3ccc6958217187628342e38a070b0e27ea897cd2b0d9a1d7c898912ea26706640ca88cca263161c30e90852262075c491513192ee16444b3512f92e644bc2e38a5f0b222862897ca611f7224c24b9c97312f13a362d68e8d225b148c894ca530b8e2932746c61d09da1b343dd84b71d1a43ce276861d21e5449e0ca90d6a24b0e9c68a50d38c62186c86950ed89da43b2891c64d21ee28dc81c9112a24317142ef511f8c9a210288ec6192059445e2c38a108e7f0eac2d7861d0dca1b34799873f0ebe10c411f85489a0f11e468351138db61cf487d49ab8b5a26aa723c0270036391a885c0bd221302c487250fb8a66171c2d150f78b6216bc4b44cdf865e431c30e8cdf21ee0eac87d4cdf94b629644b88cdf0b0a295287dc5310c9a43ea85ac531218e193430e86cd0ebe42d41d58ea0a16b28bc51685852169441687b90ff875614c4326861d21f71b343af8ea0a1ef187451790b521eb161c50750f3896e3932878c1910a4d43b62778a2096d73ccc846858514b1270e19382bd068a0c7a4d6c9c30b6a16cc4d649c3938616dc5b549ab8b6216bc4d550e5856a4122870c61d12ea295c51585b70756021c372873f0861391e1d183951c8d43762ab858d07a120462e28810a1ab011c0494aed89de2bb2867c4ef16a543360cc8398a18f16bc862c5ad144d430605780bd0552104c132801b012542fe2e38a06a177171c2f150b98b1a27421b2c6cb0e4206641948323063a051c1978ba906ca021414a826496c316bc2d68b60a16f16bc2d68b6c9ea70eac7508f53179942d65138a29214f171c69550a38c521902850d0490825427e2bf8a28a13b0eac847c5b31a3942365138a5714aa3af62d78ebca0d717f42fb84b498c3194c15e8c609a2341ac5324c5788ca176201ac329006a423c01a832904ba4274846843704ce078484f81df0106315c2068029004a344462f509f863a0c84162908f02ad427601a825d0652423421b826504ce0aa47d3909d10c202ec0c38c5f1f36414a430c15710c1427618e8321058641cc0f450978b5a1b72847c18b211d42560a384d6a12728c451a89ff13aa28cc51d8a39147a13f42d683370f214236846803503160ca4847c185064142361948035211a3e242ff8bb6a11b0ca401a825d02ae00941628c5f063a344605e8d1084bb0ca432982af04c20994824843704ba317c2ff802506460c74845c18702ad421632685310b5a42067c1854698af2ee462b907f8526177a695c64d0a6216b46954c579772315c05f507d8a6a18dc30a4bb78ca62eda83dc08320f23d0c7f6c4f51fd92f6e115808320f23d0c5ed4fd9810600a40848fd89f43212427a8083093a0f241ca8fa100512f6e1158bdaa0f313d41e4808f08912f6e27a8083093a127c1e4839501da00a228ecbdb0a3941de1ca849ca0e7005c00d900382ae02ec62f4ff18f321d7c68a4fef8c32186c52c4fed878e12727e9c337207d3b3e012801b021d3a367e18a609c7f06441b14ba78b5a2e9a6c5d0fb0c7d34a60a38ba493eb0bfc65b45e38c5e0cdc33c45e18746317a2d4c6370969150e31b857c861f1d0c3c440358a8600d418741d183a217842f185a71a5213620e8c7c917d61d8c7e94035806a02f41409002806b163431090091f2a106c11b82350032008c01381d10386044462f8557016202ec2328433086a01b42ef824b055e19b41ab84d10cfe1aa482f8d8b098e133402c80351eb10c3e804821707f63a3430e8ff113ea3ccc4f88a4114b6053c5d287690eda1cf43879043061e0c443ba8a55065e0cd42f882b713b618e450285a905da19d41778ad7021a349471f49f593ea2914839814f0eda1b2c3878fef1d9e0c3c7f6832f06560abc1bf837b03220bbc0b3810111a53fc630e8fe90f921d8c8398f331fe227c40a78a40a0e727d4522814f174940ee81d87dca097045c01450418c5a171c821904b0e7a0cbc820504b88f61934299862d20861e643ce87610e8a0adc8258ba4a0e31eec5e6506f830a41b607a8156a0d70cdc4ef50618c9640b282ac7bb0c89412e0a38d60a03318cc25a4ed380d20fe275ec53317d5150e7ca821707f60d242a184651d7a13cc21985df04923b4c82a90190aae183c30184b4a03340e480c904b1e66290452d904f14b1416623d8d02a0ab28e45228a4f14c62994827c47b1a06189c8274ed3817608a47ca8ed2a0a300a41628fab890e1852769c6330c8e12d430980fd1ac20b7c1ac4ebd88ca103405d85df06923b4c1148ebc9dab29145278a6314ca11ec25b8d031f56124a769c24d08920d241158f95010600a40ab83cb078208a43298329208e19b42ff85f70bf6) (ReplayFast.packedGroup 6 0x28145258d031a0e2f7a7ecc4e909c628fa5b4c4f10a4e069c7ec4b5f96d213742738b5e970b188c2dd84f51a352da65b484e1170941c630984832006422c191504f83fe15f25f5c861042e2faa5d6c6191759400e30984810906400c192504189e2148a630cc61188540c620b80271aba02f41178025017602c4430866921c93ffe19485bb072a10d462f8267017a02ec7d388609f870af468c4fa989ea148a7a9c9790c3242140eb89309e6713a45864ed58c4e18a45b84e8d89d22942723c4ef09d22d9a694c4e909de2bba5efc9db0dba066419b8c7096f313a42778a248fbb13bc5134365a18e3fbc20883290b7a19341fd8a2f14ce283452d8a5309de34ac80886590b8a085c86083650c0e184416182bd0d22278c8698a608ecf13f43b387dd17ae2d3e7df814717bd00d62dc8e468027004c51c80350b1600d42c280131462138c51a8a370c360fec8538a3c8b53171c87d8fff19510d265bc84e116a907662d785ad169d00d600983fb0b5200d431085b91a3609740ec84f30afe28c451e896b146628dc2d88ed484bb16e46ae841708ca40c472341d98b760d2412e40359d1a16ec2d4801307f628c451e8a350b5a00d40ec8a3309fa337c88b8a36806b004c51885bb06ba020c1578d29209200d489684dd14653a362d4801307f635742328e8c9dab13f466f4e8d9cc628ec8918a3c9cc716f48184d35857a0c92646c5ad191a3452621c6370d2116a669a80130b5228d42dc8c430be916a669a9151002628f481c8a311f2a0fec20b8a210742138485385a9146d34d60098a31146613741fd8a3d09fa34d42dc8e8d006a25ac2d88e629d1b0fec51085af1cc715fc66f8a369a6b004c5198a31147a13f451d862709ba40e432683fb146a16b433d8f3321261b941978217057a1d1484a832499bf43ec7ff89dc976716d436e4789948a295c4ba8a6314ba277c32785b521a51da65d987888beb16e48a643a99f063452009c0130cd216f42dd8d5d082e02f4013822f0cce0ea42938025017617d461d81a7024517d6012886087530ea42fa873f8b22286a2fac0130b760ea42c285b907f6164466f43a9802616ec2dc83fb0bea0ea452b8ed5075628aa2fac3fb002616ac33485bd0b7216ec2fa8d348d23080c2be45f58c9a0ea42fa8691145a1cfc4bb46918a6219341d48e630d221da439f8a249cc725bc3b4896c8beb17d452c4d35875228bc87f8a5a9a53136c01a4cdfa18e287c50b8cdf0f0234541d58a0e99bf1d8c3989154988718841948bb709e6357420b80bd01761194824802507460e5481888610492155a5d3c4df09d62d7a5b5c1910a5127762e3862d0ced25ce1d58c028ed311ec29886270c9a187482c84fd0ece1da43a287610e7a1f8415b8ba718863efa39cc1d71ea91a4651f8a23096e3d4a2faca41209e292a1d4c4df09d613945ab401387f6004c1d485f51c8e105c2bf858b229a07642c68a65148a298c5278a5d1fc63ea482c45f580260ea4276861d07f629147f08a6514ae25d487085b50f921d8c82c9151149d0ea62768329006a357420b80bd0176119401283a3072a40c443083a90aae092482443a987f6004c276803514ca192c276861d148a28ac52b847b0b660eac36687c90db61d5c3b18739092e2e940b184308577393c731855f1cb10766193808309e6076468d8527017a02ec82485ff06e23e9418e8157004608ba10cc10111ad076662f801b09e62ce469a8090802713b400981d9006a0aec10c864d0c3a0fec89742198026076427680350576193430e83fb0f921d8c39891530b16086215dc5b12272451210cc57f14ce43ec52f41d989da020c1fd8d5d082e02f405d8465004a055c0ec832720623e947238cde83b3357420b8025017602f4276861d07f641040ec8541216907666ae910b0c9a0fec3e481d90e62427a0ecc417004a357405d80bd07f60ca4430821716d63af489d401389da0fec009835d064e0aec01a81d9075214c4326861d1e6634ac89886cd0f92085c3b185f50c4e1a442c38219142634a47c446918c3a193436687bb1f86277427984b7225117d630e87c90ec629244f1847b174a18ac3488147056e3e221d4c013057613b401a81d90c9a18741fd87c90ec61cc48a9857f0b1a287c87d8a1883b30fec2d8914512f2188468d84f303b225bc3b384b720e10aee193864d09da3e541fd8d5d082e02f405d8465004e00941d19031045e055c87b8e4718763e2410182b70c0e15f488285f4802713b418083fb229616b487a803500260534879858722a2285210cc61d056e1d8423d8587142507664b6905912dd05362c38a1e802713b42d6864d0c3a1f2439887631a5625cc00990fb1486416452684f31d19004e276861d1e6608642d6864d0f921d8c366875f00f214c4524882f14c211ec5d2862921a61a440a690851a2a0aec0ec83a9002543d62d6854109da18741fd8d5d082e02f405d8025229e085c430832921fe34ac4b490f52291453e276901090c3055c430514b8c9a13b430e83fb229600d48a787c90ec645348a95155a1f6290c82c8a4ca2a7290452d9059149645462798522a29f45148a6ce472216317a8a5c64d09da18747ca83fb1aba105c05e80bb004a0e84820914d1c8e452a8a6c3fb1aba02f405d8417004a41040ab84ed0652105c1ca83a30742357405d80bd0c9a)) (q (ReplayFast.packedGroup 6 0xcd44bd5109866a0c320f6c5a1001e07b42835105815602d415a50ff85da43ee08d82fea1ef0cc44f14231850208c2802c0bd2009404e05c9012a00b02c415a4501a00a140411d859aa1eb270c17d50f3830a03d40914b8980462e22878c3950051439627c86f4a1bb006401390dca1c70abc1344abd88ae2af2870cd4f0bbd434e157826106fe3836145823483db07b470650c98b3e0882863cc5f001d42d61d08412a077183c2ab502d852617627d5c46707dd2b96572833115553cc619a83629e5f186481688f49b933c6c79786751e6136ee53d8a7d096e2a0253bc639165618524a3d03b14ed25160178060927f0bfc49ec11b05f124d649e89450662251a499c93f126624d26bacdc91b7635d476b495392a63a4c4ab4f2d815e02b41ab4f2b8c763eaa595c2bf1655372685a8dc896570b04014493f866e0ce449f48f19e5623c425e8b2a9e5712ec25b88f2956b0bfc04e4a77956a0ce453b4dd19e0a3ba41078dd091ef23dc5984f279e5a3cac7828f1b1e4e37447988eaf04fa157c0bb800ca1830a2c87150bfa17e282285ac213041a370a853c63b090e0b0430a4b3f96962cfc599509f8c76184c1764ae995d62b9c25b8ae8967f12dc59f5095866a0c2a6e4cef71aea3722644c0571911424e026810ea0770cdc19a8a6c972b12141d2495d92ba07cc5ca4f758c82430c6214ba7939e0ce44f24b2fa0763672426c34710990d265d38348933713e4291448d8c4e186c646848d20c110367ba8b39081a3df245dc99b097622ea47acb2f097623d266fc47b09be337a846c9610969422e51784e114910d6605780ad06b1168e29885a2a0f711947d05079850a0d6283bc33706c134761d38d1ca0e70eac5935071a28225aa66fccdf0f911e2e3c58246a09f35ec33c4fb99f721e2c67f503189f243c2805c19121912d962708b649e9718dc30a853b8a763d2a3e9c04f0fa5400e2f984d4969f1ee43db87651e8a2d3c26a47398a6216b439c4fff93fa21244fd47d78c4e1f5a7f8c5bb08913f8e06a84709f873fc43234fa98376334e1368cd29f43020c05f4f538b76411a323c5310b490bce1798646875319341d4478b8de21e2a7a4c1d7116920d636d8531106926b60f98564935726ac4d6454b8c364212187c3ab1d260c3c2a545498c9a18747c185489d7b01140874e4d8c3239326bec4631ab9343e24286149a0f0fec1d3843e99bf1d8c26a4ca98c9e19345ad4c139f12304c18f46778dba1f6c33b4ba38c9619345d14c6188c6104a5a9c1c3139526d6140837e934b26942db85af136926965a985b113492f4e87b8bd312e9312e23d876a89a70d1426943d18032009c1e84b3d88f6343a4d4cb3d0b5e16c44d44b3d96ca16dc4df4b178e862c5a47bc8f709722cf25bdcb7b097a2412621c62914c12fae50a8fe314212f7e514831c97b7189c3158629154d2f4e2db8a2a96eb0c7c190808114512da603f8081064128a616182c50051272e140822e915f22bc2d785b1136122be4e585b716e91e2629985c7189632a2269c63b1f810d966be8678806b0e5420b4013802641041b2878906ca134c51588af14ae16cc6ae8465006a398c5278a45082e0e8c0098a650c32282431384fd09ba194c33d8fc31a2122be1b288618b1a286a01ac365006a1e2639f8a62806b0d942698417006a009c6ae80bd149e0e8c2328f95002618f452284dd0b52310c3c447918b66210235bc4e709ba2d6a269c4d300251a462de8bb68beb13a480545a98ca63f0a1b2c36500263e54269841707424062269c6230b7613d42698c5f074241da269cd1b176e442a1b2c0132082134c20b83a30742009c6ae8465017a0d947ca80130c460fec5238a2d14a2299c2d784fd19be318452f44d3802616ec2698bdb09ea41c42d4849c89a70d94528864d12ee16c40098b851416291c53384fd09ba3e541fd85f51fde1b743e487db0ec61dc42698d0713c114f631c853d0c2916a65c283c71ffd0d9635b84170742006c012802700260d945b48d5d017a105c01384651cc608bc61d825d218e0c9c1d1802501763e5404183fb1fb2055c7d28691065e21847a985a9149a290c27e879090c3296c2d48a5486cb004c82086b7115e0d9429885ad0652105c0128d5d017602f430c83fb1fb22faa1b2c0130d6e35742328417004a0e841ca88af1e920ca405d80b1017a186443081b1042e0d945ef85af218e288c4fe8a250afe066427e8bd314512f7e20b8395074635742328f950c9a0fec75e857f17bd3af610b861907f642342de85570492177a1b2c3fb06ca28bc2bf8ebd14c13d2626d849c915f40c435bc013170a1adc011802718be02f405d88af065208ac4304d038c1e181482748af8d6e009c62f80b10032004c5c28fa909ea16ec30c8f950c9a0fec2fa8fd901224514366844917be1d7c89246b7802616ec4578bdb0b7613d404190791e862e1435b8fff09391ade2dd907a8d23340c303857d0d221adc14783209a073e2418f828b045d22be0098b851f523e54326808307f617d48a28fd917be404410b88af1a06184c24090031e86317c83980bd01763d22681c013170a17d47d048af87f6004c5c28fa91fb219347ca85f5228a2f7c80882170a6216ec45784812006317c1a79108915f18647ec86cd0ebe13d4457488d8c3222325efc6191fb21f243b18a4114b6) (q (ReplayFast.packedGroup 6 0xf84245c4af07f10f86310861f0b2612bc2ac83e11a650b3e1538305027204dc5ea8125005e34ec06780610d3a1c543499023059e34c424591a32329122e69d85f70bfa34cc25a844f234a45542388d3708363182167c30502360a9c18281370272069c30f8bd5034a067c0c881250c460b3c24889ff14761e4c8ce8a3c859f44a42ff86651a620b3c8d191931a6609ac69d844f20da033c6448c6f182605dc1a98d2c859f18842fd85f70c3e188c3308593079e465c8a880bf095e175c89e857c854f198c295830502361a3c167848f054e0c1407f848b0c3e051417c868f059e123c2fb85fd096a42dc7c58e62891f188430f848f096e131652c892f03ae25da247c621088724a452581d712dd0b3e3478491060a122c09286210c3e188c08d82cf03ca2f1c6418cbf005e032c2218beb07e201846608cc90d261a7428d844f20461c545288a4b07c6423c42342cf88860c1407f848b0c3e051417c868f054e0b3c85b85fd0bee12d427c861f14a20cbc37a8a52859f123c25b91a70c3e185c8428a62854f0c1407f848b0c3e188c5f58b1913b22944315862114960f6c894814505f21994494811907d60fb41538a4d06fe07cc297832f0ace13141674b19895e3602347c3050d1e1e4e311811b13a91a3e34785fb0bee17fc332861f0c4617f41648a3b096a18ac27c86410f6e3d143c98a3d1f7e0ce459789eb0b8a0c745878543163228e23c9c6230c3e28ec19786f514791a3e2218623095e360451944c58d1e1e4a245c3050916124426283f7027634c2262c6630a564652245c3050916110c5a783050a3604ec69d448b8276323a221c6630a550c163318305088612ec25e848b0a562d3a245c305088612ec25e84c50c4219943118661177e0a9464880dd09162d3c692817f232606ac05e90f5054e09a287ac62320e12d3e3118a3289170374038848b169d2efe182812b17aa110c25d817f0c3e0bfc3118a3120da43d45df814f13d52d3e0348c91008632fa245c2a519222ff41fa8cc91d5a3302221c10122990c16182861f11a90c1631085ff0cca187c31188c91fb6233c46684910916123c46288d72362189c27c88cb0b0e234486186f508861ee45a7876511820c1426a51b18cc6148a11ec23d22a9464e3319193017d46be0468268a35b053c5094d819946360464f4725a0461c928d5c44f1ed33da48aa4d818a2e146c6c051a9886a0f5a8d3c6210c3e29628d2d155070a0e541ee844f1aed468e1f88d30a33f033c5d9519d866e2ed28cdc663227f067c89f51978cc6464a1d4c5ad07512ed63158bb4a32b187c3118beaa3271434291514d8c3e188c51d44c58c461312894c5ff0cca3b6c0394f2b807645324d6c6311359300e1478d4887430e8462f4bc998062f2204cc045013137d66fa8be48dab3cac01442d188d644a214ec1f305a1076e066826d037200c411c8213053a1b540ed5177a2e2084c8bb519189fa36728c7c6670cd6099204ac03d012946368638395001d1eae23f8be50f56127274ac627191937ee41c84f11beb013424e430b86720ae41854b1396263a546fd4b1382ca37ea558c16502ba37d20fdc27b03f529ce5898ab1067229ca7ebc45d1fad462e0618062a31305cc06986b0a30f0a3411a513b8c6207cc89d4d7b9af633da725c61d09da1b72719ce331bb5390e6f68e3d02be392a719ce3302be390a6fdce0902ba37ea74ac1631d2946164ed81d712c521b62cf886c98eb31d405f5171806245c28c0c03100c145fe01181088f5703b402687aaa2fb336c116517b8392056a8bbd137053945d6138900ca2e715b430a51718426017a264d0ad099145b60168060a2d70ae41864e2f88a6117471747138e261a92587c1c90512080a01fc03f1f21002e01f810e801300241f2800b00221e9a477d16b161e065c477516b8332065448751699da2339c2ab5167872a3182207c5bd081d458e14882089b1b03346c68062a2c3113423847df8e761f7a8afc5c51cc51ba627186dc860718642779060837b0c0c0de86e921d140f629887370e7a40f42a350b786560abc1bf4e1b809e386a7d6cfad09a920d630d8834973742dc5cd85b316e540560c09014a2bb014c8b451598af229aa8abc45b0ff1455622a838b07b9454e07a8c80a29f05fc09c81ac86d70dac336514d870e12441d6514b819a018a8a4c7711af63cc28a0c7c10a3b1d446cd42d185720b42272c4e5096e147289dc2b906620b4289cc5ad0f063ff4611903d8c8e075410b82609d330e9c1fc4d73889e35ca55ec4f91579168e2d685a28c8f16b43234e398b8640f268ac5ad1a292f862df8be08c6b031c71c42f38c6a0bca221c61b1d3111062218667088144c62af87a91ab52ece0198060855b186c5d942a7855a0a9c05f512f89c21b32896c1951f5d2ed65da86409f5f138c23d8101092a3ebc7ab5129850e32726cdc1991b354496021806e888f01f404184469e572cac795409581ae0252435c33513cd1fb643584bd0fd9448e80b800e9633171c51b4ae595ca2c6288bcefb041e3732885cd5d001d43c629c8e1c9a1f18ec68750dd84ce09a415482348a03168428084cc9f6b0f1c2244f0d8bd63ed2579c5b70b622bca76dc07f01023e2270ec5b921b9386e04190f09c2f385c7868e1d047e3b7a70bce170472090470d4e179c2e08ec76d497b866e) (ReplayFast.packedGroup 6 0x4534400c2a71a7d088664780cb08da1a941268d010372014c09285db1a76351c22982210d264602110c27900f208dc3718723044205bc0ba859f1076350c2318d368d4b0abc3528c0f10022fc41538c24900304d466246a58d4a033c23680311002018434a86a1046e220c560841b08462fd415782b1100208dc44b86a5019e11b401880610d2a1a84560888317f204d440082370d4a033c4418423083611b401880610d2a1a845608c4d006a314a5fcc41b02ca252464d803519292fd669880351a6d225e30f862305fe04348a6816502c6323c8198c6e90030ac41578125198a187c09282ff0c463e2c086914d02ca05fc64746a58c3e0abc352812505fe34ea352c1150c4608dc35281110036013461080c31106106c63246a598aa30840b28c9f129234ea236ccbf019e11b45fc82491002188441b8bf505520abc3528cc5024a225c6008c1517661a7438a84710896114464e8c26980311b45fc8249100232fc35282af198a225c09280cf0c42188c02781e9038230042ed8c2b08a61f142388c190e96157c83190911ada1df244bc6210c46106c44b8c1d809e0f5a44bc41b024a033c60a841d1766307434985db204630ac20884530ff23062352ccbf08da2fe412488010c4220dc5fa866305620aa42de8237112e11243528423085a105c6af46a5819e1a9244bc0cf0c42188c02783d708361a963bd86a50e2a225c2384cbf88da2fe41248801022a188431182af046e358c65f804f07ae106c6108d778186220a65fc46d18420abc08a8bf91ac608dc0618cbf1105358e30f8623024a0bfc63e914d025634fa65fc46d197e3082662c61f05fe303a65fc41b08da2fe4124880118cb105c6bb84251ac52fe6664846d17fa00b406182af13ea0494030869d0e2a08dc441841b17ea188431182b1084610b46628cbf072a2fe41eb8cc1009a113c61a847502c6144c7fd8c6493eb187c4fa4bf987e211b45fe80c30c42188c11b83cf0bb6106c66a877b08a64332236c46d1bfa2fe412b824d2222023c0248cbf0bb632bc66a841108a6331480ac389202944462368dfd17f2095c1268caf00f22fd402986630c42188c15882a90b7a024c20d85db0f8a335421f845304f21184888816f171511b62ed8dfd04ae33042278bf9049a32bc1588cd508da464c662859f07162cec20d8f9708e1464e02486210c4646a2236c257049a32bc66a82791bfa33042278bf900f201f45fa82a9055e32fc0198387202a331423684631939405620e91b90b3e3e5e3a490a5080d11b66688f971976329c80a801308d93e5e029861f02f61c8c34991b49bfb095c6644bf984ae033c6644bf585520abc5fa80cb0186320c7cb8bf897eb465408a86210c460aa4157823717ea33246b18c9f1f2e092402791a5184220046fe888297eb465408a8623234e46ec5fa8c95182a05947018c4c97eb092440086210c3e188c1578237009e0f5c20d8bf517f2464c4414bf58c42013c311824910020f5c20d8115055e08dc8d28e0311062fc401780610d3a1c548de815d17e946f63cd8471184e112c0c4883aa377188c6418cbf17fa059461a91b3809a04428d3d1950c42188c12b8cbf0092469c8d4c3952351469e8ca8257197e01241578c83236604543118cc5234e018401781111869469e226869d0e2a3f14666519585520abc11b8033232a469c12b8cc923660184848869d0e9646ec8dc8cc4a377095c66481150c461c543cd8cd108c635740478111190230d40ae8c64a367187c8d951b7808a04428d3c237055e0aa48ca8033074e045433185bd0892469c6108bfd0492469440080610d3a1c543cd8c27236e11ac8dc8413183946e620e9160a36f30ac2298c6108e2107460e51a7822a0abc11b80330c3e469c6648ac10d4642448dac061236704944fa51a78066188c8d280610d2a05943508e03158231528d2c623024a049c63e914ca32b00cc30f8c83193e3e5c5fc8ac10d4642440309193824a0bfc647483b8c42199415885bd1772419c03e883a822b03b408a51898a26261c69d4115855e187c08a82ff231234fa08ad189055e04547f2c61f1fc9462615782a7022e453630f82ff1889261e0678986a27b0a9c62250f58c3e0be45ea50cda1ce11c264dc42302ca326a842cce919ce099a827c61f05fe2f52400c027003620027c5c623024a04340d582ff191e049c62245d184f21742747c323030e0c7273cc19f0a51390e0cf85249c0f06247f94acf95222b3c1988b009c0b16cc4cc4cfb808601b2447c0df00e122162199166892b11ec080849490ef33ec721487189da13bc274887110b6221243ac88f10ee137443a488f89c2139c4474d7b9af61dc26c0c3c314e934ae30d8d2a9a3f0cd47e84bbf89d2433240ec81d1c61226e7028e8f02c63902440d06322a9214e040807f057a0c8a406c1631c0d0b4e429889b11020b4c4064b83a21e46225b2c08100fe0c9c19042c7804e00941634b4f8c9a16bc27786dc9633099c8338268959713a42768aca960713a457c479389d2138c58146b78d6e2d945c1468f8b820f3473c461784ce17ee06d80928acf0cd48278f30891f13a436e43e194760eac51643058cca19841f683eb1f460dec81685de859f033c0668d1e854f0c141538139026e2f5401781251a76033c03086930d32408c37982cf074e124425f85151a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3244058846107d637a42cf850300da363a281c51508a6014c5a48b3708ea140c3454f6582ea351a681c2bf1a0614f279cc4531bd53cde229827f20d13a3e02a8ddd00f21a4c3918de11287378c0b989429d0f08448a54e818e961e6a6fec41b082111ce6488de90f9e11ca64acddb036e379c6ad86df221e330a2b0c0cb025a0182174c45d0ac205ec6f182e90ab23252174c45d05d232566488ded0a2a3a02174c55f1bb60ba47db45619922117402b827900f21c8c3498dfd0ac2157c6ed8ce71bb200c464a80628ac301e413c845d00ae32442b04dfd80ae3244358910f1bf9061613c90c8823b0474743416f8e2a1e6a08ecdeb192206140bf8dd7023a376c02a816f04f606346a38dee9923033c0698c909d0f062c6f14a6b94d63792740c6e707c5061603b81851ba938a606880cd1923375c1f38d8e823b04746c786ed1d010476714811d02fe375c0658053031a37bc0c58de3192205bc02f90910dda2c3c6ee8c9b08a237aa08ec0b901662fcc5f88031006637646f281c1040a080c31c82e7023a318a48acddd1bb2377c12f823912293a0605680b904060064717c11900d1324605680b919221bb410180190adf15bc0344c918172363c7178ccb192138be6c7805302de15642b985791be2379c22e818b030a06340bf8de31baa37bc6eb827f0cea01dc0658f669c5337b4096817f1bad3876067915c9bfb15648bc4c958506339c648c209192a376260ac0e10295300e2268389080d2b46227874b20c61fe21f3cc031bce30546f88dfd07ce260e2278dea87cf03745688de51306376c60a8df118a61fe439a900107ce04dc1648c911c3a3762601c3f5180538760db81f7041a37f62ed8dde980703746014d71852635442348021017d35b61748de2853f09b411c829e9ac737ac227845115c6379a6afcbf317e2113c2288de7039637ba3d8c26d047245dc3d890e8881305e40ba8dd51bae1024613cc271b1d351e2288f64959b01046ec820d159a377a553c3f5154d313e1fa8579189e0fba69bc015010602ac6f4806d1bd60fd46378de6998b037c05f4cbf82e609c43914c9f9baa0c047e64c9b80f209dc8344c95841e37841708dda98c70e5c6314c6f81a622043a582211bd931962ed8df098a709ac136826f04e637746ed917b1be1313610681b704de113c02b80d508d611946f78de900f631346eb81752331313603d844f00ae455439a9063200241a40fb8179059210246ea4c279bbe0354109803100c61a4c8118c271bb62b946264c279bbe0354109803100c61a6c37c86932046309c2ac8c2b189b37c423291551bd130ae6ef821301aa09cc674829f04723772613d0571bd211943028df0984b0db46f04983982a37c41488573040a00644c14c158b8a30520c0c181156530566f5813702fe30546ef8ab318430de46f04c198cea32e23d4d10d20ce376c3d48ddc982b37c422e80dd026e3aa46f2838707ba418c3a5817f01aa11d428981ac981f033c0314c0380e2050c6f049839ee237824afc0d508e90e3611c838c8f471a046ed81c10f46418c3028559040e1bb61708de08c0b11741f1457d8b1e37622adc2790dd90e8614082b50492300c8048ddb1bb2183c3028235074202ec232846108c637c46f3857d1bde157c1ab8de30cea260c4af909f041e156c6c74c038026118c1d04c0187160e246f38de517f30fcc67d4bf580f238a25c6c20d0d3f37646f586818abe117406a8ae51b1e378434f8ded1bae0884340874a9627157c22e906321362bee1f280111ab52b9606a827d04223f5a571c4af1bdd2b8679b8de095bf05c48a98dd48f8f118c041816f01aa113c3e383e520c61d2c7f184750836144c6308f39004a37540bb81711bc6375c14782e9017e3b9c0d181228f8f0e147be4795862e3782340d06307c50c5e18b8dd7083e04e407a8dd502ee1f1c6f1431782e205d40b98dd51bde378c8798125027612bc6c78de7062e418c8488d70862f12a42588bf317e21bdc18b8c031bb50c5e2578b8d1bba379c879813b1b1e049418b8df10f6a0d741b68ddf04220a8a18bc05b1986001c56f405b88ba157c0dd807904fa01545f98bf122620f94108820f0e5e1cd4831910f1bbe3764800869d0f2a0b2402d906915c2049409c8ae300c2375c6f2802b02e205d40b98dd51bde378c03f80f5096212a41b68f81062e0e5c014405b8196016c6eb868101ca107a570d0f31baa05c44a1c9491bad1ea65668ad31bca0fd46f38e2f0abe0e1c3d48942959b037c553c56f00e1250e5698de500f209f402a855f0f2a11741c382c907ce375c6f089431bc60f945c18dea8adf04ec6f042d78ade0b5a539c3f11aa123de47888f6936316d42d989b090c72c4c431499395f60cd4566498394e62b841988aa692f725ec4c183311325072e25384ad039515ee2bd9162928f251c572496b86523a3a44bc451130d220e25b8a02907722dc080896a9003322c74047cf8f9e3a1c2128dea8f9f10b420e8de88d4b033c3e791b8839b009c0e68e1d07ad11b689e8d3e822b11b41578115209e046c87a446d85620abc075846d0276311415782b101d611b409d880088db187c17f883a8443113c7b64115855e187c49f82b1055e04545388125022a1a9403e846d00620ac415482af029605fc22591890361045635281150c460abc1108ebd1077) (ReplayFast.packedGroup 6 0x4ec09190a90592378c1ee873320c6446c834833f00ee327a002cde71bb600146ec81cb192a37c2002c26f00ae324422586811be211942358de91bde01ec1c5901f001204740ba8dd707ce363c8aa8735221e400434e80651ad200120e5c295189a309a0e4c2951be211946f4846b1bde0e2c03d80571922112c0e081c91bb23774136901f081205ec6b641b583960cea0a4c6ed1f6d03e60578ccb1bb21a6c37c86930dc600240da8de305c2052407c81731bad03e606080af01f2082c79f8d5f1bba0b541ff8dd6836b02bc6658dd90182047416e820b1e7e06d43d88ddc844b00c4060856100c6375c10980e11bbd088e108826f1c52002408e9091213601946b4809a840738a423a41f9852215cc690415b872629ca0a9cc211bad03e60298f3f1dba37746ec807904ee00c481440e582ea32f2050c2d91bc1027e6f584511bdd00160028062813708447438005800a07da004c09f01ca009407a8dd500ee002404d80a11be20a1c149828d0522377c6f18ddd1bb638a4183805501f2379c2578def1ece37a46a28457203503e600480a11be20a446ed828d1bba06ec04f8017015e0a1c6ef815b00aa03d46ea82931bc60c1c71480f7064a026c03b80f901ca008c5f98bf1122a07e40a986bd0b02333c34287a508b608dc6f781e709621fc20fcc009014237c41488ddb050e377c04f80551c52026c07a8dd500ee07e44c1910283f300240508df1050e0a4c07b80f5051a0c946ea8de31bba0c1c00b80af1bbe0a446ed815b122a37840dd809f200e363c05e8025004641d437587a5044a08dc0f38c5f0a8215546f48de50716100401983ae82b708442b78d8e814300240508ddf0506376c02a809b01ea375403b809f02b63ce435c910282b703d46ea80090142377c1428de30502377418382831bb606ec05e809f004a41d4112859f05ad02860508ddb1bc203dc07c802305c2056c10340a1801202bc00b80a104222e346c785f91bcd0286714809b001202f407a8dd500ee027c01280a11bde117c0fc8d8f0406379c111855907ea0fba111c3e71bae015471490bd0df22fd46ee828b0f2e378a101ce290abe1a2434f41f98136015407a8dd500ee027c8349063217a40040fc8de70abe2bea0fcc09b01ea375403b809f001202f48ad915d0ab200cc53540a19e7238a404d805501ea375403b809f20d212bc5898de68137002405e80af01ea375404f801d013605e40b881771bde375c6f187f307ce329c1478df11b1e377c6ed8211095e3f5c6f34009801237a4101802518bd00261118df108b2007408e8203017e03041898de30142376c02a80f51baa01dc04f80e50012379c08f84af06b637bc180817920363512004c2231be202846ed855f07ca007408e8203017e03040508ddb01ea375404f8455001205c46eb83e703f2363a1f2c01d023a080c05f83131bc602846ed80f901ee00945f98bf107ca379c2b583f51b1e08446f08ddf05be0db41ac43e5803a047410183131bc602846ed80f51baa027c01282231be2157c5c68ddf198a329c6c78dd71bd605c400682d798be37a2111c20301f203dc5f98bf105ae176210ec2df1bc1080e1898de30142376c02a80f51baa01dc07b809f0162112c35c820307ca08746f386bf171a377c6f0892d06da0c8c15a421d87ca02846ed86b9040637740dd844b01620c4c6f1805501ea375403b809f01ca119c23084691bde37a46f88179099e167c358821d04460c042058c011b1e08446f0892d1bbd0f9635c82031bba03d46ea83e51bce119c23084691bde37a46f884cf0b3e25521f2c0a11bb61ae41018ddd0896015407a8dd500ee027c1f286bf9be211ac2328def1bd205e48cc43e58376112c07a8dd5013e356c2af86df17ea443c0bc83e51bde0e2c341c4631bd1080e22583131bc6027c1018de1062f0b7c18b42038406118c011801304690f9622583e4840703d46ea8077013e112c0508ddb00aa1a142c082031be241a483180e5004637a411a83011a8a37bc2338de70abe0e2c1f2420381ca008c23584651bde37a41018d44862703d46ea80f701ca008c19786830d7e160437e846b08ca0c4c6f746fd8d0603e407b8bf317e20b5c2ec8682862737a46a2830706251afe35c80f51baa05dc0508ddb00aa01dc04f8d630d091a0e34186b9992237aa189c3131bb91a0e6f880f51baa05dc0508ddb00aa01dc04f8f390d0a41a437e90630d06330c6f3468381ea37540bb84af1bde37b433a8cb91bd50c4e11a8d61045d028637680a084070c0411a415b97e22fcc31b91728143008c101409f813e09ac0118203013e02846f8827f1ad9028604f826b0046056a04fc26b003a008c08e8ddb04de09d46ef8ddd013e2ee4117409f9bb609d46ee826b004608d413e8df108ca37a42348de7071611ac6f78deb04ea37741378ddf04f6378c050809f01ca009400b801d060228a418c83131baa133c6a286b90d7e088c2028de50f0a37640db868300622b4c6c74f6788ca317a051c0a302f60c5c16f8de2912f118444b8a6a9bfb45944af4897912e363a570c17902f637546f18897024a2b8244bc0330d17145444b447380a614542288c910e461d1c3d08dfd08e5072e5f98bf1039637bc6f685151be207246ee80190d1645646f28f95166f114c6f487cf08e6167c1c48f968d1737c46ee827900f2)) (q (ReplayFast.packedGroup 6 0x84405081f70dbe40ac3498e87000e2a62050c00d0042376c1378e29030900860068e290396363c029802104d60a44144828f1be237746f180791bd6114c0508de702a237640e087a3014615642e985cf0cea167c6f78de918da1f1c8328de48147072c6c7800d1c5200841448ddd02a202946ec40a1814237ac01082891bba0a446f880bd001a38a48ac85791bca304416c8de8814300841488df1001a37ac1448ddd00f209ac71481cb1b1e05446ec80a1014606d46f340a381461564052c6ed1f1d028e05180a481430034010826b051237746f58079036a379c0508152836b0b5c571415383960f6c1fc41518062084c031869b0df20a7a050c1cb1b1e084c6ec81c118d900866f5800d0396363c0108de7014215642b98df104e6028c05282131bb23784170858e814b38a40e58d8f181e00ac003803300621df46f28dd90e6a15540e086f922de079a051c69320461812050c0211bce003414a81cb1b1e04746658dd90062084c607869b0df230ac10281c91a4100860da8579023a11a4690400d9bbe00340108ddb0af20522010cdeb1bbe0474051802108a611346f88de9050e3e82010cddf18ca377c0508ddd04ea37ac64881cb1b1e014c05280790d621c9c051800d023a00846f48083017e0a146f184af1bda30646f740219bbe00840508ddd04ea37ac64881cb1b1e014c0a880a5814602846ee81bb1bc2377c010811d014a250c142836d017e176c15a80831be208dc6f4859f0ab5028e0508ddd04ea072c6c78de11bd632446ef800d0042014c225846708c211a46f78de91be2028c0a8c59f00f21c42050c1cb1b1e02846f0820f1bb237ac6488ddf001a014c08e906702a6119c230846906f20db46f78de91be2375c6f1807b04fa05cc6a340a19bd632446ef800d004204746f0815120ce0284225846708c211a46ec8def1bd237c40db807b04fa028c3d341519bc237ac6488ddf001a00840e58d8f00a604746ee807904ea387c84d900103f2054405f844b08ce42f40518dee82a3377404187fb02a237a20fccddd00f232440e58d8f00a60a1c1428df11bc6250c79b41518ae237c42cf87fc814337ac6ef800d0396363c08e90671ed611846f28de900b700cc352400d8142379c01081cb1b1e04746f58c91089e016c6f4905720c61d2c0068ddd010244346ed85db08e237c4645827d06763dac1078dd8801b379c01081cb1b1e37ac02d8de920ae1cd4800844f192205446ed827503fa00340c2c2c90f2905460c282171bce00840e58d8f1bd6016c6f490570e5e4294050811d050631d40fc910d187637c403f82790b3e0e3c6ea800d02a221420c2c05b1bd2379c6f580a1023a06146ed82831a4207e4886858710da37c20c2c0210396363c82b872f20ea06ec13a800d0bb637846f88943030a0a1465a405b81420474041910d1bb6379c7d181cb1b1e176c6f88deb04fa0cec1078dd90bba2fcc5f881531bba0ba46f7805b0cda09540f28fd50aaa1124630405b8396363c13e833b041e37640a98ddd05d237bc6f088851bca0e1c02d4153850235e2050cde70042072c6c78bf317e2112c0a986670cd6092c18985db1be237ac1058ddb1da2421416e8577067e37a42318def05d237741d080a10c290cfe0e58d8f1922047482b90630e9611d42898ded036208846eb420b846e112c0e58d8f04fa0cec1078dd90492377417481bb04150cee0e58d8f19223f5a189c2af04950b7658790cb04cd092e01085db1be2072c6c78deb1922401422580530012047416e8ddb049637646f0837906da375c6f182e102e62c3c8d08ddd2302424464d42dd8396363c225827d1bc20de41b68dd71bc605cc0068de908c637bc3cd86750b3a1d3a125d0f919cd054e6f38bf317e2092c80285dd02a5092e2ee82370042112c0e58d8f17e62fc42ed8df11bd619b412582551bba37640dc82e90417156c6f7859f0d05054e4c48de0804337ac01085db1be2082c6ed855f1bce15640a98c111bd211640e58d8f023a324416e828120ce0ad423382491bde376410780311bda0c0628a8985181d0b7664885db1be2082c6ed855f1bce15640a98c111bd201ec13e81cb1b1e37742cf82d91bca0e4c7d58def0a0637b216cc4592029054e1058ddb0bb637c413e811d1bd60b6483384af1bba37bc03c82d68043082c6ed85590396363c08e85db05560abc6f88deb04fa157c6f3802107e237b46f2803305b2419c05f8ddd02a6020c59b83710a36375a16cc46708c237bc6f4807b05ad0086648811d1e720d740e58d8f00a6008460884671bd237bc03d8c251bc619d40bd86850d62446c38b83410ba20c041188ddc82a7072c6c78deb1bda32442298e8f0ac2054a16bc3f11bca37b40e58d8f15c211ca010c0bf00420fba105c5590291072e6f583e71bae072c0ba8adf1bdd072e1f38dd7023a072c6ef80df1a6e0b5c16c820b1be237bc23187a885af0f9c6eb8de918de0b5c6f3420b89f2072c6ef83e704160b741fa8c77073614a4627894b159a376a16ec4510396377c5698de5041632446f383870dce0f7216cc465050e331216bc1cb1bbe037c55341cb801204745f98bf10396379c6f083f5027619cc091806f016212ac16d801b0ad5072e0e58de500860fdc6f0813b00dd082e1f38dd70a3637b20e5c387089e314c6488de100ae0f9c6eb8009023a) (q (ReplayFast.packedGroup 6 0x174e016918a8b1f16f42c745d188fe37ea246c5ad0919173e2de90d283a3193c0e8459d8b7a43722a4c5b30a910c3e2d9830e83db194c0f6458f8656438a2c0c4f30a5515f62d68fc28af3137c59e453d857e14f22bbc5bb209115ce0f281e90386463a2b8c0d9167515be30c8a468ad7012c7de455b80920e5421a83d286d30da43364527851a2ec2284c197033223aa281c4e7075612dc5e443a1897a3e7c7d843139e62436418941ff94ca0e8452781ff0a12149a0ffc73f14c6140c0ff8a090742293c25e88d30236277c6888bb48a4f1cfc53183a1149e07fc50491411799140e0ff8a0907420664527429d8c620a720ffc1ff10c2295a0ffc5031436164453183a1149e12dc51c8849145616cc30d81ff1fc21b743dc90c314c9140e1d08a4f0e7e298c0ff8fe114ca189c31f87b9055a25d4281850989fa2912281ca6503fe0e8452786270a060cbc85b900b0c7d140e3eb8a64894b16f4157830b21c511ce27486cc88cf041c1e284a083ff0e842748a4e83a707fc0e9445d832a3cc222cc4eb12e5115e1f6863708fe12d2225c61920c1102e2e18bb6881318846e543a18742286a1ffc0491a790e861d0852309e228e48a88a2b0b22298c2c3858d14ba427452b43e78c46306a1f2d0d91e610f8e279852687431cfc5318619074220a41f285df1436163452b83e3147214342878a4514ca2ee426f89750b6a41821f2c5c50e7e298c27c8b2f14c90f8e1d084f10a56188c39f8a630a1a11fc532849d2186298c0c884f90f6e1f0c7a287211b3a3efc2e2832f0bbe463414a8a9306ce28221e4cbd317590e8e333852a874329942dc8a570c3616ec51585ab148a138439f906114c5072619581c8838f071c2a78b348727053c5c7438f8a66171c2b2434182ea05cc3eb4247810e13bc3778246867f13d424e42c7858e0e7219dc0ed21190c5e32882b922850c4e25e8bcc861707940f485bd22290ba67df87db0e121d94801830c83ef118c0fb42e7815e2aba16dca370202234216cc0d9012d0b5e20883f885ab115c63f42b58d9a17b42a2429f8db240b418e428f97ba3d5a077c0ef1efd0a2606c8287808a024a140c8ef035e3b3213cc4dd09fa335c26a427584ea09e46db820f1d7d09e6109820d1b6909d675b8db304223ad2135c04100dd092e3c58546844b0e8c20b42238b763d3a10ec5ad1069086e19881951769082e1e48e96840717b47aa41fd8cd644fa0fdc627149107e6224844503ef0e5462f41f5823606aa0f8c0251e6907be0808a3083cf020c2318c9883970c9c1be41c9855e0dea0dbc47f1fd906d61de84a4830b17042ab415381a23faa0a8c21b06150526327811d8c3a337a07cc6110c060bb2052c45102f61c8a04fc0471a7900ae1498ca0802310d401a400d81de055a004c0d314d1001600281cb1b1e00340708dd7001204b46f64009813e376c0158d630012001400680e11bae03040e58d8f00a6378416f8de302e609ec39180791bba027c6ed81cb1b1e00441078dd9000a00340708dd71bd603047b58de51766176c34e8df10e2a3ce47e28dec8023027c6ed802b02360b24004902b000a00340708dd71bd603040e58d8f00a600443f39091043a378c0b981fb1e6e15646a78df081431464284409f8dda00ae006809f1bb6052431b802a813f001400680e11bae027c6f384af1bde05d46f584511bda146c0e58d8f1eee00240608053014203e41f6894b14fa21a405240f992b62a7441380a583de1c8a050c005001a03846eb8deb013e379c6f6851b095e3ddc6f780090182072c6c780530ab2225c6f480e503e207d449d409f8012408c0068cc318c900ae0049023000a003405781cb1b1e2fcc5f881490ab235242558de71ac645e2004cded000a072c6c7800d0056376c0a486370d2603846eb80c1015600245f98bf1025a08945d98dd91bca432c0e082e718c500ae3ae8693000a00340708dd71bd603040e58d8f0022083c6ec8de11bda04b428d8561176612fc0158de509123dac2aa8ddd0f8a09d46f3844f19120c5c4a14011800a00340708dd70182072c6c78ded025a0192006c0111bce12bc6f78ded0396363c6ef800d1bb6001406082230e9637ac010c4510a2a11d2008c0210d26408c6ef800d1bb609bc0e58d8f000a084481580091bd6038c22783dd002207dc164841f1bc100860e58d8f1bbe00346ed8211000a0304004811d0042048c09280648043072c6c78ddf001a376c1088005018202ac0048bf317e20b2431d80211bde12a46f6822500c601946ec803301423e046318de4804309bc0e58d8f0422001422d802102ea375c16a8c0f0136001c54c86de8043001406081cb1b1e014c0108dea801b002408e800d0dda048a010c7d10002303a006c005015e2fcc5f8811b001a379c25584b31a91003608d81251bbe001406080af0396363c006869322e215f2006c11b024a377c00280c1015e072c6c790231bc2163c6ec821322e203e42ac83e308ba15cc6f840059bd6027c0028de70042376c00681cb1b1e12bc6f68def0a2a088c3a58202814700cc60740a180120474092812305b6378204fc0051bce12bc04f40059bd60f6c00680211bb6072c6c78211023a2b940028df1014237740408fc6814300846ed81bb00f2113c0e58d8f001a09bc1088e2900a61f4422781cb1b1e00340108ddb04de) (ReplayFast.packedGroup 6 0x14942cc87b90a761f1c7d989d88a77208c29d90a314991666384916b08411496198842182362762189c12f06560c4c5008199023634344eb4313865607f40fa812f1fb20c4c0cc84210236273c19c8a0c884304bc1958cef0fc90c4e0a786510c323d5c14786c50d821b2c36487570ec61dfc38f82e9062627fc210851f89fa2832210c4d70a3e10847ff43138e4e0d8c198811b13c504be0fa832b03fa0ca409788c111962334461814f0bea1b2438f872711ad04be19581f506520c4c4f789e513da065425e812f0ef20c5e60389f8825f0ca40fa831313de12f419589e5032a07f435a812e862707d419581fd0626280c51f81951eae1b2438f8f3114a50c4e19581fd062e28041898a48862f065c25e8f5720aa1b12174c4b70ad109e606e86ce83fb14940fe8279062e07ba13cc1f50a4a07f413c82e9065627fc464831314790c5e0fa852503fa09e4174863d06563f6c08088c3062e1e8a13cca33020223320fec11b03fa14944ea89d7065607d44e789d903320ba40a784b708f609e44f1452581fe19ac5f24393866a1fea18bc4fd0d350ba607f866b17ca0ca43d881fd023627320fec1f5065207f418b82e9096e27ba174c32b065207f44f281f505d227ba18bc66b065207f407f8be513d50bde29989ac85d306647e989f883fb07d419581fd01fe19ac1748be5110627fa174c1f5065607f417487931402053c23d82b90ca218ac30c8bad0c7e1ee43848317062216640ff42e98cd60cac0fe80ff17ca27fa0fec331176a0cc4381870902ba45aa0fac39303fa07d417482f70e1603fc41c85248e071ee47d94525866219ac3818a49147a053c3e2916b09f21c24292871b1c7d1c0e19887030e1245ac0ae8d0c8e1703fc41c83310cd6291c51d899b0f890bde0fa839305d219ac0fe82f714ce291c0a787750e1a1c3c36487e30ff240c43b842f783ea0e4c174866b05ed1c0e335871b0fb60d8c26ad0311b250bde3158331176a19040c887b90f6e14943848f4509f245ac6c9814f14910ba6194839303fa07d44fc89f7066e4394335852503222ed20fac39303ea0ca40fe89cd13c60cd455484f913ae0ba44f041fd83ea07f44f181fd07260bdc1988a491262053c8b5870b0e0644ec2c28a6085ef07f419489f883fb19ac4cd81f50656341433581fd10720bdc09f852a83fb0e4c33581fd1af6064429541fd83ea0e4c1948795065207d41c989cd13ae27540a7847b09c613543b687450e1e1f8439a41f583fa20a42c2866b0a5607d43d287f103ea19ac29588290a46143c419850d034a1f9c05f41f583ea0e4c335852b0322148c27c88290b0a0cac798871b0e321c247a28d930ffa1cfa414c66b0cd2148c2868829015e0ac41ab4829823619ac09086650cbe19a4752852a86af17642ef428586ae0a1483f47fd829e291a3fdc36321b2430a3fccf57148d1fc646b8a3d0976299a10cc219147907d619481f50f5316444f341f58cd607d42954355804a006c08841f586560d540fa81a505fd07d63d4832b03e91f9e3348bb90bae177a3d4c355065619ac2878e4305fd0d56090811b06aa19ac195811b0a4614341948ff30cca197c3348237021a1ec471b87e71b4a014c2958e731d4a033c79680d901c239bc0028e6b02ee09c401687a9167239c23f3c7d10cd6199432f866901ba3a923e3d0a7023604221c9c7c707251f9608d89ce8f8f20e42e8866b1f2614aa1c9caa903fa0cac1c989ff0f8e282c25d88c28f8f16444fd47c589da053c23d87c687270cac506832b023619ac29587c50726282a3e3cfad22d51f1627c832906562e9c37a42e9829e138c17442e78b5e112a0fec2e702360b9c335852b06520cac0fe8393827234120fec1fd06a619ac29581910a4613e47f98669072627943e28a6f14da189c73e88111b151f166bd89f8872706443e287c7066240fc759914907251f1e3e289e30d360cd454b814f1d651f164e78a0d1866282a3d3cf9d23650b9e1738355907217447c842e78f4e19ac0868aa90a1e143425787c71d0a14ac02b83291fe638f4195866b0cca197c334823705ce3a947bc8b8b06ae3a2c06080e11b4e1f94002844f1cda00b40bb82710f520d543e28e888f8f0ca47f9810d06561f440c882e717161f1c1ab87e48fa319ac29541ef83de232a3e3c7b1066a28044618faf13fd1ec63d888c08f8b106c2168d4b1d051ea621187a88f6304044f547a9889a0d523d3c32906562aa42878ff3141a292446b89f9032a3ebc0a78a3d1d3a1e962e88f9310711e8e524912d11ad1e5e46a810114751e5619a89cc8f1743dc4fc4785810a0a5412f45eba11217ac884473f94160cd439acf0d22111cbe198916a8e4f0664798471789da2c0a2b3c62d0acd1c4648085ad12051bf657e85c715fd1bbe0ff89f71416299c5288a5f0c5a171c2b3c1990acd1bb6525819914091b8e4c98b7c87cb0f945e646bf8b5a07fa35ec08f02111ae63d586ba8d6309ec13b8ef48d4b1a0c5f2469f9676097a284c50916160654485442b9d8a10ac765469b866a1f5a344c5af03fd1a1630385ff0c1a184c79e4683820a041c014468196d23e9222cc5b308b1125626f8494871f18b41c7431383360c4a110c0d3044119d62298fe28ce713a45d44603883a300a2fcc44f0ff114068138500807f04cc01f45ed818645b2207c2af081d)))) (q (q (ReplayFast.packedGroup 6 0x25f2239c47313b120562d8848e8ef3281c468821b13e5055600e81548be716ec40a4503896e140a101c0d50be507362f282028143114405041c18382073213bc0d304ed061e0c387789037193440d42b58c360ad2423c0532051195632990508603033c18045cf8656173a10ec64d0439080e32a8202813709bc04d40d181a232fa004c175001102860ba80a0839b00640e6438d84da0e3213bc44f108d06f613b81bc8a9313ac2a44a5d96d22f7a52bc4e31445239657384bb11c9293e2de83e6948b023c0268448947301341eb4a2b9fd2223250dc4ed09c62a32504c4e3152927ae7258a8e93d30fb431b847f06762fba2bccc0702ba15e24f2c4f11335095e12b8c3e925324a425b892493bf138c5a6484d93b212dc4ea470589da433a35ec84d06f9120e0768144877b0ca460941b5877a13d42e18705036a120c35e844893bb09bc6c649c5896e28d20aac329004a005c5ef8b750452055405f480d9c662ac44068e90933f2dfc25b8b96933718dc1f6847f06762f92242c025090a42324ccc4e909de2a1a4c0c4ed15d925fe4cc897f0b5a26024ccc5b10b6a2a82273c4e109ce2e024c9c5af141d1f5e06c8264884310844cc85af133d10862d885b71649054e210833702a61f5a4adc5c3085d1fc631187f08cf313bc2718a848c87189c33c45cb821a001222fc95b04c1054e2e586430f861c84210845f1fa641dc0ba81529313036c143497599d225d24c2c4ed09d228ca485c3bb1215260e2e08f8692eb0814141826092e718a44e4490b8a6a0f344854909832a0664484495ba1aa09924a5cb2b1a31250e31d847f093d06c605880bb036124ee2d78401222524b605680b10a21129619584a4922b41bc4e1449f8c46185432e849e8a03029c280490b8c463d0c53b490385da0d3e1a789b89203041c13348fba28a07fa477c11f021123ae4d586dc91a712ec46248cb92062d3c47d489b865e431a123c5b7048d072e1a281ca912f192c7e848938c9619345ce434d869a02fa442c5e3102241da441c4ef14f121f627684ef163521b61d38e1090d3069c2c048618b5a40f2428c217081d20d627e8df8906729ec25d88d89053336c1194823857a20768378d609033186c0f548158566177a3fcc4db10ad1e0627488408c8f1e0439886468fe311fc7a547e789c613bc58e47e589d228523f1c0b1017606aa3f0c7e10fc6108c20e8e208fc73c7c2168e248fc3389c79484251e411f6e7c08cb08f8f036c04b47b18f1e26b23d7c10111891ea626f84eb16391da62da8e048a0713ac1d585030bce17a43b48ea088b312ec22c47a38f4602423d2c4f30b764544295840d01b234f40fa87a380363df2385c4010e150ea61d584eb0751116622c887c8f2b0cac1c14793966241cc5a047858b7606ca3bfc3b7067d03ce1448109021a03cc382477986323fca0c0c37103010e1e1c383ac8ed708345e5475b9cca368c1078e508ea740ac3498e868e87113c1ee473f8c9e44ba281c5b30a051cd619883628e5f138c40c471f8426371238cc615063645f2386c4230ef51c2e68a8707981a168a367c6cf10391c0e381816302be3922381c00502ba383a166cad9215e13cc16646fb820e098236ac59f1e211b3e44d816502ba37ca364c6650705183e020860f00da02bc66581c1230514962928fcc81cb146407246c586520c7235ac44d084611bc87380888d37343c36a46518d061282307c041038216340f445f5889e114c2268f3a8be7114c23a421f843e14aa2ccce032366155a29dc43b1675038e0d280e28a4b055c192451f88ca104a28bc0811f9112e603b87ae81cb113406980e50df510be311889288530c9c18e44218c863d1c2f1431792620c4e0eb8978861b01e41369068849716d414d81d7049507d62228eb1087d066e0cd8b6d0b6e27120cdc5b50b6626ba097c4651a9504767f6860f17c1041e08383290f52041c2c891ad020e07d4194832b023a0a3c097851f140104be2c8828f03360bcc0cc812e8337066c2c888c4833706bc335859120de0a3c0cd8e9d0d7212e4508428f8b22285208ec66b020e0ca40fa811c825f279c4fd812f13a104767ec81ff1fd2164450985910b16285c30d85ad075204741d38a75142107f630d83a8820f07d40838329065619ac5288a0b148e27dc0cc814f051e07f436187650ff2312c07f8be5147507f60fe810714be0a3c0ff87db13ba299a0fcc66b0cd207e2147c1f5020e291c1478a5083fb041c0fa858514a2291c0fe828f89fa299a0fec1070b0a0ca44fb8a47029e0cac50581f514a206640fe8c710e121d9418685f30ed507f64fb8a0b066a299a0b5c47b029e19440a48bcf0a2e0a3a097c3310e0e1cba083c1fd0c3207d4194832b0cd6199432f8fd9025e041c4f789e513da20540cc864f02d627ac23f8be5020a12741d389e7109236041da89e913e21a0c2d9908f0dba19644f9871b0d9618dc1b3816d0ad6336c3c2416b833212dc5e28316820f07d47ec81fd0c3219ac3348651062628fc0a78107146611ec21484210d821d4c3e4816b092e02142178449144910860fa832b025e0c4c5018a3f029e42243978420885328fc519847b029e19447ec8619074e125c3a9875b0e861d8c36586e5174a05ac1fd8429010a1114512410783ea0c4c51f814f0656280c097866b0cca197c5f28105020e) (ReplayFast.packedGroup 6 0x1cee31184f50d211c5e3768cf714b51bf62cb85e285cf076437e82e7036e16343d2863d15d21c5c32689650b62223237ec1d90b7618f408382e70c421bf48a88223081a163417c8d3901391bf617381d9036e19343158717141a190442087b90f6e1d947a286fd0ee215fc39d47718b2a280c82c8a008dfb2bdc57c86fd23211cee3df873b140e0bdc49046fd960215fc37e41d983b22324326862b0c32236432087b90f6e3d1446d8771102a13b42bf88c6902b193440a47718c5619043db8f45208213e43b88bd32116215a46dc62b0c821ee4326861911d6236c87648d983b229ac32688d910ad231e5a78b5521762d42441c5330b8e26b20ecc1d90b8218ac46386410f861c843db8f451192232c46f8883110a28ba46fc62b0c821ee430c8b4f1441236e3c18e11074e345453141d98c9a236c87681d91106431442b41d98c9a076442b483f8b7a20fa46dc5bd1192232e70880351195231e46d89810c9a18ac463884091bb02b404948db9192384417385c10776105c46548d989de27f2465c4f10c46041c1f3869106a6003a464c64d16f2215c2d788c90b1a283a464c64d0c5619043dc8b7910ae16b430c8a629107193444148c78b5e27f245ec58120ba1e12441c5af09d6215a419c4f30c421a4449889f90afe44ec530459f9b9e374c2cf8dc6902b2f4c42b45699a722b4c13441b586523b6c0da8682891b0ca40da42e78c5619043dc864d0c3228142d686dd09c62802161c64d102906d6161822b1f1225ac006415383fe06d4173815311c2163446c415385ce06d40a9856911ba12344714569836a0b9c2b481b711b616bc277844b11c515a60da82e711c215a431388e28ff30e9c0fe45698b5a193442084e311bd0b9e0da815309760b9c41985690b5a163454745699436112c54842e782a612f40da8569036e1fe42788d811506220c1738a788ff306dc3268a7d13322a1c1e185af13d221043148a9c8ad3054c25e81b50ad238441d387f914fe3a5454147f99c220e9c30c884913ca2f6c3208c8d0f722d3c54445698c9a2a6c53e85690b5a136c0fe8841074e18a44f48a9c8e23323431389e28ad32a6c53e85ad133629d468e8a9c836b193430c862b036a15a438887f90c821ee43db8f45116e16c442084ed0b621934465848f11fe24143b888b989f245423fcc7110ad223a427681b5117216c43bcc62b223d1c460a985691326054c25d89ff0ad306d4315864d0c3215a43bc86410f7206dc3fc871110ad1fe62d885af11791de62b481b50c5619043dc878308fe1de449b833e8ef318ac32689ab10ae19043dc86190e232d3c27188fc8ad306d4315864d02a612f42b4871109e206dc6c084210fce2102388c62b0c821ee43268619036e26a43888b4f163d1c463fc8d808ad318ac2b486410f6e3d143dc87830e2238441d38d15142e296c4f285e30b8e2952388c77902a515a60a984bd140618ac32087b90f0638441d38d15140906d6315864d02a606d438888c70c821ee42b488c90b5a234c478c58d119d231e31586190c821ee43c18b4f118e38440db89368e2306d40a9891311e2273432688ff09d2215c2c68710922719344b184db09ea215c2d788c6836b054c0da8913132712ec31586410f861c840ca8cf71479244e25d89fe836b244c32684f1036a36040db87e71326215a0dac62b0c821ee43c186191c220e9c68a8a17036a298a489c153097a12ec5198153097a19343bc891309b613d442b85af14491de625e864d0ef2136c27a8b6110ad29b646489cd896e23324b1c62b0c821ee43c1847f118a12741e18937874e34544674913897a360450a4779897a18ac32087b90f0611fc24e83a71a2a292a239c86d19190f961158a5c82a707fc0a988bf0ef2054c1f2893708e619143e18721224e258a239c6450f72193448985b1111a29bc23949378c8a1ee43c1891f230a38044ed43e582a618f417e83e5021a29ec4ea44739c9624da1f2c3e502a642e21f2c62302a61de423984f10d2227340ca83e513c511ce0a98473139f16b44ed44738c8a1eec326861908e51de60a989ce8ad3392c464421b8f721e0c4368d1482a715a4315863f0f861c8453b815313f6086c3bc88b7053641dc46b47798c5618fc10d87c30e42065454644959efa004a10dc8b5032a3f4c4984153950a16e4310862b0c7e1edc37f87b90c7a0bf430c849502a6086c5a788c709e62edc460857f22761de210dc6210c5618fc3dc8619169e065410d8fd313f228bc3fac4f30d21054e11b87f70fea054c49844958c5618fc3dc8755118629b44ff8495140129b62dc810714d92a3686b8fd312f12a160d7863d05fa2a144fd4a778b1a15a2532cfb722c6177a4eec21113b91a162de80af05621a1413045698c5618fc3dc875514ee29945468d25146a15a45204a8d8c5618fc3e187210f721864311892b14c6233c27a821b032a27c486b869112e1299653b862b0c7e1ee4326863d05fa16b45468e4b14c92a36315863f0f721e0c68a83a71c2206bc542d1331d9929de31e82fd14ee043446189ff14f7040473a4a778c5618fc3dc878314ee041c2de8a6d035e230c50181971d9929de5028e0114e724840eb8964941338441d38d15141129be0db867894db35041f34a6b8b6216bc4ca4a6983220f8a532c8c9032a3f4c51e4a63969e289a4bec5b10b5e)) (q (ReplayFast.packedGroup 6 0xd2608d838e854316e4150838f05de0d247f48bd316f2223211ac2350c4e25ca249c47f17ca0d5e6fa88ee86930c9c1a2837f05a71cd42ba835685430e3c17781dd00a108d67f4833117a621020eec8390ba223ba0dcc3451c19031e2b890b680a301441c78915018e17041958261023643c42e787350469031e1c78915023643c411985b906ba025c08685411c2e20ec0028e5f1cd239b401b81b904da031c15086f70dae07720e5c345104501462dc81cb071e155c29c891500a20cac13091870bbd01461c7811f071e046c0e5838f122a04342ab85370a72025c870807100a200a443887e91c9a0b4a0edc2ef1781072e2dc90e11676163c2a6838f0b721e9c7ce83d106ba025c1a481cb0466046c89281da86930e3c2dc80970c4209743d3863b07a20e9c1ae82ef224a07b41a482bd0466076a1a4cfe10c2a11e4476834914c218a431f87b90eaa124c51e49538d9e254a476c627179a1ee43aa88ec83b7385c41d8e6d1b4e397c0ed8e6886230cac13485710705072e4e181cb0342055a15cc2b906210e3e1c790b892fb43b44be49938896287a1c7c1ff0afe16344918a1903e6287c8619147071d262e0d3852889070fdc0a284832365260606f826892fb3f84446497b97a615fc50c862916f23f8442049798b8209a2469c8d3146d25ae2e086211a360cac2b881a103520dbc0c28adb0c220c7a4b2cff51081231e65488c70db9255e235852292ab09f47ac4865896e21924a0c63b0c2a0b7c00749398c2e0a1c0578234923324e44aa8957123205444a0496395a6438467d48fd934e16c45ad4097812e353c47f48ed91da23f44d28e93134e16bc4dd48af915e223247ccb33097623e24a5d1171dc124de4df85ad13791476322888d0f8214744d4491b92a2021c48d49219d3215f2323c6471c01244e4b5815688032bd458a8401160d243e7c08ab884af011c12b490d89de138c5ae490583ae22123d8c53122721ec247fc7c70bbd23f64d285b70b623a4c5ad47b38c361eca476c619175a18fc475c70509da168c3dc48e98062303a471c09111c3036c870480b9362202a46fc5e711091596297856482cf06540b348db8b661962405cb6f0b6e271a402d0f31826062c18f456389660fe22a3c52f0ac6307c2a343a58c260e9233bc64b0ced1da63b48b210b6e267230bc61704c11fa63f4880b100923660cb81951619232e486819911d923260a98946918f138c2748b56910b186c8404263a1e6098c18f48658976243a42bc5b90aad2136041807d0fc2219239dc65d0cb6003c8c6873a8b3f167c675483382e21322400c50f0a1a3e8a367c6cf1b211f3e3e788011cfd20566cf820d1b41203605d8fca8f6b127433385568f1700d400790271fba43523bcd0990ab91dc62dc85390aad1b3e367820f101910a670e915d0186389a117c2ab06da08bc214471f8e3e36c46df82111dbd1c7e77c871f1db10f5602683d480bf09bc02f40c5818a403236aced71c3208fc77a459f8daa08442cf46d59e161b54789405f819a0844151913700bd1cee2248d5c8e6b02bc05c81ac849309245a9416b8c3a05aa383c7071c011c5e017802d00091c46065819c874b18441d246fd8b863a92376c0bd210d139e5de894a89bb139c5ac84dd16c5168e5a789de8a1713cc2c081b7043e142a1dec4ef14ad0cc627784e3134d0b9e27684e314610ad63c18ffd1a2a341c2d141b7881a45420a9c1ff036e054c50d82b502a60cc43d2897d05cd0c06228830086630ef42dc82b50c4218f408382f90662088c8a8809d081a19e62c68d388663054c19882e6836f054c1de82b5036e19e417385ab119625f21dec3bd0cae0ad432681530dda2a9486187b90f0628244f546ed82a60ad41de8a1b1c220e9c38843bd82a6273c17342b5856a054c27489d8856b0ad40a990b8856b0ad40a9884d07790ad615a81b7056a054c17385ad109229fa1dec1530c9a273c44642b582a642e415a43318b5e274a15ac1531332054c15a82e78896278a15ac5ad0b5e2a220a9c15303fd076632087b90f761e0c15a415589f22daa0a9c62b05ce19043e187210f6e3d143dc870903b219340a981b702aa0ef43d286ed0dfa25ec5da81991382263c1988e4a8dfb26cc4c581990e691bb631586410f721c2432685b11c5a2b2c42b43bd83b20b9c31586410f72054c0aa83bd0b761f0c39087b70dfe3d14384864d0dda392c37e888510651bf64f7833114a51bb631586410f861c840cc836319ee1e2a1dec1b70c5619043e18721077a06440cc858114650ef61b18cf7159d05560a981d905ce0ef43d281550b6225bc4bc819923390ef60ec81530ca6188431582e70c821edc7a2810704460ef4529902f0bc50ef617381530c5619043e187210b1a066467b8a1e8587020403e826682ab06dc3b8415383b2054c3d2862b0c9a05544c288fb1081055631586410f72186470583a7191a25c41618a4a82a707642dd862b05ce19043e187210f6e3d140a981550b020644442878b06c505560a981d902aa0b9a198c6fd1e810556315864d02aa261442085ad13e20cc43768bb482ab18ac32087c30e42382c1d38c8d13e21bb439a415382a607642dd871709e61a442c091510bfe466c08a9197034a177c3da83bd02aa055a38bc1d905ce18ac32087c30e421cec2d687168e771cec3b8c9850ef1) (q (ReplayFast.packedGroup 6 0x13b42d6911e856b171415a44979fd21b72117c32b1ea2305a0f5d0c303fe08bc19581eb0b8608d43df44818656170c11a422f83d608bc2848541092e1374240844b0b5a25fc49b89bb0672416a284cb850a12430c3dc864b0c36261436e45098a8223ea26ed0c30f721c24325861b0b6a123c0ff815113b1125e86187b90c96186c24b8991131e16b42474497a1861ee4325861b0b6a123c4f7422f83d616ec279885b092e17142f985df03ea08bc86187b90e12186c2a0850909ba1cbc0a7877512fd13760ff896d02a2275a117c2ab0026346c26e8f7d0bfe009c1174509a1861ee438486270c96142427182ad089616b44c84509931a2b5439c891889bb004c19381e708c61af224bc1eb09e616ec86187b9056a07fa240c4e309d226da174c57905d111ce2c38d090e6a15d42ec8e6288b300940ab41eb83d6274c31583d103aa190422bc7b90f0638040ff43d187a201443ee83c903a503a607490dc88570eac24b43d183d628bc35f83bd089508c60438cfe83d713bc0f585b30896186450f8fdf108217a43148a6108ae292427c8f5d03fd07ae2d990ed089608c40ecc61903b2179c2f281ea87931a24513437d95b22cec1fc436989021dfa1b0c64d12750cc685987188607034c7b240f3808a03ca150c2ef068a0722118c3ab14790536118805114b628bc0a6832b0606294c19888d7097a19143df82a103fd0d2673185c510c10cc67f0811b0b6613bc4b24303846228bc277805114b605340ff830311ae116451e886d03f90c4e7fa84728607014452d81a703fe28bc19582af081e163c85b81db042e0a2c18185cf06b6006446e43038b7a0cac32983e7147a398c1d585c50af908c60a6830304610c468909190860707fc86187bf06560a862de8235855e4484430423180a2289c3448302839b073446f8840829b014411a823112620c4c0e68a2f101618642778f83184605345304231846a08c486187b90c960ef4156423192d216cc118423580a2296c02889710c4e192c11a87dd10810a065c183dc846b16dc51342318662112a071c06701c5074e2258a5a80a315fc028418581921ad20aad03b182d03a6022893880a318f402881d304623b5432087c30e420554074858d0b720e3c23f811b09261fb432e866b09b608cc7f085570ee2128442082ff0842047c0c28823177a0cbc0228269052a0d8457784bd11cd08c631e805103a60554074858d071e046c24987ed0cba136c11982ff132606bc2d785090855074e0e980e882ab03a4028838f0c7a072c08d815505fe0a020aac38f01d2046c0aa85390b720144118810712ea072c31e82ff01f20cbc3b982a1089642fc18885090b8e2422118c38f00a2430c3dc80e90396186411a823085a711fc3284235846a0b4c32b88c685a708d4325844b0a3a26a427e88fc846b192c277844b0a3a26a42d785b709fa26ea118d0c30f721864694844b15e6265c5a7899482ab0e3c074858d039616e4028863d0aae16a41e683bb02aa346415f8b2b10ea046c17f8185046105564b1811b156903a60748235071e18f408d82d281d343c407481070b8225d411a838f0c76014431e834905fe06147e0832f0b1a239447c86f502aa1fea188c3630ff61c743dd86410c523b542d78ba0846b03a408385c121e20d244ba863d00a20bfc1c78235062206142c683c8830b041c2e0859d00fa2b6404e83d1030a0da41be43d1820e25d407c818b1c1a43ac13043c9820e17041c782bd103a0cbc346829504d2177c56c85c51aea1e344a7437d8c420614024869a86d31a1459d43118d1227f2169c58d11ed03a61a4858d05a6108447a864d01d218a446942d397a625f211acfe1046a189c62142358c321904475884081d3186432088410f721c143d485a280a3163407482af00a108ce08f81ec80a301444bd41ed879a0eec27341dd84ba448a028c05103a70e3c0e5c11b03b901460288421069207b2074c0e9071e074c2bf81ca83a703a4028838f069208cc3f6891508fe074c24986670cd60b4c11a838283a714d40e987b4846b16e42bf82d3092619ac16f837e84670d241c781dd01d303a42e0832b04c201441c7863d023623dc11990f1230e398a119c5c1065609a41a2837b12d60dfa074c63d00a22fac1c78051084203a40f6c8f910fa112a074c1db034e1f42028c57f00a20abc1a48051056601c42dc838f0c4207b448a823109b602741b48a9301d108c65e98a2a81d30d24028838f01d207b43f4837c83db16e4310836d06e609747f0800f0cda136c1e48627115d03a602882af071e01440748231069204340f687c70b7243c41558557040a03e41b88ad710ed08c60f6838f00a22b5c177810d06f21f1c43b40e984663e740f68ac300a203841bc837107a20e9c11887c7071e0b241558cfb040a3fa44768f0f1e3608d436a8dd101d23aba119cf9d07a21e9c0f6805105660aac67d8205074e1f1c0ac8fe911da298458b895283db01441c78c3b13960f443b840518afe01420e9d1250a6a188401a81ed121608cc15f81d2846718e41198697105212ac68142a18d6e2d7c6b584dc80a301441c782a10397072c36b883b0b820cac13081c906221dc4706483b85de1704195826905a6173c00c90e101251b5e19581db03b90a861c7805105420d2436b85b905a60e0c3f4c66b09251b5e1c7805103ba) (ReplayFast.packedGroup 6 0x370c1fa852910cd111e1c88e66882b104478043fb82b63bfa1dfc4af1dfd0e460af800d1d4d0e0e6bb8635046e08ec76b83098a4e3bd216ac15f1d4d099e044823b195a3bd2126c1651ccd06ee3a38fc4814f1a341bd40378f5e2842015c00f0a023f9c04e40118cba170401580110aaa093c22440118ca600ac80490ad18d2197c30686090c02182c20d85c1046e0c3c1df83b90ad21324283855d00aa004413484cd014e00dc8958c6b0cfe1aa40bc89548023194c804855d00aa020420d8011011a0934007867d0cfe168422680d504de44843548d510fe619bc353838b05aa05e4184402b8c1238e432f86530b8200ac1338c5108060044569800f18f2029a015c65d0b8215542248383011a436c2e0865d0aaa111c11b843f0722105433c8f9520be0fec264859b0b4219fc35690370aba1aa422781bb08ca00ac263830702ee334a1c8c5c10c710e0e1c186790a090e0e86d85c10706023411b86e70cba155421f8f9507f618e420a905f0cf21684264859b098e19fc1c886ad0aba0c1c2278fa8882b105430786a88dcf19742aa843f0dce436c2ef450590661412373c29320f518e686d9120870702e42e086091c72197c31c90db02fe1b9c1c190ab06fd1b9e2aa90db02fe02ec05680b90cba111c3298581031a26e437384c90b36168426386a70cfe14141af90248dcf02b471746398aaa19742e084488c63442c336445b8c5e0ce441a430f8c42155c32d861485c712d4243841e851b18c43168aaa825f18642c6857f10ca108486840a98a4602a40979151141e07fc2d784db132504be05485230cd6199c8a885290b8a0a340ea812f0b16176c0f28705042e285c32381fe851b0a341718a5922a24104054828d05c61e4c2e28a47145a1c2c0ff42e38b0a02a429184db0cd61974333904122a214a48d885db05c6406468284870272107c0bf82f1035603641348769142e248c7f086b50c710b8e6a88d05004a04e40bf82e302450a362c5812f943a02a618786e722a2148c146812f0a5215c422d812511a60f4433586672082144c399858d04d202a42c8815b07ee46cc2628dc11de23bbc779871708aa261a399c52908b606940d38733122d0c3e294852322a20a342b888d30cd6199c82085db07a216341348591098a0c3a373d1510a460a3409785290ae2116c09288d307a219ac33390410dce1ccc1e885130b1a02a42c8815b07ee46cc2628abd1b7a231c77647338a52148c8a8828d0ae2234c33586670e651b9e092851309821d7481191550dce1cce2ed82688dcf16342c884c50f990a36294845b034a39e4092852322a2234c1e884db0cd6199c289858d051a16441fc837d0286176c13484c51dca3bac77187331dd10a362c681a507a211a437382c3177202fc14687048dcf104416c8591098a1b9c5b6854b16e51b9e09c87e088b714a48a890410a46234c22d87b50cd6199c37382c30bb609a438280d9051a052a373c52322a214a482088d308b61b9c20885db05b2163408683d10a2616441fa8797098a00143e78e531ca239747308d9f1cb6395c03a891b10fe26bc17f836f019a1e9c14b8e55014a1d1a373c7b50b1a04341e8866b0cce16441fc879701ba2b6403485db002e006c1348f7f0826131471887cf1cc21b9c72d47b58b1a04341e885c5016211a423287e30b220df42c787970bb61f3c00284c516da26bc5b98e510476191a373c4cf16b9116e8a88523025e14a42b89041021a234c1e8866b0cce144c2ed858d04d216443da815b0f2e131472c8e511cba39846cf8e5b08b60334373915491a7176c291866b0cce41048a885290b1a14740f28587183a1c140e181e900820fe423486d8918f1c5c4c34733a2ae1ccc37984c0915f00648bf4885821a372410c8e74861f28b451d8a47061e296218bc31714b521d60ea814c90c321840e4429d86720a72362c2bd0d8921c630d8a1690db36546cc820d1b2d21ae70888f890cb190486186291689218617d82f9034642da41dc86b13f520a60f081df00510c96514832481f718547c080fb1c35032e0658064901742dc19587048ff7036486a47ed96862d2c2e38b468fd309bc1068e348fb318542a78fa68faf03b41cb856a8fa329cc50247b587ee44923d9c04f009243723d4c6b512450d862708360856b13cc2dd82b50bbd16fe31085be8f4f113420e87a08f0724cc49a477f8b7a0a944c080708b7f16fc7a7424793420a6c12347038e063a6c3818d0b1c751dd62e08e0301d11dce2e08ce9040a45a4057845e8e4b0ee41e5871d823e00a238cc5c10a72077c2ab47058fae117a37acd3908811b5e15e869a81fb03f40068f7a838316e48b481c1040907762dc862103ba2a4a35bd0af05b21ada36ac53310351af625082648d6f02640a246b583ae259a34bcf49116d18e67c288850a5e18e2346c26504d2070c0dc44a18cd20e0a1e9c7d907a61282344c52f0f65194632588848c732c8c1d58b2c8be716ec05f857703e917a666d8616870f1c941c345e5810201f41324243977630e41218c3c8b9f02e405d85d88b6f152c0ff45a390ca2dea2bec2fb039115e628e856a8a6b180482644bd94da12ec25e8a328a3b009c829450983ca053226ec5b5120907ae0f581528627041c4ad41eb862607fc2d6864d03d6294c7fa87808627137418981fe89bb07ac51e81ff1fea))))) (q (q (q (ReplayFast.packedGroup 6 0x3746e1802d00023c1c00486070c263c0c0558ce119c603c40778ea702f2015c03181c50ad60e140f481e30a82155411b8efd085a2b0438983ae80c702b405780b11716386403a80dd1b8600b40708ef71e0600047838451018235d476b85d30852090434a82730d423c24386808901ca3c0202bc0e11dee02b405780b11716386406e8dc31e06012c0268d751dae3bf42e9824121de2b02021c0090c22181c30980af19c208dc11d805680033c0c0218efd000203d46e1919f0d26408c2fc83be800304940218efd00123c0c2578eff089e03dc4b08f0505ca3ab477d80011c31010e781804308a6113c1fd8f0880af0cc477a40439e0a010c00480631b86015c096812b1d820b9420c8e6680c7037476080d71c320024303861305ca03dc257908d0266093202bc04300123c0c6e180571d82146c17280f7095e2b2477f804d1ae61bcc25f84890221015e00482e501ee25840d183588087002430886070c263c0c05880af015633846718efb000238640218ec101ba32746e18ef704e23c1402b81771d4e12bc77f80630bda1a4c811874322aa0e147808c6101f6106c0524063824a04ac8798e67057a2b1a02bcdc3005a01d400480c122ba35d40e28c6c80873bec0c880631b86037c02183811e0a018c6e180df1dee0d7c13881730002386403a80091e0602b4055851b014204940948e67095e3f2c77f8b2b00ae0e1414040a180ea031442e885501c61faa031c1730002386403a80090182014c0168f050ac21a4c39186b102be3a9c18d8ad680033c0c06080d701b603646e18ef71d820d7c0b98f0500c6000405140638a3604b4338856080133c0c00480631c32028477e80d119c2338c229844f089a3c2477f8f01094e12b421a8d2e81a3018c70c8f0501ea370c06c8ec1025a3c0c28d898701423bf407a8dc3001202ac6708ce3005e00c47338ed7096212a43eb40a380a603440dd40a19e0a03d46e180631c320364760812d001212bc05040639e0a002478180631dfa028c75683be8147061405580b1001202bc0518ec1193a3bdc07a8dc31aee08dc120823b1dae2ec477a4063830a02ac0588009015e028c7608c9d1dee03d46e1818700c635da101c44d1e01061e0c280ab0162002405780a31d82327407a8dc31e0a3c0c6708ce30256399c07684b109520e5c2b580a4830b0024781841b084610b478091671df903d606b8e1901ba028c76040a59dee3b5c0c390ef0c69028e0568165088d028606b8dc31dfe030401980610d263c0c81185f880133c0c78380090a2a3c12031c237048208ec76b8ef5009e3d6a004cf031e0e11440318eff001238640518ec101ba03846e18ef7005a028478084230992061414b8d58814303746e1802d01c23bdc0508f0308a20304052846f1ab21d246ba86a10ef608dc11d8308814b3c0c058841b085a0292051c07500ae3c0c18180a11e0611440518dc301be3bdc138826d1df63bd41cd874b0e92418c35080f522aa3c0207acf0301ca18d476b81c3230e0c6416a40e5883610b428f83951df9028e7818451018202c4051874b08de106c211842d1e0202966a58efc814700b4848840481433c240518ef701c23b0402b8f03014a1e6c3a5874701ca1dbc2e680a081cb418c30240a59d8201d41818f02814701d402b8f0308a2030405880ad19c2338c14a827304060c0c3a587490e8e3b0484886a1014a12e406e81871df63a9c6e184c9005a17b478080f504ce049420d842d02463bf417590b51f02386a004c0631dfe015c7838f0301b6036477b8ec100123c0403d80a31e1209cc18140a39e020e2c06c8ec101b63bdc06b8dc300ae3c0c78385c501ca028c77e40e588a200cc3d3841d1ab21d2c3a480e504261ca4852826d075e191c30140a39e020e2c06c8ec102ea036c77b80571e06114406080a31dea3aac18640a380923c0406d80d71e06028c0c3824f1eb5061e6e18d7511d23b5a051c38b1e0611446fb400981b63bdc781845101820024349869d20461c54051846f04060e1420d851f1e11002678184510182002423a40a39e0611441ee400981b23b0402b8f0308a21d2c3a3906301463e3400440a381b63bdc06b8dc31e0602c4139826d1e123bd405184131f9e009c1c28251230e1df42ac829e8147036c77b826d1dea09cc78480d71b863c0c04684350a4e3bf46ba80a280c73c1c03181871f2a3c020c3cf0308a215a43a58749212242940c38ef701b6038406f8e191d82370c01684058ac23c120c3cf0304e209cc1368efb1e123bd42808405099e061c75345699e06030423784231c32036c4af8ef680c73c0c783845100c6386406b80d90736370c7608f0301821194282c12d1e091196029874b0e8e4244004800100c10e6e78180c108e9018e03a8f031e0e114406080b1015e02ac2328ec101ba30546e18ef700a600b42648f01073615a425c80a51d4e3bec2828dfd00c5141607a8dc3005a3bdc78180c1015635d430785ed0d2a1a7435087150a0a099a307c0f519c2338c09290f30c7612ac782856b0256399a2b4cf0301821d1c2378505840610b4784850182b63bf2264cdc3005a014c77b80751e06114406080af084606142378d59046e08ec3a38d751dea12e40528c931d4e0c6477d44659e0e05d403a8f0308a2030423287230e8e11bc20ac41b08461052232c19100a6) (ReplayFast.packedGroup 6 0x10ec16640399e0600ec7808eff08aa370c01e8ec100763c040038e67001200bc067803900c23bf434e871508de106c036c4230ae2386202bc46b205900f60038e6702ba030201dc0571c3200f401d8ea7000e399c0ae80a0807b00f40368f06807b001c73380571c323c140048081083610d47818efd007a370c8cf86950dd63cac1df40a182c23b0201ec08100ae386401e8439086e00ec75380071cce00046708ce302ba3b040c181371d4900f60038e6700ae386404084351dfa3c0c01d8ea701ce000404880071cce3c14004803d1b86467c34a86b302050206040801b18c1020602b8e190002024a01dc0a100ae3864781806d007a3c1428a84510106001c733800900022b6420d84351dfa00ec248808108de1d2c83187290eb2455c1d683b109863bfc1c281eb08c22b5c2598b2b1205020678180d301023b0202bc0071cce028c02b40ab80022fe2051c0071cce058c0408ea68143454c783408182fa41b2036cf05000e399c6e1802f00121a2c7814043847a018201cd19f22ca1e9a003c0070072010c70880ed021601b46e140439e0a00e428980090d321bcc26080070072010c77f8e11095e03b4701915107a101b60048080808700e402180071c21010e02180a31c31010e78180071dfa00e4289844f01660324568846e800f3c0c0038eff00120004021874b21222204780806d1c3217b40758dc280db10d41434043800e3bfc021806d1e0a113c02680390a2600240508dc3019e02ac2378e19083617b41eb86990de615541e884c08143001c77f8f050002411409e82211d8101b6782844f00020e547678f0111021d2c0368dc319f604f41d98ec11676031413b406d8072144c06780ab018a11ba021ceff089e00e4289800100860e541b48f011676386406480a0808712642448eff1e0a113c01c8513001212fc3ae875920461d2c8aa8f0100863eec294404388c631846a6841b1c3203242374007809a00040038dc307e604cc03540079e06001c70c80ed082a00242f6869d0e2a1a5435080c30072144c237845108a611347838f091e02320404183831d4e3bdc0af80431d81001e0048001206a0a1c21a841b1e063c04226806d1b86033c055874b0e924244852918100c2019476b800721b6093c203815b0b3d01b6026800107e601b2055cf0300020a1c01c8513019e106c21a820308dd028e07691b6807300e47818f0501563bf402680a30a36032a051c0ab1dfa00e4051804d1edd03162118e18814700040758f031d82031478380ab1dfa3c146e180a31c3206341c840a381a60024000807d206a0a1c20d84351e0201ec226846f0e961d2484890a50ac246040038ed7080e436c1278ceb1dee1fcc0518efa818b02ac77e804d00720314065cf6f1d8103167818f050a2a00040758dc30f3605d406980090e961d3423290910da217b403291810e22386414c8ed721b63bda055cf051e06002400080ab1e0e145422880eb1b86467c34e871501661e82055c3a701560004075848a8167000420d842d050e3862057c1eb143902ae01c8d0517d63c12040c5ed236e386201ccf051e06020477f8039091200242578f070a2a23cc25f81310eb23a0476040819e0a3c0c00080ab1e0a3c0c01c8489001223cc25f81330de635cc6e1403981023bfc4248f051e0612240048001050e386401c8efd07ee370c6b986f3097e02ae28d85151d823c1c0c18131035900e62fc8039085a0e1a040c8491e061224004800107ea0fc46e18efd0066467c20882870d2a3c043f086eb010102968cf841d0712361434a408187120eb2004c0091e05018e56c86fd215d00260408125054a02040048ec100c6399c82e80450512370c0528125000205fc4838f6f045e06b2031c0631b85029604080091d8200046708ce3014a018c73340a5824a0a2482e843b087a05fc75240a188463da2040ce1900123b040bf812501023f2c73390f30141020670c80811cce047c0048ec102fe049400081ab09a62b0c050408181023bf402680091f263b02044c8370af1020670c842d074e002476081250112029405580b30302020455940ab824a002476081811df6010c6e18053085a032423887470156010c0648075015e3c2413f872302ee03068378ea6815f0b4405440ab80123b04092817f1575020677d807f0102020c5b28ea71dea11041838842814b02246e18ef71c32029421686a30e961dec31a8675046e08ec76b83091e1102966e181252122174c6ba80631cce012c08480ed1ccd022670c8125000201c41fa8f051d5a3bfa021c45308a23c241688f06801314146e180011e0a04a40758e668003010c76080891c32035c6e18001024a049c1658e668003022470c80d71b86036c77b80011e0e010c7608f03014a3bd4004824f1aea032c0b7869c814b014c03c826d060500260448e1901ae370c02980db1dee000478380431d8205d4781851908a2002430886070c2603040578ce1039e08b419883151d4e3bec03b835f22e902260448e6700863b0405683908113010c02bc1651d81010e05880ad015e2e2c0708e191dee015c7338089008602860b18ea68113028435180ad015e02c45c58e1901ba370c0168f0301822b0438680891dfa3c0420d8d4a8143015c73380ad015e02c45c58e1901ba370c84885ed00c704ac7824057815a02bc0588b8b1c32)) (q (ReplayFast.packedGroup 6 0x292c08d81ea821709ac3bf40fd942a03f42c38a4c81fb0a3c5288153051e29445298a03016a07fc2e380610f1a27bc197882281e30cbc36240ef805607fa071c5af06a103260ff864d212d02d606480b50b162942064c1ff1496110c7ec854a816b25bc7ec81ff0b62112c52940ab9eea1ee435f89ef0c321cbc51f40a1944a07fc29885b314a2294c43a901c813f2fdc2698262812f01242ce4081918a164446a88f10c7a02044688587118902060ff85310b5a23540f5809f1186428c3dc87b71ffa3d1446b80970b8e020204fc8d711aa428c3dc8ffd03fe14c42d686291eaa075404b85c710a2169204bc8d50c4e028445b407f85223482021cba314ce01645058d1f13ed00ae2e388830fbe178a000c001005614a200ac555074a20a2000c001005615fc00a88010a5600ac2dc866b06fe015c2ef40158002162c00a80c9021500560158c290b16010c2bf801500a202aa00ac043000200542bf85b90b16025c7f081d50aaa384405a40158a1a143c2dc8bb9002a00762bf90e0802b14342878bb9020e010c2dc80bf1fee117a000c00109f2162c2c6882d165e21ba000c0010b8a16e42ef857f0b16005400f80430056027c02890df02a6441487d810710a601f400e801f00fe072c3ba8862813f229c45885c71155000604f80c901c6162c286850f177203bc2bf8a5f008635f4015851301fa12bc2e280010abe3c947638f230bea03c420040fd8afe010c2dc8a650506072c0e040f180f6034c3e38e2308462dcc43f85c903261cb2077c0e30b1624fa071c801013d03262c680c90a1e14345dc40c98086014412b88010aaa054c021863d1afa43ec064409f8b8a056a02cc1ff0b8e299a021c02b07c613cc2dc8621008615fc02c866d0a6a182c304860d00220c3c0fb80e280b300ac1f1857f09e6041c07185b900b223843d1405980560f8c2dc840c8087010c2aa87848087010c279825b01e1010e27985b90c420162015c5b90c42010c2aa802b09e61e143de80598cda0044078402b805616e429080a90bbe252402c85b90afe010c2aa802b0a4202a42ef8249052a1fec2c6858b156e067c04f8a5f01de03f407c811b128d03e6335831d06420b140ab40ef865e0a1407c80130fc102ce8378322813f01640a9802b0b72148405485df02362ada02cc02b0b72148405485df008613c42c685550b16069c731837106f2221450e84f109b621ac79788ba805716e402c858d03ba010c13c81a921aa00ac0598fd521420f641ba8555013e03263f084210fce112c594402b84ba00aa04fc58d0b16287202cc0430afe16e431080590bbe027c34881df230e4384083845e813f0164021858d0b16075404f8fe102221f9c09740b58b1a02d408840598086144c2aa858d04f209242ed85b90afe45a412b805907b20954070858b065a0f6412a9005202644145c4815701de054c08540b590fa04ba02cd123202e325c324867f098e166c266855d1afa10b4357805900f2032402a872c8087162c2bf80b50a4641048a88043015740e40558a5e81fb1fb478e40f996e62ddc57a85c70c5a0d9205ac0f9034e067c0d2857f0b72148409b80b508d6015c28b82d102be297c0aa814f05b21cec1ec832d01fa40e4055414f8afe02d41688517029d05562bf80f9033e04dc0d28517016a0b440aa415f80a205563d2814f8b721bea09bc0f90b72177c0858051033e143442d8bb90f49042e2c68a1c81fb03f40aa83cd07760c92055ca2d14ce02ac52340f98216440408580e114e2163407c810b01c23aa41bb85b90c4202743368043143903e6085837106ee18842dc82af01c215fc2ab91690c1214dc2ed80f90b7e0f9c7b0841711fe0e3c08687970f9e39dc5bb410b8b7218842c68137034206a40858071029e0144021885b0bbe05840e4815f0be6155c3c282911a7a03e40b2c0170245058604e836a82bf04dc085814f00a2010c42d81a903420dec0e485f307fe02f40fc410b8b720dbc1ba85df02160f64304800f0aae00d421a90491671053e2dc85df026e16340d4807102be0a440a7415f8afe042c4ab85d8816b02d405b85d882b716e42ef41378b7204dc2ef414f9aea24ba09bc57f0b7243842e781aa822325347f08b2713422bac043829b1812091a085c5210151040e0ea83d081f718ec87f40f58c4241f2078c5bb0aaa15fc7f8804711c503be1a78d3481cf461448f40e58d2e233a071c5bb088a23840fa40d1962a2c4479981fc8197075432340c58f2e172a061c10113a903060a78d9b033219cc5d284fb09fe0d8c1b38333048a2c12059c621130502ae1b081fe814b16ec2ef40a383e6001a050c1ff0e7222d2040c64300c2169419788c1042e1b12036c39d0969018e279904680c30cd43c6404389e60f4201ecdab1d3e0844751403b820e25e201cc629051900264a38ec2800f00f476080070836010c77e8f03007601b47804007801200e46e180071cce00bc78180cf00c21a7438a803b22c23c02021cf05000e399c01c8dc3005e00ec7808009092202947814039800202ac00083f5000e399c77e803b1e023c0c20e8f05092200e437a8b1a8073001c5f740019dfe00f4760803b1e02001c73380091e0600047b98dc3005e033c02140019e0600f4760817f1dfe00ec780800119c2338c2898039026e018c70c80c9084646aa031cad900c6) (q (ReplayFast.packedGroup 6 0x22c23f8357001a022c424806b012e18ec083847f0c46199c32e84f109363464022848d007e14fc00d839f00da24b4769403f87da00fc1fc408b909201ac04b863b020e11fc3118be501ae2fbc4a186670cba0f1408f82c30fe204ba026c10717ca2fbc33383c5058600a2006c00d00d603dc164810708fe013432d865d0946022c04f826915a62ad204fc2c90116355455a408b8cb608dc1ae82af04c209a487e8d550ab61574283809d0b42003c3f4826f06de4264841900e809b16f4083800d009a240413080db06262cec5f7404d820e0b0c02680971a3215b423f86230a7a01ac07b800d1fde20e408f87f10116082c04f832f03723f841e88b79173602441cc8bef074e034204fc63b05da048488c81228117041c00680d904d1013603580f70b2500362de800d009a23ba022c12b01d100367088121020e01ac07b800d11de00640228fef21ba35944e1832f1fc2022c1e88b9b16f202441cc8aea811713d4522406b812e01ac68c811b014e170408382c3023e14dc27385d1013e42a4090853901ee208c86e808b035a048a053c09700d6346404f853701ee0bfc08f87011051027e04b806b1a3214e423f80f50b8203dc08380a710922fdc1e18c170236089408f803f0212153c3b9804501d2027c06140a7812e01ac68c85370a7211fc07a85c101ee041c08d811f025213c427a822502c61c740f6882912ea042c0b28045014e030a0b2c107012e01ac68c811f025213d40b181ed17dd058e2e082c30aa22132094c06b020e1022035c65d1b0218243478011012e11fc24e8035001e11fc311811b025202747b1806a825318244a040f7812e11fc31180f702520f1c0b186090d7600d44a041638252170407b8097020e34642a882c3046504a608d849301ee025c31d810708fe188c333865d09ea126c35d82f31a320e5c097853d0b1204a43d983d2825f14fc487812b803217a2094c11f2152208a07bc097020e11fc53a833f17de199c32e86bb05e6346445781c701d21aac411409781ee025c308868f02360b040848bee824742dc17f40f7812e0b0415f82bd0c1a18ec083847f0c46382c5f7849d0112199c0744097812e0afc16080f700fa00a430681ed0a3a0edc15e81070d0a024a07bc107012e0afc15e8c670b39025e15f82bd020e013c04b40d980922fba06bc3b517dd030e1e881af05fe02440038ec51d7236e47648e09041e10944a840b98f2e3912048c8d9119501c629b8b9480df07fc2d8896680772ee401d406381ae0fe201ec52f09b900de6228c470cd900960e281c312263e6a00bc0170b22248a00bc5850b22341417a812f01fe005c01b80250aaa013c25281e4806f005c07f8047006e155428e8f98806f341417a80ff004b2fbc01b401780de0abc01e80ff0c66341417a82f1002e2f945f7853b015a048c07b8024802f02e468282f5007a01bc17882db002e030c45f40179a0a0bd4152871f05e207cc2ae8071020e036420f914f002e0244049825300c501be68282f5007a0a9405c82f100de1c7c094807180e209d2094cd3d002e107a038c129010101be68282f501fe1f1c6ff8036807b341401e837901fe0bd444780b905e243cc367403d8172341417a82f1007900962438025002e06145f7403da1e603fc0408071002e01bc38f812b007a058c4364071883e048c0568071030609d205ccd0505ea0bc405c412f9a0a0bd4178812f0173081c10480230172048a048c0910126041c201412f8c66341417a82f10c3e05fc0bb816509a204bc0bc8187211a03dc0c94187808e436c1788d0505ea121c0c3832b012202b4091418785e2341417a841f21520dfa0bcc2f11a0a0bd4319817702ca05e4682837309a20abc2c585dd208e136c50b86b50b6d04be1788d0505ea18cc0bb8165025e0de40c3906f0d9d061e2c582af03c904be1788d0505ea18cc0bb816509a2187c0bc81870342067c0c784b50c2604ba0c7cd0503420bc417a81a5031e2e244b0418f8c66153c2aa8d0505ea0bc4242861f020e20f438c81e104ca0dfc32a828b031e0d6a0d2cd0505ea0bc47d38960833f18cc68282f505e2187c0cf82e28343154c2de81e4833f0dd47b0412f8c3e18cc1788d0505ea05dc2688193090e107c854837f065604ba0c9c7d92119061e0bb817909a202b4091848701ee1f620b2c07100de02b40b2417f9a0a0bd41788193030e05fa0c9c1f1101a0fba0bfc63309560bc46828193033e00940bf419f9a0a0bd4178841f215242da0c9c2f521e6134430f8193024642a405c80bb07de0b1c19386808327134430f8023004a03dc30a858b0a7d05de0bb810c830f01c403780b108f9061624f854d07a5060e38f812902f1060615287cb04d105fe6a88e6282fb3e9c63e40a78b7a0abc68480a706860a2404e842e82f31d6c40a82130422393a01ec03d1b5e08346d6417788fe0cea0b7cebb1b6604ac720416b89e61ae20b0c5ad22390406080892482bf13ac215406980d2353c2c3806e82b716ec28541558c360ea20a7c4df02d504de2dd81b6825f162c0f241118002285a05ac0310ea61fa2055c95d153d02860888125051e294407e80b5025e29343148137149602840558b8503fe12f431f84810f7d04de2c68a14825f15fc1478a5101fa294c86187bf016a0abc2de832b14960d240ff4111919a0a3c5288a150b1a) (ReplayFast.packedGroup 6 0x29a056c5871ee9029e05386410c52430c05680a72186160c50f40ad8b1a2d12053c0a7001a190431490c3015a161c4e48063173102b650b80631345029e32286410c52430c31e8b3f0b0e267a036c06d1151028e0368846812301b48ae408b8b22291a044c1e507a1021e043823f048233f2043ccaf047632ca03dc2e10af501e65c8895903e62a6a03bc001173501d617f810d035e024405c4071945a021c4bb406d80f2028c038887b015a1ee43a0806d014e2222036c079014601c443d85b300f601d43a0806d074e10c4270889480db1d9403b8c1700d901de051807110f601dc03d8479112a138426c406d80f2028c038887b00da022c1ae815300c6227c4048503011101c6051807900da040c03840a380f201b4045835d02a607fc5d787990f761d7c86186451a2a0e9c705888b0976046c3f74089801a222203cc06d011601e445690c30f721b0c45180011756227a03cc06d00f21e643dd90c30c82229431480a280f301b4058882700ee01ec03c80890afe229443c90c30b5e1ee42d387650bde3d34448408980da022c1ae81530162209c044852d0bce17c432087b90e121d942bf808b00ee01ec03c88a5212a212c4488ba50b52221a044c06d0162209c03d80790b4e16c42bf88a5100e408404485bb011601dc03d80790e121d945fd884b065222445d28bd7110e0f9c44e40b180da022c03d80790c52410c32088a50f7200043618bab114102be7ca85e10a85022e04580ad80da430c41840a38afe209a045c8170116028a053c07b00ea16cc5ff40a38f723ff44128baf03fd022e04587b90eca18842dc8d1b09b60004050807700f6207c26b84fd1061025e00083450b720af419382af216e0a842ba85df0afe0a7a045c7b9011600043dc80a10d8601dc03a84e902d2065c08d808081171c2403b8079101e0ae440940719c0230345d7406d811601b43ff882b0b161fdc03a8097104e3ee4412406d906220ac051828f113201dc03d807500f201b43cf879d0d961c3c3a280ad000201c427184d709f2074480881690b5e29a443c40719056187c038807700f601e442c889117f6404442284db09de102c439406d9056029c03680ad80ee01ec44a84e3174a135c44484f9208101b603d807900d9029e415807b00f21db43a2870f000201b4415861f011201c403b807910be22544518bfb09c6186c42786e5065216cc111887a814720c403b807b01162eac360876317ae207a04fc61b11b5025e2c2882a811701c440b4089a15a31a2038c017105501b68218585104d01ae5628af10e4e2dc2031c5b500c6075c7ec81d9074e07547ec83d11c1624a4446864f124d018e2da8fd9039901361a5834c80972bd40cc8b66808b002400680af142d010e52e84590641006e3fe89f6801300240218035003600340838a4f05f611ca01fd11504d10026083801b149e010c006803f078600240a98a588013010c022803f0786041c41f8035001a0bf41e283b5035e0244004810714522012004c3530011011600681ea808700d40068017190900fe2c68bef007e00d43c3403f806a00340228c85001a00d44f48a750cce21245f780431312240479f804503e2012c209803f05ad012e4c483d1009901161578043820e29d4333884917de003401a8269050e02b47e5403580362124083847f0c46119c01a8a7517de199c08280430096179403182d30e3212340358269008a0a1c31b88e080d715cc0448ad90ac5018e333810707d201c428e826900c60df2025c2af08fe119c42485fb006a29d4333800d020e0b7402583ed17de010c0a98591009b0be452f87e112a2028c545404b806a2fbc1fc806701d5010e2088d5d07f200fe05880ea806b212401a803f0086031c2c74043806a0ed423f8467020e012c1f28849009a012c01f83c308fe119c00d81070c46010c66d85bd0c2d010e5bc83d10c4a18cc31b8042809b20e423f84671f2630a2021c04314bd012e1da83c3020e012c41f86a4809700fc1da849b022e013201fc035076a0f0c23f8467020e00fc7fc8a5c807f006c1e1847f08ce188c3ea81170c6e18cc31288491fd2041c0068035007e07541da83c308fe119c01481c31fde012c4868b9b14be01ac021cb9b1fde010a035c6370c66297c424890d07860e9c0068c2d0d122a8c5c98b87173e116c56e404b9fd207ac0a987dd108216ac157880a807f2da40394035909200340c5803f00961bb401a404b876a062c01f804b0786041c41f849b03160ed423f84671092003408386830456185c3d58f9300d61774250406b86b241e434f404b88fe119c424800d020e2f9433382c30c2e0a2c1ad822b209500fe0c583b508fe119c0068107009601ac41c8511016e1bb408b803e80d7012c0c583c308fe119c006806b0dda0d4c616851080d712340f4404b87e2062c1da8849001a041c23f84b50c0e012c3d68fbb036a22cc3768353185e2cec63986bc8097045c1da83c308fe119c424800d020e2f9402588b3185e2cec2b9404b9db600fe0128028806b22cc6178b3b18e6097a00dc849001a041c23f86530cb61804304860d0cba127c53a8035001e1bb47ee801b050e062c58c401b806a003c329878b031630ba006c47f0c76025c035800d0236006c3048787093d006e006862300d6046c00d863b08fe1f6a00dcbef009623ba006c11b001a)))) (q (q (ReplayFast.packedGroup 6 0x13e41f1806312210176107803104fa38d436f902b221e1a4c33186210c3e19842c988031f46330c60783eb1add015631081150a12106c155805480a30454310801301ca142420d82ab0032188c51a84bb00a201565e58bd500aa331c1b685db17862f645f18bed01a60d0413d806c80a30454310801301ca188c51a84bb0a12106c155801900a634fc663836d00a2017410785db19ca321c67c8ced04fe016e0b9806c80a3188449540238c3e18840f282fb17aa32dc00384c5041e07ac49540138c42187c2c98621022a008c0f2811b22520aac00c86630c3e20842ed801314be13146558cc919aa3334055855f0a3614546608c8319a20fac64e40138bb6198c4108621022a079415982ab024a188c0f5850900a2016c035801300de2714221406f8c4232ac641851b00f1004e331866103ea079c009406b8c42188c67689c500f1016e31081e51afe34fc6668cf117ce3624067845306da039c1078317006209f4051833d1aa501465ed86410f6e1bfc3108a5513b624ac52d829d13e1008e08d8019022a0a54310861f03ca0be487a80071a7632dc0738031041e1f447f283011b060c5a00cc2830412081400c802305c2188c236811b021d0136026805b143101360288fe100d601d411b8a1f0c5a01341ae832b03fe14cc2e38a1300de285c43885ad043a34ac3e48677112e132c491868702f60abc3d881bc809b07fc02689230f1e01f450f888313a10136026858b142e186c03580c880fb287c316807500d601342c58a1710e214bc04181ff0b5a206c03e8897042e03c2041ca1f0b8e07fa03ec83b112d01d6026858b00d63f8450b8923007a259a037c58b009901ae02687e509de13b4507816b14210146026858b143e07fc02d8a190b8e14cc02889fb0b7a259c333865b0cd23d4c5078a171fc2248c3d4803d0e0e109c125405b8b0a0132028c017009b287402680511fc207fc0888161143d014650e804d1fc2195c0288a1703d6029c3dc81ff00b6392c508405b8436029a028c001009b1f9450e804d0c323f8402880a70f7201bc36e4051943a3f844e8862b00de2102026c04d0022285a026ca1d0c323f840f580a70f761f9435f86cc80770b9c24b402b8c32125a00fc5b103fd007632786e88023162c00a801f0afe00ac00e8001002a162c008858d0afe00344c290390dde3fa47ba87b90f861b7439080fd03fe279c2d7806b145e27f42e38060803b007c2a781df03c21884329805b0b16007c00a81530afe297c008855503be0ca43b982f9011a001a008c0510002005400f803b00ea00442aa854f03be07842bf8621001a2614056801d009a0adc34d807d01061102026c0a70f721c240ff804d217e171c2cb909513e501d601d8011003e153c0ef81e10c42016a028c03b0022007c2a781df03c21884028805b90a61b5a028c57f0b16297c00a80010142282c4fb8a6700b2159a01dc58b002a007c2bf802b9f1e0be400381530125007e00a803b003e0ca401588570c222074837818b182500ee01588570b82007c19482c300a214dc24a8441011e025a015d06f002a014400f85c106520b0c1e583b914520c8c18f822b04521c947734027856246ba00fc0510162008c2e0857f00561dc4059801115a6041c0ac83d9086624040e79085002a176c29c8027003e01d42c6858b0002166402d88f7016e046401d40b7836224fc0a2405b80b60fbc0d8887680b7016c1a982f91e4d02ce134825f0cd6089c2ef8c57088902c601581070b3901d602885c109ea3ed2015c07500560144047807d10ae025e08f8bbc80eb041c028843b00220f6202dd0c101f500ae2c5801502a6251c1a9858d1a720144008857f0b8218840158fb704b22ab4336843705f23c5c78c894b1e2a016c6e6402b8afe1704532858b002a054c028857f14be00042c68153023a01d459f8dbb15d225340158b4680eb1c7c4914051812e01442c580150002003408d8074812f162c00a82f90b8215fc532858d00a2162c2bf892f000e297c0f98a808127297c046c92f03e62782026cb2f014213f4500806113d9007605387c30e421f043a887b90eca1d543618985015a292451e80a1141a27e441784b701823a4a00ac0010b821884380832b002a024c046801d009a025c318401d8b820abc00e4097801a13da046c5c1055e177c00a80970162316c046912b0b1e155422040b1802a1c040498001009a072485b82ef0e6a052a049c5c1055e177c2e280150b1a162c000809305de15d416f90b68127072419780b08087117c8c38019012600fa00ace630b8a00542bf8ce90b16163449189d100860724003832f03e6297c3c68b448087162c2e2800100860cbc2c6858b016328743c68a1e808742dc430914e802b0abc19585c1081e09942bf801511c2435200ac40f0b1a15fc2e0832b055e078438086210022316c2ef85cf016620a400a8d71008612cc16340158b820abc310832b04ca00442ef857f0cda10dc2e780b302ae103c2c5870101620054149832306b502ce2e082af0bbe15fc2e7858b01620a4c1ad82c5016502c60e490b702720bea057c64f123902b605387b90c321b742258fde814f029c7ba80ad09e616ec8a881370b02087c2868b8b0bae08042ef80af05520ffc21f40ad815a02c486180a7016e2ca45a48155166502de000800d1c221f4c1e840b18222) (ReplayFast.packedGroup 6 0x1ee43e186c30e42065422e89ed00a221240f782e71462059c0b684bb028e00fa028c041009329240fd864b077a1e4451140418116013201fc02d140207ec31f87c30e420d8c1978d8b1c9a3f4c12289d71aca25b2017c02f006f16440264031805a2802017ca470ade00b47ec815303fe3f8405387b90dba00c42d68011148100b60ff8017148e2924016896d005e0284313800114821ce44934033800e1fd2016c033005a005c52380a70f7200541578a41006e0ad40ff4037802e291c01683bd144616cc0564033805e0282018c1ff0b6225b2017c513002e291c52486270c963f640ff878102c216c4520801512d900b600b8a4703d6008e52080218b1a0132009ce63055e01a42d0400b8592054a003c06d004219843328007001618840f280411612004c1ef803e8017008c153800b000e008400986210cca187c3308ccd098a0f7c13440238016001c010813b0042004c31086650c3e188c33082a5021a09a4011400b800e0084005814301ba004c33186210cca187c3308181054a3aa417f84490a11002e31185c5005a13e40058b2f005e0862005c02d09f2188c00385c50cc6002c62c802f165e14ac2d1402f800e04ec010402d809a00842fb85fd07ea12d2005c0210c4605040864007800e01340108623005a11b4076800a805b00841fb8d311a7e34ec33186650c4619840288c8f0a3628cc2488133006d001e01086630a56087c29180dd08d6145c680802f1a6600b402680070b0e01fa017c02107ea0132016c02101ba004c6898d3b01aa144c22784750e9e014437c87cb071a32da010c0130cc2177c010802d009a161c02b402d805a017c2ff861f005e03ec02e402f802600b468b805f19ca09bc5ec80cd00b61884311835d05461bdc8488e87157e01940178cbb024a05f4624402d809a17fc0188665063e00cc00986630c42187c311805307f200b428e8fa7183a013c18591b7220e012408d88211191012602480130cc2177c2e28033004213e42fb861f0c4617f4846815b05920d7402a82a7043239f43cb405580be090a016c05300be198c0358055104200b202ac5ff0062199418f805f0c3e03ec3c1402d80be01ac04080130cca187c311837b05f6043408082c9005a2eea029c021031a004c33085df004211ac2884031806201342c38021002619842ef846b0db100c60108189009a161c31085ff00da171402b803100ea008427c80130cca19845e3826100a5012600980551a4500c60378665009a161c010866100da015c2e2818909f2004c03c82610062014c65940318042062433285ff063a00c4024807a806300bc01881131869012600986650cc2098402f806b004213e4331861f0c46277403180491a7a14ac029892f1252333203dc05f00d6339466c8271195600c411c8d8c80f317fc31080759f4e1492037c04d00660fe2036c0130cc2177a02fc04d004213e400986650cc2177c2c381bf0b8a2994674826100a60b8465b40538c42187c02984c480bb0be46964053965e0c5a019c4af004300cc0108be68067008400986610bbe0b3c0298d7f0026187c026906b07e2348c6c38d3f1ace114417d807b00660b7c6788d5302f609c4108809080b7004c67282111a2d014e0108d7f0026046c8948119059e00842fb85fd009a12d47f283051b0e11440928139026a328c62c847522ca2512016c013186a310405a8c388043004c0168021059e03545e8402d805a0a9c62a402d81da188c02990930059014e09a8d3a805b004c33186210cca187c311866118fa3af469d8cc91fe209a417f814d0989008633185230c4600845f4805b054e2eec0868013026a04c4364402180da013402f851500421d2c3a6909121361b440168125233e2514029805d026a04e4618405d82ea1c42029c6630cca188c33080371a6204c4241402d809a004c2fb86230bfa12d4153802d1a2611b48d180ed18fa00cc02e8cb6805b004c33085df0cca187c17f82fb00f60b2416f837f005a014c620809b187100b6026806b005a0c0202fc0130cc2177c2fb861f0c4617f4693805f1a8612d417d82a700f60b2408f8c5d19ea31f405a8cd080bf01342c3806f1a8604940098d270cc204d41778c5d14ca00bc02f8cf480df187c49e8d4280db004c30f835d00da349c6a182ff05f204e416f8ca506be355a036c35d0cc6148c02dc51501f900b6017802d006230d402d8bfc80d701ac0368bc7042232aa036c2130ed501ae0098bd11966083c66e40638026021c6058bfd0472301202ec2132295016e09f80f280ab0a9c62040538c42188c09a817c80a304f42364013802600662c3804c8027004c06f8019022a198c310861f0c462b4c2ed859303ca0fd4075846d02760f7c17f8ff10a12297c26287970575008e2628c348027006400980230c3e045431081e513ea413c17f84c501ca01440708c8f025a34fa028c5f70bfe31ec17681528047187c0098621022a07941558623004602042628bc7196e331c64181272269008e08a80190c42079415585090836008c5e38cab199232dc02985db019e331c1b68cd5190632ec13e805a8047045400c801300461884311831700a241c402881150c42004c07282c9003217dc2ff84bb00aa018c176800702420dc402e4063822a188407284bb05920aac00c8cc7024233c402ec1150c421424107805d165e)) (q (ReplayFast.packedGroup 6 0x35ca022c1a70b0242bc6798529095e014201fce7b002e018402181a70b02011400b8e7b00c20bbc015802d0c3a007419c803f09f21f140114045834e03fc35b8ad710c5010e00b800e800b01c40024041802201ba01fc033005e00448a8904100e214a40d382d900f100ce008803f007600cc009800d00020074001864b013e1bc4118800a807f00cc0088013001a000400e80030c960ab438d83e3032200a2019c033006b192c00e40338022004c0508199004e123c00dc71b00510046008801980b2005600c80748023003c01780111fde007400a802d066a192c013800d0f92225c00d85ea8053435c005402783fe16c42d68043002500560ff864d0652194c0078011003a00bc0018fef0b5a14c400686dd0db61ddc39e8015042e087402c80750046038c01d800700fa02840cc8c070b0e2faa00ac00f1fde193400185ad001a1b34298802f003a0054194831d056e0af4015862f066e1d84011801d0652194c41a847b0142293c00f40258afe000c03785b6802b00540088044802b0ca42de80270052098414a8025002a0cbc0ff801100d600fa014c025002a0cbc0ea81ff002201ac326800f000640e44c280330a9200d2012c0410652004441f8fa70a3a009424a8029011e013c220404183fe004400185ad0652003c011864f002a009c20182952072261402040438022000a013c01503fe004400185ad00be009a01ac035146500fe007864d1fde017401f4027801e00447f78027052a07fc3268041865e00fe7af802e804f009c0264035977e27fa019c04b073200d2013c1ff042e005400880031fde16b4298802700be206c2e280a4804f161c03a80111fde000c10b801500ba07fc2d680590da9005619480230c9e00cc03480010006194c52781ff00ee14c40368818801f01340ff801500060cac15785bd0086177c2e2800f18b6021c013400f855e010c2de85df008202ec2348577001e011c3ca803f05be0bea023c043008202ec15785bd0bbe11a42bb800f06de0cac01f85750302012201fc2af0b7a177c00a80030b8a161c03a832b023601ea007c32b002a16f485b81c9001e00fc02981ad02860fe421d83c10949010615785bd0bbe161c36c80150006161c021832b055e16f42ef902d216e064424086c7081e0994023851d010a29748638041003605a2021ce630b0e0cac15785bd010601543ca807f1a9e0bec1a2804280ff161c02a82af0f2a0bbc00a80030b8a0cac2de807500f744e43c7803900f6159202ac0150006171419585bd0b0e0abc02a81a308be01fc10b84690c8e07541be858e80ab020c1b785bd055e161c1958d4f0302027401f805508e5021e10b80ca8107161c6a781c9216e16f415785870b8a0054001832b010602f405d8469209238ac01f805508be06b410b81431241020e15785bd00ff0cac36c845e80fb00440ff800309ea29d402f87f88007000c52c407b8006023203bc00300ed01c600180708097000c025401b8006006a02cc00300b101e600180c480eb000c52f406f80061312036c00307c101ae0018b9a80d3000c486406580061e4a031c00303350186001879680bf000c746405d8006391a02dc0031059015e00184c08077000c516403580062bd2017c003141500b600189f68057000c4f0401f800628ea00ec00314cd004e0018976801724bc001c0210006022400588490099003627180228017002c00984ed0019004e00e8a34801b00740e9400b8006007400f89708007000c00e8a5a800707fc00585bd001a000c026815306560abc0094003820e00342de800b00560abc0ed80030027177c2c385c521c22cbc45c80428007015c085800307a2103c2c780072012023c3bc8012805716f4006802b003a27c2015c01d00762812001c1d521861efc37080570c7a147401580070006164c10a8295014a17142ea889b0f1900ae86187b9003a1f7402e802a801b002c86187bb003a00cc0178022801702840058153055e16f486187b71e8a00b2005c00b004613f482d805b07420204197801d001a00d485b86e28017430c3db8f450f76189c00e88930652002c15e802323221d9c2ca87808017054c8af81530c7a1e3419790b7001615f202ec01d0791016e25b8bcd0f821d443dc87650eaa0ba202bc0211256007600e81ea8083136c020401d80ae00741e8405783aa115c0534049813a001a01dc0a70f861c84858881100c100760f580a70f7e00742e181ff00b608d401d81eb03fe16b405387bb00ae008a01dc1eb03fe16b400e84f3009200ea02dc107003900ee05387b90c32003401d40578c3202bc07e401d8a8223ec0f580a70f72186400e8022806b046c005c035034e07ac005403580ae013401a88490111015e0f58191014228d44ed8a5b0c56139427e802280ab14840548e6280a7170c279804080a30fe40264007800e088a024c0070d2101060038f86807f001c336400b8016276a018c15103fd00be30c8a2707921cfa016c311004700c401f8023148e249c17989d70b0a29240778a42804700bc020802305ce00b45008a49005e07ac05380ad0f6e1f0c2da85b31e8a1c844b68a2309e600cc4f684d51e61008e0118051009100fe01f808080a300bc278802d14021604028819114920e4c4f64051800e1a443d2403f807e008a020c001148100fe01880411492013409281eb014e) (q (ReplayFast.packedGroup 4 0x4006800f00160794037801700220054003cc37000e0dd42c0401580020d541ea88bc80230004006800f03ca01bc00b8065079e395c04c80711c29002e026800d001e002c2c681e4801700444c2801d0c96003400780210016004c001803d0029006e006800f003100460008041001a005c729800f021a21a435b80711c2500360139039005e00344c2801d0c961b7438d80a10022007400c872700590036017801b20720094006801d005a0cd401a8001007e13e401940258022006200dc02f2072009c008802501420074009864b091e066400d4025803e004400683a72072009c0008003075600ec009800b006a16ec0d98659010a1bc467f40198032009c00680092072007432587c90e621cac7a28029064e07fc012800b00ea1e2415e82f70055009600680248053002481c802f004e003400e864b0d9a19643ab8721001240e401984f9003e009c00980290322066405080010046000c2c0814908f600ec0ae815e801301342c68587006e01d4004800d00de000c297884900c6194400e403f8006009c36d87370cf6179c2a24017802e39ec00f804d002e39ec03081a7007e016c4c5818d008620842868067017e0c9c1a389b501f1010e00b80431cf6018402281a7031a049407f8513095e045c0ab88771b221c0c6d480570de6) (ReplayFast.packedGroup 3 0x37001200340078001130a002c81c802700060184009801d05de192c01586590e1e00c400c802c800700340078001004e0064016801f0142053c011400180360004006800f001607940378003004e0044003800506aa043451c82ef027e05044c5805100e60e8c2c383db00ea00e440091210a8d0016006800b001e000403781e5000e005c289835d1cba397c0028125034e262c72080231c0e034c7188171033a1b4c38a847708ea08841fe8e590822396a002c00d002e0004005800f00de07940038081000a397c04a82d91b3e04b40b74007802e21a408680068023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36655 : (runProg 6 (evenMask 217) (s36655,get4 s36655 0) p36655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h36 h64 h75 h78 h84 h90 h104 h107 h108 h109 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4192 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R (R Z5344 u26 26) u90 90) u109 109),Z961,Z961⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z6927 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4552 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5452 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6292,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7147 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z453 14),Z4862,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1447,(R Z5616 u127 127),Z1447,Z1447⟩,⟨Z2415,(R Z6454 u28 28),Z2415,Z2415⟩,⟨Z3574,(R Z7591 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z739 71),(R Z5218 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R Z5818 u109 109),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2694 116),(R Z6678 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5363 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1927,(R Z6082 u104 104),Z1927,Z1927⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4671 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1206 u56 56),(R Z5495 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2186 u108 108),(R Z6332 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,Z7308,Z3373,Z3373⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1497,(R Z5657 u36 36),Z1497,Z1497⟩,⟨Z2484,(R Z6516 u104 104),Z2484,Z2484⟩,⟨Z3619,(R (R Z7743 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z794,(R Z5256 u36 36),Z794,Z794⟩,⟨(R u65 Z1703 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,Z6735,Z2738,Z2738⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4368 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1088,Z1088⟩,⟨(R Z1972 u104 104),Z6126,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7068,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4785 u26 26) u90 90),Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5531 u36 36) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6374,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3451,(R Z7413 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z586,(R (R Z5107 u84 84) u109 109),Z586,Z586⟩,⟨Z1577,(R Z5696 u36 36),Z1577,Z1577⟩,⟨Z2560,(R (R Z6556 u28 28) u108 108),Z2560,Z2560⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z5297 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,Z5968,Z1751,Z1751⟩,⟨(R u126 Z2816 126),Z6803,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4467 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1124,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6168,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7092,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4807,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1375 75),(R Z5580 u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u62 Z2356 62),(R Z6410 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3512,(R Z7522 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6608,Z2633,Z2633⟩,Z3729⟩,⟨⟨Z909,(R (R Z5325 u26 26) u90 90),Z909,Z909⟩,⟨(R (R Z1789 u36 36) u43 43),Z6008,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2935 57),(R Z6891 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4239 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1895,Z6057,Z1895,Z1895⟩,⟨(R u121 Z2958 121),(R Z6936 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R Z4575 u117 117),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5458,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨Z3326,(R Z7159 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4884,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1464,(R (R Z5631 u109 109) u127 127),Z1464,Z1464⟩,⟨(R Z2426 u43 43),Z6472,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3591,(R Z7596 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),Z5224,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2700 116),(R Z6698 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3782⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1051,(R (R Z5368 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1934,Z6092,Z1934,Z1934⟩,⟨(R u57 Z3020 57),(R (R Z6997 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4707 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R (R Z5505 u117 117) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z6348,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3384,(R Z7333 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z559,(R (R (R Z5081 u26 26) u84 84) u90 90),Z559,Z559⟩,⟨(R u126 Z1535 126),(R (R Z5662 u36 36) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6524,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3635,(R (R Z7754 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨Z1720,Z5898,Z1720,Z1720⟩,⟨Z2745,Z6764,Z2745,Z2745⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4393,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),Z1103,Z1103⟩,⟨(R Z1976 u104 104),Z6134,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3124,(R Z7077 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4789 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5541 u127 127),Z1341,Z1341⟩,⟨Z2304,(R Z6382 u104 104),Z2304,Z2304⟩,⟨Z3456,(R Z7447 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5130 u36 36) u84 84) u109 109),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1582,(R (R (R Z5704 u36 36) u117 117) u127 127),Z1582,Z1582⟩,⟨Z2585,(R Z6568 u28 28),Z2585,Z2585⟩,Z3690⟩,⟨⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨Z2838,(R Z6829 u28 28),Z2838,Z2838⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4487 u36 36),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1128,(R Z5423 u109 109),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z6244,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z7114 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4828,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u75 Z1384 75),(R Z5591 u36 36),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6424,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3522,(R (R Z7527 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5197 u26 26) u90 90),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1634,(R Z5737 u127 127),Z1634,Z1634⟩,⟨(R u116 Z2640 116),Z6620,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3738⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5329 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z6018,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4256 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R (R (R Z5353 u26 26) u36 36) u90 90),Z976,Z976⟩,⟨(R Z1919 u109 109),(R Z6064 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),(R Z6942 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4627 u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1174 71),(R Z5472 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z6312 u28 28),Z2151,Z2151⟩,⟨Z3341,Z7294,Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5641,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6492,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3608,(R Z7691 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z758,(R Z5231 u117 117),Z758,Z758⟩,⟨(R u1 Z1678 1),Z5838,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6715,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1949,Z6110,Z1949,Z1949⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4732 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5516,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6356,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3390,Z7364,Z3390,Z3390⟩⟩,⟨⟨(R u75 Z573 75),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1554,(R Z5670 u36 36),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6538 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7765 u28 28) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z808 u78 78),(R Z5267 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1738 u36 36),Z5930,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u62 Z2781 62),Z6770,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3837⟩⟩,⟨⟨⟨Z87,(R Z4408 u117 117),Z87,Z87⟩,⟨Z1110,(R (R Z5401 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1986 7),Z6144,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7084,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4794 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5559 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6390,Z2313,Z2313⟩,⟨Z3472,(R Z7464 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z5146 u84 84),Z615,Z615⟩,⟨Z1600,Z5712,Z1600,Z1600⟩,⟨Z2596,(R Z6584 u104 104),Z2596,Z2596⟩,Z3696⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5315 u26 26) u36 36) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5986,Z1760,Z1760⟩,⟨(R Z2849 u56 56),(R (R Z6844 u28 28) u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4516,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5435 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6256 u28 28),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3229,(R Z7131 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z421 65),(R Z4839 u36 36),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,Z5603,Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R Z6434 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,Z7554,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5202 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5746 u127 127),Z1640,Z1640⟩,⟨(R u116 Z2645 116),(R Z6636 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3754⟩,⟨⟨Z924,(R (R Z5334 u26 26) u90 90),Z924,Z924⟩,⟨(R u116 Z1847 116),Z6030,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4264 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R (R (R Z5358 u26 26) u36 36) u90 90),Z1030,Z1030⟩,⟨(R (R Z1923 u109 109) u117 117),Z6074,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4647 u109 109) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1187,(R (R Z5487 u109 109) u127 127),Z1187,Z1187⟩,⟨Z2171,Z6324,Z2171,Z2171⟩,⟨Z3355,Z7300,Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z5065 u84 84) u109 109),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1487,(R Z5652 u127 127),Z1487,Z1487⟩,⟨Z2463,Z6500,Z2463,Z2463⟩,⟨Z3614,(R (R Z7736 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u14 Z774 14),(R Z5247 u36 36),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1695 65),(R Z5856 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2726,Z6720,Z2726,Z2726⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨(R u121 Z3059 121),Z7059,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4771,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R Z5524 u36 36) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z6364 u28 28),Z2255,Z2255⟩,⟨Z3445,(R Z7401 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u75 Z578 75),(R (R Z5094 u84 84) u109 109),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1566,(R (R Z5685 u36 36) u109 109),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7820,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R Z5287 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5956,Z1744,Z1744⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6783 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4439 u109 109),Z141,Z141⟩,⟨Z1116,(R (R Z5406 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6154 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7088,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4801 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R (R Z5565 u109 109) u127 127),Z1369,Z1369⟩,⟨Z2320,Z6402,Z2320,Z2320⟩,⟨Z3498,(R Z7497 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5172 u84 84),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1604 u127 127),(R Z5727 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,Z3713⟩,⟨⟨Z883,(R (R Z5320 u26 26) u90 90),Z883,Z883⟩,⟨Z1764,Z5994,Z1764,Z1764⟩,⟨(R (R Z2877 u117 117) u127 127),Z6887,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5443 u36 36),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R Z3233 u64 64),(R Z7136 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4848 u36 36) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5610,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3550,(R Z7584 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R (R Z5767 u109 109) u127 127),Z1649,Z1649⟩,⟨(R u116 Z2649 116),(R Z6656 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3760⟩,⟨⟨Z940,(R (R (R Z5339 u26 26) u90 90) u127 127),Z940,Z940⟩,⟨(R (R Z1866 u104 104) u108 108),Z6042,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2950 121),Z6921,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4196,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5345 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6928 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4560 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5453 u36 36) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6294,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7148 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z464 u26 26),(R Z4864 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1458,(R Z5625 u109 109),Z1458,Z1458⟩,⟨Z2417,(R Z6456 u28 28),Z2417,Z2417⟩,⟨Z3575,(R (R Z7592 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),(R Z5221 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),(R (R Z5819 u109 109) u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2695 116),(R Z6680 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4288 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1047,Z1047⟩,⟨Z1928,(R Z6084 u104 104),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4679 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u56 56),Z5497,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2187,(R Z6334 u108 108),Z2187,Z2187⟩,⟨Z3375,Z7309,Z3375,Z3375⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R (R (R Z5076 u26 26) u36 36) u84 84) u90 90),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1498,(R Z5658 u36 36),Z1498,Z1498⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6518 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3620,(R Z7748 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z801,(R (R Z5257 u36 36) u127 127),Z801,Z801⟩,⟨(R u65 Z1704 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,Z6737,Z2740,Z2740⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1089,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1089,Z1089⟩,⟨(R Z1973 u104 104),Z6128,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7069,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4786 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5534 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u36 36),Z6376,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3452,(R Z7444 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z589,(R (R Z5111 u84 84) u117 117),Z589,Z589⟩,⟨Z1579,(R Z5700 u36 36),Z1579,Z1579⟩,⟨Z2579,(R Z6558 u28 28),Z2579,Z2579⟩,Z3675⟩,⟨⟨(R u65 Z843 65),(R Z5299 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5970,Z1752,Z1752⟩,⟨(R u126 Z2818 126),(R Z6808 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4468 u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1125,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),Z7094,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4812 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u75 Z1377 75),(R (R Z5583 u117 117) u127 127),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6412 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3517,(R Z7523 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5193 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5733,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z6610 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5326 u26 26) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6010 u104 104),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2936 57),Z6892,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4240 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u67 67),(R (R Z5350 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R u121 Z2959 121),Z6937,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z285,(R Z4587 u127 127),Z285,Z285⟩,⟨(R u71 Z1169 71),Z5462,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6304,Z2140,Z2140⟩,⟨Z3328,(R (R Z7163 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z488 u78 78),(R Z4885 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5634 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u43 43),(R Z6476 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3593,(R Z7633 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5225,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u1 Z1672 1),(R (R Z5831 u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6700 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨Z35,(R (R Z4307 u26 26) u90 90),Z35,Z35⟩,⟨Z1054,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨Z1936,Z6098,Z1936,Z1936⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R Z5508 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6350,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3385,Z7334,Z3385,Z3385⟩⟩,⟨⟨Z561,(R (R (R Z5082 u26 26) u84 84) u90 90),Z561,Z561⟩,⟨(R u126 Z1541 126),(R Z5665 u36 36),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6532,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3641,(R (R Z7755 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z805 u78 78),Z5262,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1729,Z5910,Z1729,Z1729⟩,⟨Z2772,Z6765,Z2772,Z2772⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5397 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7078 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4791 u26 26) u90 90) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z5544,Z1352,Z1352⟩,⟨Z2306,(R Z6384 u104 104),Z2306,Z2306⟩,⟨Z3458,(R (R Z7448 u28 28) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5131 u36 36) u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1584,(R (R Z5707 u36 36) u127 127),Z1584,Z1584⟩,⟨(R Z2586 u52 52),Z6572,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R (R Z5309 u117 117) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5978,Z1757,Z1757⟩,⟨Z2840,(R Z6835 u108 108),Z2840,Z2840⟩,Z3874⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4488 u36 36),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1129,(R Z5427 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z6248,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z7118 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4834 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u75 Z1386 75),(R Z5596 u36 36),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u62 Z2365 62),Z6428,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3524,(R Z7528 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5198 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1635,(R Z5739 u117 117),Z1635,Z1635⟩,⟨(R u116 Z2642 116),Z6628,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3739⟩,⟨⟨(R Z915 u90 90),(R (R Z5330 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1796 107),Z6020,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2941 57),(R Z6896 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4259 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R (R (R Z5355 u26 26) u36 36) u90 90) u109 109),Z982,Z982⟩,⟨(R Z1920 u117 117),Z6068,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6949 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4632 u109 109),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5481 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6316,Z2157,Z2157⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5058 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1475,(R Z5646 u127 127),Z1475,Z1475⟩,⟨Z2454,(R Z6494 u28 28),Z2454,Z2454⟩,⟨Z3609,(R Z7696 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u14 Z761 14),(R Z5234 u127 127),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6716,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),(R (R Z5375 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1955,Z6112,Z1955,Z1955⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7055,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4751 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R Z5517 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6358,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3413,(R Z7366 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u75 Z574 75),(R Z5088 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1555,(R (R Z5671 u36 36) u127 127),Z1555,Z1555⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7809 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z810 u78 78),Z5270,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1739,(R Z5934 u104 104),Z1739,Z1739⟩,⟨(R u62 Z2789 62),Z6779,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4420 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z6146,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5561 u109 109),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2316,Z6392,Z2316,Z2316⟩,⟨Z3475,Z7465,Z3475,Z3475⟩⟩,⟨⟨Z625,(R (R Z5156 u84 84) u127 127),Z625,Z625⟩,⟨(R Z1601 u127 127),(R Z5713 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2599 116),(R Z6586 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3707⟩,⟨⟨Z859,(R (R Z5316 u26 26) u90 90),Z859,Z859⟩,⟨Z1761,Z5988,Z1761,Z1761⟩,⟨(R Z2850 u56 56),(R Z6847 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨Z194,(R Z4523 u109 109),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5438,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),Z6260,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3230,(R (R Z7132 u28 28) u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z422 65),(R Z4842 u36 36),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,(R Z5604 u117 117),Z1430,Z1430⟩,⟨(R u126 Z2388 126),(R Z6436 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7558 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5203 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5748 u117 117),Z1643,Z1643⟩,⟨(R u116 Z2646 116),Z6644,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3756⟩,⟨⟨Z926,(R (R Z5335 u26 26) u90 90),Z926,Z926⟩,⟨Z1848,Z6032,Z1848,Z1848⟩,⟨(R u57 Z2947 57),Z6918,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4272 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R (R (R (R Z5359 u26 26) u36 36) u90 90) u117 117),Z1032,Z1032⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6978 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4648 u109 109) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5488,Z1193,Z1193⟩,⟨Z2180,Z6326,Z2180,Z2180⟩,⟨Z3357,(R Z7302 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5071 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1490,(R Z5653 u36 36),Z1490,Z1490⟩,⟨Z2472,Z6508,Z2472,Z2472⟩,⟨Z3615,(R (R Z7737 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z777,(R Z5248 u36 36),Z777,Z777⟩,⟨(R u65 Z1698 65),(R Z5858 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2729,Z6732,Z2729,Z2729⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5380 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1968,Z6120,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7063 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4772 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1256 u26 26),(R Z5525 u36 36),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2258,Z6366,Z2258,Z2258⟩,⟨Z3446,(R Z7407 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u75 Z580 75),(R Z5095 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1568,(R (R (R Z5686 u36 36) u109 109) u127 127),Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7822,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5288 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5958,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6796 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3860⟩⟩,⟨⟨⟨Z153,(R Z4440 u109 109),Z153,Z153⟩,⟨Z1119,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z6156 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),Z7089,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4802,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u75 Z1370 75),(R Z5571 u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3501,(R Z7508 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z651 u109 109),(R Z5173 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1605 u127 127),(R (R Z5728 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2626,Z6600,Z2626,Z2626⟩,Z3715⟩,⟨⟨(R Z885 u26 26),(R (R Z5321 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6888,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5444 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6276 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),Z7139,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5611,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2403,Z6448,Z2403,Z2403⟩,⟨Z3551,(R Z7588 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z725 7),Z5208,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u128 128),(R Z5773 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2658,Z6664,Z2658,Z2658⟩,Z3762⟩,⟨⟨Z942,(R (R (R Z5340 u26 26) u36 36) u90 90),Z942,Z942⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6922 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4212,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5346 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1893,Z6054,Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6932,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4564,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5456 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6296,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,(R Z7154 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z470,(R Z4867 u127 127),Z470,Z470⟩,⟨Z1459,(R Z5627 u109 109),Z1459,Z1459⟩,⟨(R Z2423 u43 43),Z6460,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3579,(R (R Z7593 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5222,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1659,(R (R Z5822 u109 109) u127 127),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4291 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5366 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1931,(R Z6086 u108 108),Z1931,Z1931⟩,⟨Z3018,(R Z6995 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z4691 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1208 u56 56),(R Z5498 u127 127),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2188 u108 108),Z6338,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3380,(R Z7310 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z546,(R (R (R Z5078 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨Z1499,(R (R Z5659 u36 36) u117 117),Z1499,Z1499⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6520 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3632,(R (R Z7749 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z802,Z5258,Z802,Z802⟩,⟨Z1706,Z5878,Z1706,Z1706⟩,⟨Z2741,(R Z6738 u28 28),Z2741,Z2741⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4391 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1092,Z1092⟩,⟨(R Z1974 u104 104),(R Z6130 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7072 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4787 u26 26) u36 36) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2297,Z6378,Z2297,Z2297⟩,⟨Z3454,(R Z7445 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5114 u84 84) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1580,(R (R Z5701 u36 36) u127 127),Z1580,Z1580⟩,⟨(R Z2581 u52 52),(R Z6560 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3677⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5972,Z1753,Z1753⟩,⟨Z2825,(R Z6814 u108 108),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4472 u36 36),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1126,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6238,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z7096,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4826 u36 36),Z387,Z387⟩,⟨(R u75 Z1379 75),(R Z5586 u127 127),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u62 Z2360 62),Z6414,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,(R Z7524 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5195 u26 26) u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5734 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6612 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z6012 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4252 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R (R (R Z5351 u26 26) u90 90) u127 127),Z971,Z971⟩,⟨Z1898,Z6060,Z1898,Z1898⟩,⟨(R u121 Z2960 121),Z6939,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,(R Z4588 u127 127),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5465 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2147,Z6308,Z2147,Z2147⟩,⟨Z3333,(R Z7164 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4887,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5636,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2432 107),(R Z6480 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3595,(R Z7639 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5227 u109 109),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u1 Z1674 1),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6708,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5371 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1937,Z6100,Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z7005 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4719 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5513 u109 109),Z1222,Z1222⟩,⟨(R u107 Z2232 107),Z6352,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3386,(R Z7353 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z564,Z564⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5667 u36 36),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3642,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z806 u78 78),(R Z5264 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1734 u36 36),Z5918,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u62 Z2777 62),Z6766,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4405 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5398 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7079,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4792 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,Z5545,Z1359,Z1359⟩,⟨Z2308,(R Z6386 u108 108),Z2308,Z2308⟩,⟨Z3469,(R (R Z7449 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5136 u36 36) u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1585,(R Z5709 u109 109),Z1585,Z1585⟩,⟨(R u116 Z2589 116),Z6576,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3692⟩,⟨⟨(R u65 Z853 65),(R (R Z5313 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5980,Z1758,Z1758⟩,⟨Z2843,(R Z6839 u28 28),Z2843,Z2843⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4500 u36 36) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),Z6252,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7124 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4836,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1389,Z5598,Z1389,Z1389⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6430 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3525,(R Z7547 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1637,Z5741,Z1637,Z1637⟩,⟨(R u116 Z2643 116),Z6632,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3741⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z6026,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2942 57),(R Z6897 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4004 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4260 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5356 u26 26) u36 36) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6070,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),Z6951,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,(R (R Z4635 u109 109) u117 117),Z296,Z296⟩,⟨Z1182,(R Z5482 u109 109),Z1182,Z1182⟩,⟨Z2159,Z6318,Z2159,Z2159⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z522 75),(R Z5059 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1484,(R Z5648 u117 117),Z1484,Z1484⟩,⟨Z2459,(R Z6496 u28 28),Z2459,Z2459⟩,⟨Z3610,(R Z7733 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u14 Z770 14),Z5236,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1692 65),Z5845,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z6717,Z2722,Z2722⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R (R Z5376 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z7056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5519,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6360,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3434,Z7398,Z3434,Z3434⟩⟩,⟨⟨(R u75 Z575 75),(R Z5089 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1557,(R (R Z5681 u36 36) u109 109),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7812 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z811,(R Z5273 u117 117),Z811,Z811⟩,⟨Z1740,Z5942,Z1740,Z1740⟩,⟨(R u62 Z2790 62),Z6780,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4421 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R Z5403 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6150 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),Z7086,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4797 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5562 u109 109) u117 117),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2318,Z6398,Z2318,Z2318⟩,⟨Z3489,Z7487,Z3489,Z3489⟩⟩,⟨⟨Z637,(R (R (R Z5168 u84 84) u109 109) u117 117),Z637,Z637⟩,⟨(R Z1602 u127 127),(R Z5716 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2602 116),(R Z6588 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3708⟩,⟨⟨Z864,(R (R Z5317 u26 26) u90 90),Z864,Z864⟩,⟨Z1762,(R Z5990 u28 28),Z1762,Z1762⟩,⟨(R u120 Z2857 120),Z6885,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5439 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6264,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3231,(R (R Z7133 u28 28) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4845 u36 36) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1439,Z5606,Z1439,Z1439⟩,⟨(R u126 Z2391 126),Z6438,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R Z7568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R (R Z5749 u117 117) u127 127),Z1644,Z1644⟩,⟨(R u116 Z2647 116),Z6652,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3757⟩,⟨⟨Z935,(R (R (R Z5336 u26 26) u90 90) u117 117),Z935,Z935⟩,⟨(R u116 Z1854 116),Z6038,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2948 57),Z6919,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4276 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R (R Z5361 u26 26) u36 36) u90 90),Z1038,Z1038⟩,⟨Z1925,Z6078,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6988 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,Z5489,Z1203,Z1203⟩,⟨(R Z2183 u108 108),Z6328,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R Z7303 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z5072 u84 84) u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1495,(R (R Z5655 u36 36) u109 109),Z1495,Z1495⟩,⟨(R Z2477 u64 64),Z6512,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3616,(R Z7740 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z783,(R Z5252 u36 36),Z783,Z783⟩,⟨(R u65 Z1700 65),(R (R Z5859 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2732,Z6733,Z2732,Z2732⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1080,Z1080⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨Z3071,(R Z7064 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4773,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R Z5527 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z6368,Z2261,Z2261⟩,⟨Z3447,Z7408,Z3447,Z3447⟩⟩,⟨⟨Z583,(R (R Z5101 u84 84) u127 127),Z583,Z583⟩,⟨Z1572,(R Z5691 u36 36),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R Z7834 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),Z5292,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6799,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4441,Z158,Z158⟩,⟨Z1121,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),(R Z7090 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4803,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,Z5575,Z1372,Z1372⟩,⟨(R u62 Z2351 62),Z6406,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z653 14),(R Z5176 u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1606,(R Z5730 u109 109),Z1606,Z1606⟩,⟨Z2631,Z6604,Z2631,Z2631⟩,Z3725⟩,⟨⟨(R Z889 u26 26),(R (R Z5322 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6000,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6889,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5447 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6280 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7141 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4851 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1445 u84 84),Z5612,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,⟨Z3559,(R Z7589 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u71 Z733 71),Z5211,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u128 128),(R Z5778 u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩,Z3763⟩,⟨⟨Z943,(R (R Z5341 u26 26) u90 90),Z943,Z943⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,⟨(R u121 Z2952 121),Z6923,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5347 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z6056,Z1894,Z1894⟩,⟨(R u121 Z2957 121),Z6933,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4567,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1165 71),Z5457,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6298,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R Z7158 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z481,(R (R Z4882 u109 109) u127 127),Z481,Z481⟩,⟨Z1461,(R Z5630 u109 109),Z1461,Z1461⟩,⟨Z2425,Z6468,Z2425,Z2425⟩,⟨Z3589,(R Z7594 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),(R Z5223 u36 36),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5826 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6690 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4295 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1050,(R (R Z5367 u26 26) u90 90),Z1050,Z1050⟩,⟨Z1933,Z6090,Z1933,Z1933⟩,⟨(R u57 Z3019 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4704,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5502 u127 127),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z6340,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z557,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z557,Z557⟩,⟨(R u126 Z1530 126),(R Z5661 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6522,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3633,(R (R Z7750 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z803,(R Z5260 u109 109),Z803,Z803⟩,⟨Z1712,Z5890,Z1712,Z1712⟩,⟨Z2744,(R Z6744 u108 108),Z2744,Z2744⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1975,(R Z6132 u28 28),Z1975,Z1975⟩,⟨(R (R Z3120 u108 108) u128 128),Z7073,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4788 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5538 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2299,Z6380,Z2299,Z2299⟩,⟨Z3455,(R Z7446 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z599,(R (R Z5126 u84 84) u127 127),Z599,Z599⟩,⟨Z1581,(R (R Z5703 u36 36) u117 117),Z1581,Z1581⟩,⟨(R Z2582 u52 52),(R Z6566 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3689⟩,⟨⟨(R u65 Z847 65),(R Z5302 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨Z2836,(R Z6819 u28 28),Z2836,Z2836⟩,Z3868⟩⟩,⟨⟨⟨Z185,(R Z4485 u36 36),Z185,Z185⟩,⟨Z1127,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6240,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),(R Z7097 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u75 Z1381 75),(R Z5588 u36 36),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u62 Z2362 62),Z6416,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7525 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R (R Z5196 u26 26) u36 36) u90 90),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z6614 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5328 u26 26) u36 36) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1792,(R Z6014 u108 108),Z1792,Z1792⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4255 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R (R (R Z5352 u26 26) u36 36) u90 90),Z973,Z973⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6062 u28 28),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6941 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4624 u109 109),Z292,Z292⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,(R Z6310 u28 28),Z2149,Z2149⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨(R Z490 u90 90),(R Z4888 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1471 u30 30),(R Z5637 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2434 107),Z6484,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3596,(R (R Z7648 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),Z5228,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1677 1),(R (R Z5837 u109 109) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2706 116),Z6713,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4309 u26 26) u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5372 u26 26) u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1943,Z6108,Z1943,Z1943⟩,⟨(R u57 Z3031 57),(R Z7017 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4720 u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),Z5514,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6354,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3388,(R (R Z7358 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1553,(R (R Z5668 u36 36) u117 117),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6536 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7763 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z807 u78 78),Z5266,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1735 u36 36),Z5926,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2780 62),Z6768,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4407 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z6140,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7082,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4793 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5550 u127 127),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2310,(R Z6388 u108 108),Z2310,Z2310⟩,⟨Z3471,(R Z7463 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5137 u36 36) u84 84) u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1590,Z5711,Z1590,Z1590⟩,⟨(R u116 Z2590 116),Z6580,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3694⟩,⟨⟨(R u65 Z854 65),(R (R Z5314 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z5984,Z1759,Z1759⟩,⟨(R Z2848 u56 56),(R Z6842 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4512 u36 36) u127 127),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5430 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),(R Z6254 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3228,(R Z7128 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z418 65),(R Z4837 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1426,Z5601,Z1426,Z1426⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6432 u104 104),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3531,Z7549,Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z5201 u26 26) u90 90),Z705,Z705⟩,⟨Z1638,(R Z5742 u127 127),Z1638,Z1638⟩,⟨(R u116 Z2644 116),(R Z6634 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3750⟩,⟨⟨Z922,(R (R Z5333 u26 26) u90 90),Z922,Z922⟩,⟨(R Z1814 u67 67),Z6028,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4263 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z5357 u26 26) u36 36) u90 90),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),Z6072,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2965,(R Z6955 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4636 u109 109) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1183,(R Z5486 u109 109),Z1183,Z1183⟩,⟨Z2161,Z6320,Z2161,Z2161⟩,⟨Z3353,Z7298,Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5060 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1485,(R (R Z5649 u117 117) u127 127),Z1485,Z1485⟩,⟨Z2461,Z6498,Z2461,Z2461⟩,⟨Z3613,(R Z7735 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z771 14),(R Z5243 u117 117),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1694 65),(R Z5846 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2723,Z6718,Z2723,Z2723⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5377 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1959,Z6116,Z1959,Z1959⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4768 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5520 u127 127),Z1235,Z1235⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3443,Z7400,Z3443,Z3443⟩⟩,⟨⟨(R u75 Z577 75),(R Z5092 u84 84),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1560,(R (R (R Z5683 u36 36) u109 109) u117 117),Z1560,Z1560⟩,⟨(R u121 Z2541 121),(R Z6546 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7818 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5285 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5950,Z1743,Z1743⟩,⟨(R u62 Z2792 62),Z6782,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6152 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),Z7087,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1367 u11 11),(R Z5564 u109 109),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2319,Z6400,Z2319,Z2319⟩,⟨Z3491,(R Z7491 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1603 u127 127),(R Z5725 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2611,Z6590,Z2611,Z2611⟩,Z3710⟩,⟨⟨Z877,(R (R (R Z5319 u26 26) u90 90) u109 109),Z877,Z877⟩,⟨Z1763,(R Z5992 u28 28),Z1763,Z1763⟩,⟨(R u120 Z2858 120),Z6886,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4528,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5441,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6268,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R Z3232 u64 64),(R Z7134 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4847 u36 36),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5609 u109 109),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6440,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5206 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,(R Z5752 u127 127),Z1646,Z1646⟩,⟨(R u116 Z2648 116),(R Z6654 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3759⟩,⟨⟨Z938,(R (R Z5338 u26 26) u90 90),Z938,Z938⟩,⟨(R u116 Z1860 116),Z6040,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2949 121),Z6920,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R (R (R Z5362 u26 26) u36 36) u90 90) u127 127),Z1044,Z1044⟩,⟨Z1926,Z6080,Z1926,Z1926⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4659 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),Z5492,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2185 u108 108),(R Z6330 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,Z7307,Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1496,(R Z5656 u36 36),Z1496,Z1496⟩,⟨(R Z2478 u64 64),(R Z6514 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3618,(R Z7742 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z791,(R (R Z5254 u36 36) u117 117),Z791,Z791⟩,⟨(R u65 Z1701 65),(R Z5862 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6734,Z2735,Z2735⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1082,Z1082⟩,⟨(R Z1971 u104 104),Z6124,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7065,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4784 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5528 u36 36) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6370,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3449,Z7412,Z3449,Z3449⟩⟩,⟨⟨Z584,(R Z5102 u84 84),Z584,Z584⟩,⟨Z1574,(R (R Z5692 u36 36) u127 127),Z1574,Z1574⟩,⟨(R Z2556 u117 117),(R (R Z6554 u28 28) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3670⟩,⟨⟨(R u1 Z830 1),(R Z5294 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1750,Z5966,Z1750,Z1750⟩,⟨(R u126 Z2815 126),(R Z6802 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩,⟨⟨⟨Z162,(R Z4455 u117 117),Z162,Z162⟩,⟨Z1123,(R (R Z5410 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1997 7),Z6160,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R Z7091 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4805 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u75 Z1373 75),(R Z5577 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u62 Z2354 62),Z6408,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3506,(R Z7518 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5186 u84 84) u127 127),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1614,(R (R Z5731 u109 109) u127 127),Z1614,Z1614⟩,⟨Z2632,Z6606,Z2632,Z2632⟩,Z3727⟩,⟨⟨Z897,(R (R (R Z5323 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨(R Z1788 u36 36),Z6004,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6890,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4545,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5448 u36 36),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6284,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5613 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2405,Z6452,Z2405,Z2405⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5216,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1656 u128 128),(R Z5782 u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6674 u104 104) u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3764⟩,⟨⟨Z958,(R (R Z5342 u26 26) u90 90),Z958,Z958⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36655 ok36655)
