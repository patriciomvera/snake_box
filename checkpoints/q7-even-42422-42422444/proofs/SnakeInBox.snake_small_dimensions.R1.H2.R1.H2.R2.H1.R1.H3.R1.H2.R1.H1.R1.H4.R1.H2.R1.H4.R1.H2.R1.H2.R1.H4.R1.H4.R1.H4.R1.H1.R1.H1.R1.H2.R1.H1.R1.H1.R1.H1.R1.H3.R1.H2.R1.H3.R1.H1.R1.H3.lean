import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31083 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 774704906874748956) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1026938370838528086) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176132714901618730) (lf 6494001592850987663380) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 112711552966797) (lf 1026926277485690944) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 918834387595395126) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 101165002031112) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 118753162035222) (lf 958565) (lf 958565))) (node (node (lf 5972877333) (lf 1138794) (lf 5972877333) (lf 5972877333)) (node (lf 11732417495893667069982) (lf 123152416636986) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120901717) (lf 999890383049900040) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 108863999754276) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 963880279473832008) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 8191020978444014092300) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424597) (lf 891820490707484740) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 85771235967004) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 963864886311043116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 126459138850916) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1071938082557263892) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 954875280517398604) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 8855446061760190873654) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 107756703105032) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307144792) (lf 792721498568949792) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10404098780955983101962) (lf 8486276978811053899804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389105) (lf 109964048269376) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967005339) (lf 999895880608120840) (lf 14967005339) (lf 14967005339)) (node (lf 3195179) (lf 7010528451209908797478) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 8855464061865049227292) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 954875279242330188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806307) (lf 828750301761896460) (lf 6778806307) (lf 6778806307)) (node (lf 3375461) (lf 891817185193279550) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 1035922481355735084) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 11543593004) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 8255045640) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 12348325910) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715085) (lf 116557561544788) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 918839882200645690) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 747685501624123400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 8781442900588476366880) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 900805692213379100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 1843421) (lf 909834881834975240) (lf 1843421) (lf 1843421)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 8855256905078282829868) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 126457528238156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757741859012) (lf 909828289194442764) (lf 129757741859012) (lf 129757741859012)) (lf 3342703))) (node (node (node (lf 614411) (lf 1035927978913873974) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 76968229961736) (lf 53331750363153) (lf 53331750363153)) (node (lf 974947) (lf 107764488110102) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1080987064931844192) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 112157300195386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 104457765683208) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 999887084515360800) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 8412580074508629049372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530236715075) (lf 1080969471739166784) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321423) (lf 1071975465952673800) (lf 15101321423) (lf 15101321423)) (node (lf 3490121) (lf 882806693846089776) (lf 3490121) (lf 3490121))) (node (node (lf 819750800901554310) (lf 7822284272944942678060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1008922872817385556) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 999880487445118996) (lf 127008828350631) (lf 127008828350631)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 85771235573788) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 918828890037256236) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 117655798104150) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 828755799856988180) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980976582794) (lf 12885426187) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 8412670160794827784246) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 909808493555515400) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214764553) (lf 1106040) (lf 2214764553) (lf 2214764553)) (node (lf 864796144030826654) (lf 1080989262411497530) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120901705) (lf 882798990016725000) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 130854232637476) (lf 3391773) (lf 3391773))) (node (node (lf 4362346527) (lf 8855392004271011168284) (lf 4362346527) (lf 4362346527)) (node (lf 125908377215173) (lf 1026930673317609544) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 747674506507763724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359063) (lf 999906881764573252) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 1008900881645305900) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 131956697071716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929895) (lf 87963346403350) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 1035940073541779532) (lf 1695919) (lf 1695919)) (node (lf 1507506) (lf 8855464076158700388406) (lf 1507506) (lf 1507506)) (node (lf 121510330671253) (lf 118753161560072) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 999887084515000352) (lf 1007709) (lf 1007709))) (node (node (lf 10671579283) (lf 94568469331996) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 8412634137495366893632) (lf 141300197744801) (lf 141300197744801)) (node (lf 122060556353690) (lf 108863999754248) (lf 122060556353690) (lf 122060556353690)) (node (lf 3391789) (lf 8781415882289246978086) (lf 3391789) (lf 3391789))) (node (node (lf 1008894837821505680) (lf 10469851164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 117661435084876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 765688905285795852) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 972885277557784644) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 864791188308705334) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 118755510910998) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171728) (lf 792724797103849494) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1204243) (lf 14227767307) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1026926274868150330) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 855771894291628040) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 101165807829024) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 1008892084880883740) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 117660629778496) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 1071964470836232200) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 891803991053746214) (lf 3440961) (lf 3440961))) (node (node (lf 1017911383730471075) (lf 900814488306401324) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 48933166964805) (lf 1080976068808933452) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 7453340366678639755276) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023))) (node (node (node (lf 1663115) (lf 12214919222) (lf 1663115) (lf 1663115)) (node (lf 62126769446959) (lf 8855301946572114755638) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 101164465094664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 122058139484182) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 1080989263955099748) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 1008922871206674490) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 5369004040) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 891803990382395428) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 864776898415689756) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 7896125307828606435400) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 5903624713299868942348) (lf 14967038159) (lf 14967038159)) (node (lf 3342667) (lf 7969849220534656024624) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 8486367059599694495788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 1026937271326900308) (lf 118760746303684) (lf 118760746303684)) (node (lf 15504023753) (lf 6272613642368306118676) (lf 15504023753) (lf 15504023753)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 125359358771296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 101165002522644) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 1071938082556772360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 792718200034066458) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056276323024916) (lf 774704901707366428) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 15435874362) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622493385) (lf 1071950177184858120) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359011) (lf 972885277557686308) (lf 3359011) (lf 3359011))) (node (node (lf 53330676293661) (lf 963856089278496796) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 13422641224) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 882782497342144524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277151) (lf 111063023091786) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 1026915280154820652) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465227) (lf 131956831289446) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 855771894291628054) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 13690830855) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 84664811470856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 761917) (lf 7305658338692754096160) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 112163071557696) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 130854232637448) (lf 1810525) (lf 1810525)) (node (lf 3359031) (lf 7969786164642314584102) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 819749694074175532) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1008918474770874444) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (node (lf 3424615) (lf 972886377069412422) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 864791193341919286) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1008906378532044854) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 1071953476190060592) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107185) (lf 999890383049900054) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570224147) (lf 1035945571099918422) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974287311014) (lf 12885426234) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122609976631495) (lf 87966299193352) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1080949679992553500) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 8855446067257749012544) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 999907975236206600) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 7305703380186586021930) (lf 3195205) (lf 3195205))) (node (node (lf 6778298373) (lf 1026915279751823404) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964745) (lf 8486466160781729382484) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 720657306387398676) (lf 15504007367) (lf 15504007367)) (lf 3506547))) (node (node (node (lf 81000833945388945089052676) (lf 131950724382778) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 8265042165009354391606) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 76971182751752) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 891820483057057814) (lf 2023651) (lf 2023651))) (node (node (lf 3691175955) (lf 15301959780) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 116556286296122) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 765703198936973320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 855777391849848868) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 900805695434719260) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 7896161336625625464904) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 6493920523659648335884) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 891809488611885104) (lf 3178833) (lf 3178833))) (node (node (lf 3288637449) (lf 105564659515436) (lf 3288637449) (lf 3288637449)) (node (lf 99740291179273090748661770) (lf 1080980466318524500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108011748) (lf 7305631310497920057364) (lf 16108011748) (lf 16108011748)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871749) (lf 15033253984) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 891794095449096212) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302667) (lf 109960223457352) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 963870383869182006) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 91262015422472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805122822326) (lf 8191210137324945391642) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 7822320312737077985344) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123159866687688) (lf 891809487940616200) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375401) (lf 118753162035236) (lf 3375401) (lf 3375401))) (node (node (lf 106113677910173) (lf 1008892085552283676) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 8265096220299510841420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 130854232637520) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 954857688062918700) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 1035922480349102124) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 16107110512) (lf 5302214727) (lf 5302214727)) (node (lf 131957436235982) (lf 999887084514967574) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957257) (lf 963886877550231636) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1080963974181027894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 882790193923571720) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 8781415878990712094752) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477269) (lf 8855256896282189807644) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231053472) (lf 8486457142587358347328) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241820749) (lf 972881979022753800) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 909828290939273254) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 7896026213243641315372) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 1026932873280389196) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382180388) (lf 7969759128750899150860) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3441003))) (node (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 100063611666486) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 666609712007053320) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177905) (lf 101166881308694) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399019) (lf 13422362682) (lf 34638710399019) (lf 34638710399019)) (node (lf 1108007568621101266) (lf 91262015537160) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3547567) (lf 891800692518862880) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 7527136358968959959068) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 8855464081656258527296) (lf 14161633475) (lf 14161633475)) (node (lf 1576312652513787934) (lf 118753162035208) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227975) (lf 8781505956480817807402) (lf 3227975) (lf 3227975))) (node (node (lf 6912663591) (lf 94566053527596) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852041) (lf 8412724220483030745172) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 101165002047508) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 954868683447631936) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 7822338321638029361206) (lf 7583703057) (lf 7583703057)) (node (lf 12470386349580669698066) (lf 720657306387382280) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 1859763) (lf 108857020432406) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 131950455947370) (lf 5838921751) (lf 5838921751)) (node (lf 35738356211743) (lf 117655797940282) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769429) (lf 891803990382395400) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 855780690384781348) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 8412634117704157593628) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 954873080219074632) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600517712) (lf 7305577262904345001996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342673) (lf 8781623053369664536624) (lf 3342673) (lf 3342673))) (node (node (lf 162730942431240) (lf 900814490588217388) (lf 162730942431240) (lf 162730942431240)) (node (lf 13893198019) (lf 131955623329876) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 747678904554389524) (lf 61030076604459) (lf 61030076604459)) (lf 117656804573195))))) (node (node (node (node (node (lf 286731) (lf 819740903148535836) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 125358687682646) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 828753600833699860) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 1080969473014235200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 112162400469046) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761491) (lf 855765297221763080) (lf 1761491) (lf 1761491)) (node (lf 958549) (lf 122052099571734) (lf 958549) (lf 958549))) (node (node (lf 2214780937) (lf 131950456012912) (lf 2214780937) (lf 2214780937)) (node (lf 11732412989545260630046) (lf 1080987063388209210) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769417) (lf 1071947978161569800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 12348686372) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 117661166649416) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345490649) (lf 8781316788803793485836) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473749) (lf 909834889216999492) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 1080949681536499740) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 117659287601196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472097464516) (lf 1080989262411546724) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 720660604922314774) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 963882479503720524) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1008906380142968886) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 108856348950536) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007723) (lf 101165807468576) (lf 1007723) (lf 1007723))) (node (node (lf 10404224882845061103626) (lf 774704904928591900) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389089) (lf 7822338327135587500096) (lf 106115691389089) (lf 106115691389089)) (node (lf 14966939803) (lf 1071953475719790600) (lf 14966939803) (lf 14966939803)) (node (lf 3260715) (lf 7453250308979743342630) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 7010483400919983849484) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 891820483728162884) (lf 3391845) (lf 3391845)))) (node (node (node (lf 107762072780933) (lf 94567060553772) (lf 107762072780933) (lf 107762072780933)) (node (lf 7449468971) (lf 1080958476622889004) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 666609718516678668) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 5369004054) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 1080980468130512980) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 954868679756480570) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 765699900402040840) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303352131776) (lf 855785095008075808) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 85837127663781805736280076) (lf 918820090991296540) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5570601027) (lf 8412679173491640680512) (lf 5570601027) (lf 5570601027)) (node (lf 1810645) (lf 107757508788232) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 819749698234925100) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1080976068272013388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 101164465651724) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 1155211) (lf 100064887128118) (lf 1155211) (lf 1155211)) (node (lf 3288719405) (lf 7896071254737473241142) (lf 3288719405) (lf 3288719405)) (node (lf 62127843385361) (lf 747674506507681800) (lf 62127843385361) (lf 62127843385361)) (node (lf 974931) (lf 108863999754262) (lf 974931) (lf 974931))) (node (node (lf 5704491029) (lf 123154362990688) (lf 5704491029) (lf 5704491029)) (node (lf 94905178115550791936065562) (lf 1080976068271767610) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348821) (lf 107756703219720) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 765703198936973348) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 8486367050803601473564) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505150531) (lf 131954281152576) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321375) (lf 1071978764487606280) (lf 15101321375) (lf 15101321375)) (node (lf 3162443) (lf 891813893100847152) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 7896071249239915102252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 123159530176596) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 6125012668180596998164) (lf 135805189808295) (lf 135805189808295)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696441352220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 112161729380396) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388872717) (lf 14362165334) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 792714903646765076) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980775231620) (lf 918844284206678088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 954863183674900534) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 81369229328392) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959253) (lf 983051) (lf 5972959253) (lf 5972959253)) (node (lf 105565935550638) (lf 125352379449402) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709622509781) (lf 891806189405683720) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 972881979022753828) (lf 3440925) (lf 3440925))) (node (node (lf 6509830175) (lf 954848890963263516) (lf 6509830175) (lf 6509830175)) (node (lf 117111478853765) (lf 125357748158536) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 765688905285681164) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178845) (lf 108863999836230) (lf 3178845) (lf 3178845)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768634470540) (lf 8855446056262632734764) (lf 96768634470540) (lf 96768634470540)) (node (lf 8707854107422429315212) (lf 15301804132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 747685501624123414) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600842271574581133446) (lf 112159515033676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489300) (lf 1026920778652483638) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217476) (lf 122052099096584) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007677) (lf 6272640670563140157472) (lf 1007677) (lf 1007677))) (node (node (lf 711654513434574986) (lf 819740897981153308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288670369) (lf 918839884214009920) (lf 106115288670369) (lf 106115288670369)) (node (lf 122060556288154) (lf 12348686344) (lf 122060556288154) (lf 122060556288154)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453079196) (lf 1080949680529866780) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821732469624815622) (lf 8412724216084984234060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007363) (lf 792710503452672012) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 999906875724660804) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 11543085067) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 918834384642457654) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 765696606900404250) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662171696) (lf 101166210138134) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 14228217940) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 1035933474257109050) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110881991) (lf 882793492458504200) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 972878685319921696) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397517) (lf 1026906483658801180) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 8412724209487914467392) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 909835981346619400) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 7969885243834116915238) (lf 3522881) (lf 3522881))) (node (node (lf 6778298403) (lf 918828887084318764) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 131955086458956) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012121219110) (lf 7969885229540465754124) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506545))) (node (node (node (lf 1155085) (lf 12214951990) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 105565330604086) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461298487312) (lf 882782497342062600) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 130854232637462) (lf 811059) (lf 811059))) (node (node (lf 14295474325) (lf 1080989264223535204) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 1026937269984591930) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 118753161674760) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 91264834125860) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 105563585773596) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 8265060189303468556360) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 666609713080860684) (lf 14967038111) (lf 14967038111)) (node (lf 3391821) (lf 7305793455477668479024) (lf 3391821) (lf 3391821))) (node (node (lf 3288653861) (lf 864785693569187884) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 125358553464916) (lf 1663051) (lf 1663051)) (node (lf 16175128777) (lf 6493974571253223391252) (lf 16175128777) (lf 16175128777)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 954857686116761644) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 1035951067651424352) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 972878684514615316) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 8265105215404137693238) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400632852) (lf 84664140349448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 6272640667264605274138) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261056275651919880) (lf 7084324429206577840156) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105015575691422) (lf 868410) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008925627905638600) (lf 101166881308680) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227943) (lf 108857020432420) (lf 3227943) (lf 3227943))) (node (node (lf 4362346513) (lf 963856090218020892) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 1080973869785677896) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 909804095509020684) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 1409392645) (lf 1409392645)) (node (lf 129754184654988) (lf 8855464070661142249516) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465223) (lf 15436021862) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 891800691847462934) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957261) (lf 13691314252) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 1080963973644107830) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573102740) (lf 747682203089190920) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 14020074998952721350716) (lf 7969741125347505913888) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 51129505521691) (lf 7896026204447548293148) (lf 51129505521691) (lf 51129505521691)) (node (lf 869299194036617376) (lf 7896161332227578953792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321749) (lf 882809985133166600) (lf 6510321749) (lf 6510321749)) (node (lf 3408183) (lf 855785095410728998) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 123158993305676) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134604257418382426180) (lf 7969741114352389636108) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457383) (lf 999907975236288582) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73733) (lf 918834388602028086) (lf 73733) (lf 73733)) (node (lf 11745452199) (lf 1026920777309962294) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 104465953628222) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952559) (lf 792726996127137814) (lf 17248952559) (lf 17248952559))) (node (node (lf 5570256915) (lf 117656804737110) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220161190) (lf 954873077803057210) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 972865486348091400) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 882793493264105504) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 85769960505372) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 123158187999296) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 1071965570347876360) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 7969786166841337839658) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 1035922479140782124) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 963886875604074580) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 81366276554772) (lf 15504007335) (lf 15504007335)) (lf 3252619))) (node (node (node (lf 81000834017446539126980612) (lf 1105978) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 900819988146356278) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933443) (lf 972854491231649800) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 909834881834975254) (lf 2023635) (lf 2023635))) (node (node (lf 5838659603) (lf 126452897874022) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 14227767354) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973401673) (lf 792724797103849480) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 972870983906312228) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 109961632350236) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 8265096218100487585864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 828743704692031500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 7969885249331675054128) (lf 3211601) (lf 3211601))) (node (node (lf 162730942447652) (lf 7822320301741961707564) (lf 162730942447652) (lf 162730942447652)) (node (lf 12175328513094792527882) (lf 116556286476372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15436906696) (lf 7453205263087864905748) (lf 15436906696) (lf 15436906696)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 7969885233938512265236) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433739) (lf 13422362631) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 93461307113480) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 7305793443383040573466) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 32437673631771) (lf 7895981168451274506268) (lf 32437673631771) (lf 32437673631771)) (node (lf 1441187619047702560) (lf 7896107289032050409536) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123159866671304) (lf 909823886718533640) (lf 123159866671304) (lf 123159866671304)) (node (lf 3408169) (lf 999917870841004068) (lf 3408169) (lf 3408169))) (node (node (lf 123705863954589) (lf 8855446047466539712540) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 1071975470918910040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 963864887317676076) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 126455380754476) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 81371712356360) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235950) (lf 91262015537174) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288604689) (lf 1008922874092453972) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 131953610063926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 891797393312530440) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181802716) (lf 7305703374689027883040) (lf 17181802716) (lf 17181802716))) (node (node (lf 51129505521685) (lf 819740902141902876) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027619828400288) (lf 954868681233039424) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820701) (lf 999903577189629960) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 101166210482214) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 7896134315035445444742) (lf 125358016593996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676963) (lf 792710505600253964) (lf 15906676963) (lf 15906676963)) (lf 3457387))) (node (node (node (lf 106507) (lf 963870384875814966) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 12214288438) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 76967290437640) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952497) (lf 96762392346646) (lf 17248952497) (lf 17248952497))) (node (node (lf 12013756563) (lf 1026943869671735392) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 954875276826345530) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108004270019068102) (lf 93461307228168) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 7969885240535582031904) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 7822284264148849655836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 122052099571720) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260743) (lf 882798990822244394) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 11543199788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 8486511196778003169364) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 891794094777614356) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 963875882433953856) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 7896125297933001785398) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 81366276538376) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 972886377069330454) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 131950724382826) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 14362001466) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288981) (lf 909818389160312840) (lf 6510288981) (lf 6510288981)) (node (lf 3326231) (lf 891809487940616228) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 918820093004709916) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 116561655005256) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517664) (lf 7453151215494289850380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3342675) (lf 891817192172601406) (lf 3342675) (lf 3342675))) (node (node (lf 1400875) (lf 8855337969871575646252) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 14228062292) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 792714901499183124) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 123154362793995))))) (node (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 918828889097732140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1035945570093285462) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 7305658332095684329492) (lf 7584194667) (lf 7584194667))) (node (node (lf 7526974222789667537028) (lf 105562176946240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 7896161326730020814902) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 882786895388639240) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 1071978764487606294) (lf 2023543) (lf 2023543))) (node (node (lf 5972959255) (lf 16107233392) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372719) (lf 15033172026) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288969) (lf 792726996127137800) (lf 6510288969) (lf 6510288969)) (node (lf 3195163) (lf 118759604551716) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 8412670146501176623132) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 1008916275747618888) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025179297) (lf 693631310174011404) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490133) (lf 107764488208452) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 1080949681804935196) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 125352379498596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 855768595756695574) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433759) (lf 1008918476045942860) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 111055640641544) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007675) (lf 891800691847495712) (lf 1007675) (lf 1007675))) (node (node (lf 10671595675) (lf 8855211860285916020764) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744825) (lf 7896125303430559924288) (lf 141300197744825) (lf 141300197744825)) (node (lf 14161633435) (lf 104465953177608) (lf 14161633435) (lf 14161633435)) (node (lf 3309867) (lf 765703201487142950) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 8855401037858544992332) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 7453205258689818394636) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 7969885260326791331908) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 94567060668460) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 666609718919331852) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 118753161674774) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 116557293224020) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 963875879145439290) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 792721498568917000) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 882806692772347936) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 954848888547131420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 1810637) (lf 972885277557686280) (lf 1810637) (lf 1810637)) (node (lf 3375425) (lf 882796791798988838) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 112158239965260) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 972878683977744396) (lf 61029808136231) (lf 61029808136231)) (lf 3441009))) (node (node (node (lf 1269899) (lf 1080963975187660854) (lf 1269899) (lf 1269899)) (node (lf 4362477615) (lf 8265006136212335362102) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192721) (lf 765688905285599240) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007715) (lf 12348686358) (lf 1007715) (lf 1007715))) (node (node (lf 10537312403) (lf 15033491552) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 112158239719482) (lf 4362575931) (lf 4362575931)) (node (lf 48934106603593) (lf 108856349065224) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 101166210138148) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 864776897476165660) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 12885884992) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 666609712141336588) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 972878686393663536) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 8265006130714777223212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1026937270387376212) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 6272586620770541846548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 918820094950866972) (lf 1106053) (lf 1106053)) (node (lf 94569476931722) (lf 7896161321232462676012) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132727140365) (lf 1080981566367072342) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 855785094202769428) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 8855392018564662329398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 972858889278226440) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7010483408616565243930) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972860937) (lf 1138808) (lf 5972860937) (lf 5972860937)) (node (lf 105565935550622) (lf 15301640250) (lf 105565935550622) (lf 105565935550622)) (node (lf 119311441764553) (lf 93463857414152) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 891820483057057828) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 116558702215196) (lf 4362346525) (lf 4362346525)) (node (lf 125907571875973) (lf 1080973869248757832) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 792710503452557324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162463) (lf 972886383511928902) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 819749699241558060) (lf 872488965) (lf 872488965)) (node (lf 129754184655018) (lf 1008900882584829996) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472097415308) (lf 126451891126374) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 792721498568917014) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 1080976069815566412) (lf 1140957193) (lf 1140957193)) (node (lf 1458324) (lf 125356540198966) (lf 1458324) (lf 1458324)) (node (lf 990910679573217428) (lf 130849265860616) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 893021) (lf 6494001599448057430048) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 8855355995265201438784) (lf 141300197695665) (lf 141300197695665)) (node (lf 120960373571738) (lf 118759604551688) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522861) (lf 7305703377987562766374) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453079184) (lf 131951865233436) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768226848774) (lf 1008918473831350348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 972854491231846412) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 7969903275824812474438) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 11543863340) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 954863182198292534) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 101166881923120) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792527724592) (lf 91264834125846) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287311026) (lf 105560230330426) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653084887) (lf 891800691847462920) (lf 135804653084887) (lf 135804653084887)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682651) (lf 1035913683047759900) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 8486511185782886891584) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 108857020432392) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 972868784883367974) (lf 3547567) (lf 3547567))) (node (node (lf 3020201989) (lf 954857684640153644) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852103) (lf 13691191372) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 8781650055176219508748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091))) (node (node (node (lf 42334217805837) (lf 112159514787898) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 7822320307239519846454) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 891789696731021320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 891817184522125334) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 15301640199) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 116555346772026) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769431) (lf 122052099211272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 972868784883023908) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 8265042150715703230492) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 918844283200045128) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 6124985642184786214924) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457357) (lf 882802289357127728) (lf 3457357) (lf 3457357))) (node (node (lf 2617548809) (lf 8855301941074556616748) (lf 2617548809) (lf 2617548809)) (node (lf 58829174317131) (lf 1035944470581657684) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175112393) (lf 828750302298767380) (lf 16175112393) (lf 16175112393)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 963856091224653852) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8855392013067104190508) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 126458870415456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 999900282278887444) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880016) (lf 8412679167994082541622) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974708232082422267924) (lf 87963077885960) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 828753601236353050) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056276323024904) (lf 7379472334386467536924) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1581121) (lf 16107044922) (lf 1581121) (lf 1581121)) (node (lf 123159866687700) (lf 855780690384781320) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260711) (lf 972886377069330468) (lf 3260711) (lf 3260711))) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 131954818023496) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564909216) (lf 76971182833676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342687) (lf 118759604551760) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1026915281094344748) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 16107044970) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 87966299193366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731785) (lf 13690830859) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 100063612059702) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 765696601867108360) (lf 1761367) (lf 1761367)) (node (lf 2105581) (lf 8191102054232423186464) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 8265096213702441074752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 891817184522125320) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 882806693175001126) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 7379517379178834346028) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1026932872340865100) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426148) (lf 828755799320117260) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359083) (lf 8191327255104513048646) (lf 3359083) (lf 3359083)))) (node (node (node (lf 139273) (lf 918834388870463542) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 1035927976698921014) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 122058139672670) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 101166478606358) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 963880277192015930) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 999887084514967560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 7969876233336327274528) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 10469457948) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 111056043720712) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 101166478917674) (lf 3162439) (lf 3162439))) (node (node (lf 3691307043) (lf 94565114003500) (lf 3691307043) (lf 3691307043)) (node (lf 44535120437257) (lf 963886876543598676) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 747678904554274836) (lf 16577847527) (lf 16577847527)) (lf 3375481))) (node (node (node (lf 86321394720901) (lf 1138746) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477585) (lf 900819989085880374) (lf 4362477585) (lf 4362477585)) (node (lf 5704933395) (lf 81365337014280) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 107757508788246) (lf 2023603) (lf 2023603))) (node (node (lf 3691241495) (lf 15436144742) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244527) (lf 1008923970718318650) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901719) (lf 101166210138120) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 1071950177184858148) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 7822338307344378200092) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 954873079279550536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 7969903263730184568880) (lf 3244369) (lf 3244369))) (node (node (lf 162730271342600) (lf 7896107278036934131756) (lf 162730271342600) (lf 162730271342600)) (node (lf 13893214411) (lf 14227947604) (lf 13893214411) (lf 13893214411)) (node (lf 16108011720) (lf 720657309608706068) (lf 16108011720) (lf 16108011720)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 1035913685262712860) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 8412679162496524402732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 15033368672) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 13422878792) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8412724203990356328502) (lf 1499315) (lf 1499315)) (node (lf 119311307530389) (lf 96760244649992) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161204) (lf 747685501624156192) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 32437539397651) (lf 8264916049926136627228) (lf 32437539397651) (lf 32437539397651)) (node (lf 1441187619047604256) (lf 8265042170506912530496) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967087307) (lf 96762392346632) (lf 14967087307) (lf 14967087307)) (node (lf 3457321) (lf 6494019617145101828134) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 1008892086491807772) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 954875278302806092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 7010456379322219577356) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7305793463174249873470) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 1008900883591462956) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 1080958476085968940) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 81372115009544) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 93461307228182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 1026937272333533268) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 12214796342) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 972862187813158920) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952545) (lf 7969786161343779700768) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129505521677) (lf 100066027552796) (lf 51129505521677) (lf 51129505521677)) (node (lf 1597507) (lf 8855392024062220468288) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 1071961172301299720) (lf 6241755165) (lf 6241755165)) (node (lf 3244351) (lf 972878685722574886) (lf 3244351) (lf 3244351))) (node (node (lf 87650737709102135901454371) (lf 8486322023603420708908) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486430125394151096454) (lf 1035940071595622476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 7969786150348663422988) (lf 15369789637) (lf 15369789637)) (lf 3285391))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 7379562420672666271798) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 693631310173929480) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837104) (lf 972874282441244694) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1026932871938015290) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101254) (lf 96760244764680) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3178765) (lf 8191246169420499304480) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 7896071240443822080028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 126456722931776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576312102153994270) (lf 130849266335752) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3342663) (lf 891806190077001770) (lf 3342663) (lf 3342663))) (node (node (lf 100617059360931) (lf 7379562415175108132908) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460469257547055112) (lf 1008922871877861460) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 81369229344788) (lf 16577781927) (lf 16577781927)) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 1026926274868150279) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 8265060179407863906358) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1745107) (lf 747678904554258440) (lf 1745107) (lf 1745107)) (node (lf 135255098540210) (lf 999907975236206614) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214780949) (lf 1106026) (lf 2214780949) (lf 2214780949)) (node (lf 34638576148511) (lf 1026943867054456890) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426865737) (lf 91264834125832) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408153) (lf 909823886718533668) (lf 3408153) (lf 3408153))) (node (node (lf 12819112095) (lf 8855355975473992138780) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 8265105225299742343240) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944727638820388896) (lf 666609716033650700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375445) (lf 104465953325118) (lf 3375445) (lf 3375445))) (node (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1008923972329013334) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 891794094777729044) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 126452897726475))))) (node (node (node (node (node (lf 548883) (lf 85770967138332) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 8855355984270085161004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140421) (lf 126458199326806) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742821) (lf 747678907372978196) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046280383705464964) (lf 12886007872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 8265096208204882935862) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 891794094777597960) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 6125039693076896153626) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972877321) (lf 983047) (lf 5972877321) (lf 5972877321)) (node (lf 106115691372703) (lf 125351439925306) (lf 106115691372703) (lf 106115691372703)) (node (lf 8120967257) (lf 855777391849848840) (lf 8120967257) (lf 8120967257)) (node (lf 3277083) (lf 122058139484196) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 954848890023739420) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 123158724870216) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490593) (lf 76968230043660) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539285) (lf 972885284000301124) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 85770967646236) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 8486511174787770613804) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 15301689444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 999883785980035094) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 1026932874287022156) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 1026920777712959542) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 5368889352) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 972865486348124192) (lf 1007725) (lf 1007725))) (node (node (lf 10537361555) (lf 774704905868115996) (lf 10537361555) (lf 10537361555)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 122060556353738) (lf 107764488110088) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326251) (lf 7969759143044550311974) (lf 3326251) (lf 3326251))) (node (node (lf 864779649745649808) (lf 1080949679992946716) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 963882478497087564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789635) (lf 7969714092754625363980) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 8191246189211708604484) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 11543707692) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 720652914447876108) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 765703198936973334) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96767761850508) (lf 14228185172) (lf 96767761850508) (lf 96767761850508)) (node (lf 135802102669479) (lf 1008911876090232890) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110882003) (lf 101165807435784) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 963856087936090140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570617411) (lf 8855401031261475225664) (lf 5570617411) (lf 5570617411)) (node (lf 1810589) (lf 999906875724562440) (lf 1810589) (lf 1810589)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 864785690750566444) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 13691076684) (lf 44535120453701) (lf 44535120453701)) (node (lf 65427854647335) (lf 999900281742016524) (lf 65427854647335) (lf 65427854647335)) (lf 3457393))) (node (node (node (lf 1400971) (lf 100064618807350) (lf 1400971) (lf 1400971)) (node (lf 7583703087) (lf 8412580088802280210486) (lf 7583703087) (lf 7583703087)) (node (lf 101553310987325458780586000) (lf 792710503452475400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007699) (lf 118759604551702) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 15033171979) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 13690830906) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882133) (lf 111055640756232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 855775192826560548) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 8855301932278463594524) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025162911) (lf 5682263784414951669772) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244363) (lf 7305766433879904206896) (lf 3244363) (lf 3244363))) (node (node (lf 1035927981531652230) (lf 8412580083304722071596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270277) (lf 8855464092651374805076) (lf 14564270277) (lf 14564270277)) (node (lf 16175128805) (lf 7010456383720266088468) (lf 16175128805) (lf 16175128805)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 8265096202707324796972) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132458639373) (lf 14362280022) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 891813891221798932) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187979) (lf 963880280480464968) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880044) (lf 954863184614424630) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51132995625029) (lf 999880487445102600) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 765696601867190298) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959241) (lf 6715389547731715719196) (lf 5972959241) (lf 5972959241)) (node (lf 105565935485086) (lf 126451891093562) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709622509769) (lf 972870983906312200) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522845) (lf 107757508788260) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 8412679153700431380508) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 109959216709704) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 101164465176588) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244383) (lf 999907981276201030) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483101701) (lf 819749693805658123) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 123156845821996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 15435907174) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 101165807435798) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 1080976070084001868) (lf 2214731789) (lf 2214731789)) (node (lf 1507476) (lf 1035927977907241014) (lf 1507476) (lf 1507476)) (node (lf 972894631594852500) (lf 720660604922314760) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 892989) (lf 828753601639006240) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 918839885153534016) (lf 141300197695649) (lf 141300197695649)) (node (lf 122059885199514) (lf 122058139484168) (lf 122059885199514) (lf 122059885199514)) (node (lf 3309873) (lf 792724799251415078) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453062800) (lf 10469965852) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 8855446073854818779212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1035953273856082082) (lf 6272640659568023879692) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408231) (lf 8781560015069509140550) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 100064886734902) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 963870381587251254) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 855780694075883568) (lf 16040845519) (lf 16040845519)) (node (lf 16175194349) (lf 972868784883023894) (lf 16175194349) (lf 16175194349))) (node (node (lf 1812127763) (lf 1026938371845161046) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 1080969471201902650) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135804250415303) (lf 909815090625380360) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 1071957877122252832) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 85769020981276) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1008911876761583680) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 972886377069330440) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 8191327237512327004198) (lf 3178821) (lf 3178821))) (node (node (lf 6778363941) (lf 963864884029112364) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 8265105231896812109908) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 693635708220522516) (lf 16040911075) (lf 16040911075)) (lf 3391859))) (node (node (node (lf 80999653353768227677749252) (lf 9329000506) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 7896107283534492270646) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 909804095508938760) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 999903577189629974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848892909928580) (lf 15301640203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 1080980466318344250) (lf 4094009373) (lf 4094009373)) (node (lf 6510288983) (lf 130849265975304) (lf 6510288983) (lf 6510288983)) (node (lf 3293455) (lf 792726996127137828) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 900805694495195164) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150469) (lf 112163608428616) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7969876242132420296752) (lf 3490125) (lf 3490125))) (node (node (lf 3288653833) (lf 864785694508711980) (lf 3288653833) (lf 3288653833)) (node (lf 12175202411205714526218) (lf 126458065109076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131956832239816) (lf 7010483405318030360596) (lf 131956832239816) (lf 131956832239816)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 954857687056285740) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 1080987063388291168) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 7305793440084505690132) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 109960491778120) (lf 1695889) (lf 1695889)) (node (lf 1080969475564863632) (lf 8486466144289054965814) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726246480931749908) (lf 2416099336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 972878684917268506) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261056276323008520) (lf 7527046286976412385308) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 35738356162593) (lf 983098) (lf 35738356162593) (lf 35738356162593)) (node (lf 119311374647496) (lf 882802288551657480) (lf 119311374647496) (lf 119311374647496)) (node (lf 3309863) (lf 972888576092618788) (lf 3309863) (lf 3309863))) (node (node (lf 6510092321) (lf 8412724189696705167388) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172896167502018) (lf 13422755912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430691488) (lf 693631310845132812) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3408225) (lf 122058139484240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 918828891043889196) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 125355869110316) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 983146) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 972865486348091414) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473609) (lf 13691347020) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 12214681654) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 792718200033984520) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105565) (lf 7969759139746015428640) (lf 2105565) (lf 2105565))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 8412670166292385923136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321693) (lf 104458973855752) (lf 6510321693) (lf 6510321693)) (node (lf 3359035) (lf 891813892429758502) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 7822239236948668891180) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 7453250294686092181516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391851) (lf 1071967769371213898) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598025) (lf 954863185621057590) (lf 598025) (lf 598025)) (node (lf 16040452267) (lf 100062672142390) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 122058139721822) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 1071950177184858134) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 117656804851798) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 1008916274136809530) (lf 12886417590) (lf 12886417590)) (node (lf 999917878962176198) (lf 1071944679626637320) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3514795) (lf 8781532972581023940640) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 7379562406379015110684) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 1026926275271098432) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393488019486) (lf 972888576092618760) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211591) (lf 972878685991010346) (lf 3211591) (lf 3211591))) (node (node (lf 3691372583) (lf 1080958476085575724) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 117661971955796) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 792714901499068436) (lf 16040911047) (lf 16040911047)) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834161) (lf 109963377180726) (lf 7583834161) (lf 7583834161)) (node (lf 5839151123) (lf 693635708220506120) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 1071964470836232214) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 15435874315) (lf 5838725143) (lf 5838725143)) (node (lf 35738356211759) (lf 1026938369496236090) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332425) (lf 882796790993436680) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 101166881308708) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 8265060165114212745244) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 8855392028460266979400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 7231790286609372577804) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293521) (lf 972874282441506864) (lf 3293521) (lf 3293521))) (node (node (lf 162730942447624) (lf 8412616112101741101100) (lf 162730942447624) (lf 162730942447624)) (node (lf 13758980291) (lf 1080980466855444564) (lf 13758980291) (lf 13758980291)) (node (lf 16107995336) (lf 7969714097152671875092) (lf 16107995336) (lf 16107995336)) (lf 100064618266635)))) (node (node (node (node (lf 1204363) (lf 85770967531548) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 963864885371519020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1035953266674679908) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 972858889278717972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 8486511180285328752694) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 12348211208) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693419988264583256) (lf 765699900402073632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 8855337980866691924032) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967005387) (lf 972874282441244680) (lf 14967005387) (lf 14967005387)) (node (lf 3522857) (lf 828755801064947750) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806339) (lf 6272613637970259607564) (lf 6778806339) (lf 6778806339)) (node (lf 3539297) (lf 882809985938522174) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 1026915282100977708) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 94566053920812) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7852392456) (lf 6375989319) (lf 6375989319)) (node (lf 131957436039342) (lf 96760244764694) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436219409) (lf 1026937272601968724) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 900825483422728250) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426780905495) (lf 87963346403336) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952513) (lf 8191147090228696973344) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 864776894657544220) (lf 33537050976269) (lf 33537050976269)) (node (lf 4765294659) (lf 116561118134336) (lf 4765294659) (lf 4765294659)) (node (lf 12839366271999003951132) (lf 891820483057057800) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3277119) (lf 999900283486847014) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1035940072535146572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 882806691430170636) (lf 15906676933) (lf 15906676933)) (lf 3309935))) (node (node (node (lf 352267) (lf 1008906381418037302) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 7527136373262611120182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 720652908340805640) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007735) (lf 104465953177622) (lf 1007735) (lf 1007735))) (node (node (lf 945853788618653843) (lf 123154631311456) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 94905178124558541550665770) (lf 1035940071326974010) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568553951430) (lf 12348325896) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 972865486348484640) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 8265006121918684200988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 12885770304) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 999917870841004040) (lf 15101321431) (lf 15101321431)) (node (lf 3457353) (lf 855785096081817648) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 7527136367765052981292) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039078920) (lf 8855446078252865290324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 972858889278242836) (lf 15503777959) (lf 15503777959)) (lf 3506553))) (node (node (node (lf 112711552835717) (lf 1026926274868150283) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 8412634131997808754742) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 792714901499052040) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 111056043720726) (lf 991349) (lf 991349))) (node (node (lf 1543675913) (lf 868363) (lf 1543675913) (lf 1543675913)) (node (lf 96111964126363120197550110) (lf 1035951066443415610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973385289) (lf 972868784883023880) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 972874282441244708) (lf 3490073) (lf 3490073))) (node (node (lf 14966595743) (lf 918820093944234012) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 963880278534307912) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 7969660049559096819724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391829) (lf 972881985465417790) (lf 3391829) (lf 3391829))) (node (node (lf 58827831861283) (lf 7822338316140471222316) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 123159664394326) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288167125515646877738) (lf 81369229459476) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1105931))))))
set_option maxRecDepth 524288 in
private def p31083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac38446c98fa61b22373c7e30dcd1b163f186c48e9b1f8c3b1474b8e9a1d2a39dc74d0e751cb63a6872c8e3f1d3438f470f8e9a1c3a380c74d0e011e6e3ce879a8f0b1e743c2476f8f3a1dba3b0c79d0ec11c363ce870c8f6b1f243dd47b38f921eca3b6c7c90ed91d7e3e4875e8f4f1f243d346cf8fea1b3a0dec7f503791eb63fa87b48e871fd43d644798e8611e23dec7430f811e563a187948ef31d0c3bc47938f261efa3c8c7bd0f211b1e3f286c68ea31f943a846b38fe61aca3e8c7f10d651f363f486b28f171f9c359477b8fde1aca388c7ed0d6519be3e8866e8d9f1f34337453f8f1614fa23cc77b08f106f638881bc80171b3c00546cb8d96002a364c6c900151b1e363800a8d8b1b1400550c185ba05c412082fea0d7013c835420780ce081a045c0630115021e031808683c3013c0f043fb80d20fea0f4c04f03d1079602781e483c7013c0f141e7809e079a107c067041d082603382088417019c105420d80ce08321dec0510779021603180848107018c041408980c60222095c06502550efe02883be878301441e043bb80a20eea839c06720e53fae1a98feaa17f03040318085010606a485d81a6a17b1b047e44df38c4608b26d2cda5026204bc6bd4da59b4a04d46f9420580be05c416e8205023d42ee3608fcaa173188c21150b78b161aea85ac17f0b0a06a2383c58503550f0e02883c2840b1c1c10250b38ada1c8e241852c8e0f1c8c38347418f261d023b4c7430ed142c636e87038fc61c0a857c05b0162086c01a806ea14f013c85347218e4208127e9c0671fa51bb612b864288db0f14236408d8dda023282ac40101664152856d05100e542ae2c681aca0ff094483f50a98b0a136a853c5d903c5413e0238061209e424a374c08d0eca1ba21f9c34507e5429619581aca1471d5c3b2c7e50ec9428614480aaa13f03140d4509d809e0934055509b87aa119a84cc17100ba033c15a872ea12f025c14a5095805a01ca849c431008e0d141e783a8a1231dc423446f18de20232847c4a70a350fce2fc83f28e7b0e042e0471384d62d8a373c6e701190c0638987d30e7a0c023e7c0eb09611c5e3f587cf0cdd1b8e37187168e7f1ef439f508d84220a32845c24f20c540fe005808d207e1b1a392c7930e49422616982d6a10f038415647538fa61d4a842c6551fc1420e16e83028ebb1d0c3ae5081864241fe32a8294a0a34144046507d8dd20232820c2dd011a410408f506d80ce41b283dd06f063d080616e8200a0f3093c187507780be080283ac2eb04d60c7a839c24b041d1ce63f587388e471ef439150718e4a1b8e3c986e2a0df1f643a446d18da21de2836c1bf04a6083a835c24d03c141a634e90678d661f5c3f587e88e3b1f2438e46d78dae1e123a2c27706311cde39b87f50e891f663ed87d88ddf1bbc046477f8fd61dfa36dc3190db61cda832c1a30671418e0c08312a097030482550358126026481a506184061c86046903f0e41417e3e987128e5f0124046872f01f541763fa8736a0b7029c18946df8fca1b7a81ec66f207a1e8282cc7e50e41415e0d1833aa0ab059c0989053811a01c4828c6e70fc61b72827c75d0da3023436886f08dd71bac046504d811a0ea437587598fa61d6237bc7d30ded1cbe37b87d30dd51b36366872ea097018c0a990348de71f8c379504984b2013c16181e0a08f1ef4383504585620c2a382c7e50e091d563f18754a087048404690418e0a40fe3f286e88e2b05f41278327061d1be637c87bd0e2940f63fa87cca073019c81c503b8d9a1c5a3dbc7eb0f6d40e612a820aa06f0c8c1855035807a020a3e3c0930dab0254189430d8daa1f1a185c30d014a0c2a819c0a7061d40c61c287358a9e12aa36cc6d90e6940be0e081c30cf940262a99008a05b074c15c46d78dae1f7a815c537031e15ea3a2c745063540a6343869aa02b405439b46d38fb21b4c3a48318a04f0a7415546db8db61d12812c2771465408e23d8551204303ac256501f86360aec80ec7450e631fd4398501b8a8a1aea80cc0f905751e063ed87808dff1b5c37f501780ae13cc65450158fea1f52809c1a30b2d40463be87898fea1e22807c28b050602aa806c64f0d75402e01280270b5d40260cf807902bd401e07c84c0840f0954103427b84f6064c18f50058a9e187c1c78422a0071a6c2bc90018fb21f6c3cc4fff8d06139423884909ffb004401383989ff7174433e4ff98d7a17da7fbc097014e06a27fac051077a1a4c1dd4ff38f7a1be27f8c3bd0ba2176c33e4fef813a028c0154fed8d661e943ed87ec89af1a4c26b8051088a0ef27f5c051088a0eea7f4c44f01553f9e2a584289fcb19c433b84d89fc711ac2ad87710f1b1f8c3c641af8a9610b20d5c1af012606aa7f0c0c506560a527efc2510c81137626e867309ad3f760bf81a703521b042c086ba9fb719ec1544fd98d660c643f487eb0e8d1a7e34585070d3d3f5e3118fd58aa61aea7e9c25704153f4633f869d0b6a3f3e3eb87a38fd61e8a7e6c21d0e571acc39587c90fdd3f2e3118fc98a961aea7e3c67f0d1213d434f4fc58cfe140c3504fc38cfe1a2c34f4fc19f820b9417689509f83259c1748ace9f7f0bb417789ec9f7b259c1758924890311fc240802a9f771844139864c85bf1a9414d82f305ca0b7a34dc67f0d353ee622d845f1761) (ReplayFast.packedGroup 6 0x1aec301861f10b2365c42f8ce111b5216604d802103c2216445f8ce1839e33826cbc5331dcd22962a388a50c2e0b9c352867f00c601940b080e101d6365c773885f0a0244143884ee78cfe13e43e887110f0a44326cbc67f10b222ec833869e914b018c03285310a7214d40b080eb1175215617386a50cfe018c0328855114a1a7c3ec8d970e2214c4299816101d622826cbc60b115533860338d9723420b747738ce103de3be28d0cef11c7a0ad47714e9380d201942a18e92a33f198c24950198d224062808c47109d2124a7dec53b0d2203e427480e3098240442494e91803e003c0774d9780c6019c0328d971d1e08547484e9388fa14b2743c06300ce019411582310656378e35c815e996b32d40f68e929b9f378c15a8dcf1c4604dc6c245cf8b9e19f26f1c06300ca3a1c6f181371b31312e352806700ca0b8c6258fbca33b18741174e898ef61e9c2d94de580c6019c0328d9b1d1204dc6f25191845e026c04782949bdf44242fe4de78cf20ab26d1c06300ca368c6f346d98d161b626d1d1911bde04d46d14de79bce3a3236cc2bb0d361b643f048df80d2019439148c1918213e446f519b85ca1a2c14d82f3203d466636b8492a32f0c343bd5113a2261c428cac67f0d361f5c8c9c7a30ed619942da4de79bce04dc6ce5191825e04c46ba518f84a606fc0f1518d807e021a8c5c44b0f99071e0e281c70cf94626062832b0519461e21e83450b8a0eba8c2c3fb0a8a44f28c1c5730aee356a6e4c3ff081637228c0c54b08321aea8bfc0c522fb05fc055517b9f0e0f547ca5179849608227b3c32b06463d9a8bbc02722aa120407751759f9e1a72810c54d0a1611ec81051738b3a16da453d17311160dac453517386da0d9c449517188020ffc6bb516f8cfe45b67e182eb20cd45ae87d85fca2d3192c8b3c30d0fb945966bf81071ac9458e3b4800aa2c3014426e515f805a10040385077842a01bc8389076a2bb093c146515b8f361f428acc06704aa02aa8abc25903c1329665685f9194945562d591538d2a19f28a8c241036e0c0615a830103b537862e0861f0c42022a1d0c4450741376e6ef8de10996376a14bc2290186021a147c297012a0a3a8a7c33702aa1aea8a6c5530102058a8a5c24f06253f7e2278fdea29325141768ac2a28f166c2da514588e2138c24951438e861e828a0c5490d7544fe2a484aaa27b120c294513b81aa04aa818c47d206144e623e84aa87430d4c1de4397872e00541d05137807e106c1a68398a26b19e42e051338a8611f425650fd8c0e43f2898c77f0f4616cc3348490a25f11f4258512d8d5a1ac402d805f220144ae34b84dea2530e24893c47b095d4496360858ca2471af42cb51218ef61ed42ff511f88f612b288ec38f0b81446e35e86baa2331b040d18336a22f1c343e851158f0a1f7c34d51138f02124a888c6bf0d75443e3cb87990efe44363ec84930cc61a6a885c5a90b4e00aa884c7ad0f15441e23e8526a1430a0485041a1a0de0c6a0cdc1a1033602aa882c7d91f85440e07582aca20309cc10f50ffa0ce1a6a87cc06100b643e287ec06100be43ca87dc7d90f7143e622e8410a1ef0bb487ac191028543ce2ce85fea1e31b0435d506384aa418a804c553201202ac031815ea1df15142964e9986960f841dd4e6f807e0212713ce2702de39ba713ce271c4a05dc74c4e2782ea05c40bc8e269cdf05cc0b88e6ea1db1b7c3ab4dbb817202b405b8dba9a7b34f468a82491a451bce37986dc85ff08ec18b86ef0e820bfa69ec23d047634f2875c54d02c515a62b484830a4d1656311842a8b1f165435b858ea1d3036c09550e7890615042af8526a1cb03540bd81490255438e0598037081601ca06ec12b01ba149a870c1850ad9437e3288292a1bb0cac062904b02a600f411480852132153c86850db80c6058286cc5510d75435e1ab83550cf9410602f824120811c8602f824105ba1c8286ac54b0845434e3ed8398a1a30cc435d50cf88f612aa866c32d0d75432e14e82a8a193196c35d501da03a0c62863c43720f9431612886550521430e30d86baa17f153c35d411f85ba05c408f50ad8c3a08c284dc61b1fa93fa60c28fe8a13303bc06b82a8a12b143423d9030a1230cfc1d3504f8fb60e727f4c25d1fd13fc620580709f7f0254049830e9f7b41743c547f585aa0c4a3f9c02907351fc625e80fa8fdf1b9c84847ed81260c4a3f5c33f07511fa6306876a8fcf3fb42db47e586960e723f1c6b30e960c6a3edc351069e19f21e0c3e507810b4601e8153217d0b2e165867505a11f4e02d90ac8f9b01447f847c98872413a26bc4d709b1081612082048403017c10047c18172426a1f9c06107e51efe12290988f77016c84a46018d4618022ffc6a30bfd17f635185fc8bf71a8c2fd45b78d0216da08fc05d023d01ce02d80728407017c101412180ba0482091c05d02450eae02683aa875301341d4406f80b601ba1f8c06107e10e9e02683a6875f01341d743ad809a0eb20edc04b03b503ee02480fa87df01841f7407180b601c224ac683092912663418498892f1a0c24b44938d06124a34ec67f0d390b8e35282e285c31a9417046a18cfe1a82248c68309211ec67df8fbc8b731a042dc45b38d0216ca2dac6810b691e963ed87b08f3b1f6c3d2476b8fd61f323b1c7eb0ed51ca63f587288e13)) (q (ReplayFast.packedGroup 6 0x332465780fd18ed3326050809f008a0174067816f0f7e41f4397870505620484188818f199132b66568c9101fa335a806c04f193231f407e8cc08a27357c6a38529227a126c2894ced878e0f3c1e6845308b20f146768d45201a47823e7c5510f9d40366a3847d0a86146425a900d0a5a1aec8f1c0a3003a4762806c04f19ee148c6a0834507de1d9c3ac9187201a35228f0c3c7079e0f346a291df878a146a8eec34507dd33b600e800d078a33b41cc91db203533b61e291db18bb150c35d48a991460e944544137809e340467681eb1a4104d609b8c5f026a32ba09bc137025e31728edc01d001a186c2df839aa3b3186c1fd51d1a39e34a242ed1d110b9475e299857a91f3186c47c49018c2a24028eac2870675474e02891d3079e0f5470b51d380a2321c1e38c84a3a3117c43240f181ea03c481f51cf879e0f547c051cd803a00342df839ca397188435d51c983da07bc8e0832b1dfd3ed60288d5f079e3ed28e3c051079e39ec0818edaa38b11c42484f2f84ee0c7a796c051009e33e4774cee903e23cb2775c051009e0f341ec8cf89123013c67e8eeb03e23cba447c89109c613dc44748919122139446651c383d607b468f51ad8146027c02891ad0ad947067228ceb02063a9a8dfcc7b0202325a8decc9d020231fa8ddc04f19fe46e672781031d6546de02791b7193204346ea51b7809e041c0808c7ca36b013c66c81071c7546ce8d988cd0a0a223a8d9c4ef09e622428d8c051235f11ec26d51ad8906136a8d5cd2d020a327a6f6cded2356320407e8c9ea357331c6f6cded020604246ec4ded9bda03fc71751a983b61be407d4ecd994e03f46454d3b82063b32655ccab056a34ea43bc891032e21da8d3c103021237728d2c6bb0aa2154c1cc51a38a8e1aea8d0c0eb055d46760288e631a52040c7634ef783de07b477b51898c42443689a82a8a20b013c14e82ce9ccb399469581031d9142c60f68f00a0ef014469481ef1ec5407e0b78171203d402633b867b039105ce0598173026a3fc48589008a0d3151c0b1506787de0dcc3a98766a0ab11341de5011812e02543215009819a04d40904f25a05e0782791c211042a08246864f21846e41da78ec35b0cf93b9e11f81da8e4f053c89d463182ea03ea136c2b1056a0c4c69b41cd809a171403085f9036e0734101872720b21ef483e82790c610736137826d039a18c2771c1971d570684350419b8336372274fc04f03c600840554e8f8fae1e8c2d94e8788f6382634b867c9b6b184c6da4de586d6373e2ce85b29b9315342c94db586d216ca6d7c36b2261368e1778da29b4b057c0ae803d010d368e30b806d0ef61db420a4d9f8d2e13526cec2a101ce0ab26ccc6290b4617ea6cac623010208ba6c8c37d071a00aa6c2c61505d6073c13582229a0f00fc0454cc39156209243ac82510de22ac2f84825904a21d2260c7890981312e29d80e3202124060e785b891f723ec6ca83ff1b2123ee20084051ce923ae1a2903e918701a4031861f0851230607082ae917f19ec155486b83520cda415d15b0af52096412886a9037152c40d48259d26213402c88251056240446581fd0c160a6c1738063003e003c033853b189636d409a80ef1c1121c63eb869c904b151c412466f8cde217e3c28490904b216404e48218c321aea404c55308510b6e205849880b3243402c880905b6213240dc61b1b3d0b6e435884f104a026c01081e106560c8413088ab1d0e22bc301862305b6217c43842db8d161a94034806300ca206c40788210d3a16743eb87dd0f460c342d9864d080e102c6e48ce105b62302457c06300ce08c2455c06300ce22aa412c06300ce2094455c62104612096437806300ce23ac412823090e322fc6d182dd11552096437832b0d4a018c03286030d72188c0af88af11f620942ce82e90a7a21c43d385b306da3a4c46148718cfe1dea427c06300ce08aa418c5110955202602c883119862434427868b013600840f0869d0fba0c34404486f80c6019c143919c90133a1c404806900c6019c115823104c20c8419582870c0622fc455887110de36942fc864a998701644188e8710bd32d635c822e80b3016443a48a580c601942a880eb02c12166031806510b1218e345869c90ab1524285911e900b10f43c9c633039b1e4c3774059921a21544318059013600840f0821100ce3b8c0e68d851ddd073603280671d1e026c01081e1064246244524059813600840f08211011e01a4031805900ce073465a88051c8e33c47918daf009207c478e90c5064246247948f211d563c9421e824920a9201604d806300ce07b474f8c9b18ca0c848c48d0719860ad40988804996b019c0328cb49b0b07bc66d48639bca24340fe8862918336146cc82b51b3922ae03180651b9e368a431c53105ce1a9433f88630d16150c2a08545118222ac30b90fe9d3f07b40f58d049bcb243442a8de4914b46844528804813b027404c806900ca237c2b6852a9bcb01a4032852d1d2619ec74882ac9b531a2c6704d9f80d2018c2144ce18cfe41a246dc59d0b6922fe0338de5117e04c409a8de8917f379403180671ade04bc6cf48a580c6019c6d481311d3d217e7498e9090ab018c032885510b315340d1815e90ab026c01081e105ce1a9404e8099002e018c03288a510aa154c804816106560c8c19780e101d6) (ReplayFast.packedGroup 6 0x356c1e38d47094e0e647708e1d0d821af409b81cd8142024414a40f3856e09b46418e7d078a16142bf858301e60f1c0e6804f003a00346488cf6a0873b8470e41cda2c61aec2198091001a3b846508ccb02d2410c68481cd0bee187c310808719c600d463541cd847e07328b1c6bb1dc232846658169017a429621980452086342402f823f0dce1b7485285f7039b193c8f186591a9235040e68d16a14b028c048801d001a187c310808707f6338c6358d41042e100403950438142006c104900d8c423d2e30e85f69dc3129c8e640f384da160c2bf86bb078a03cc76ec61f1db903ce73e8c83056e09b46958ee1094e350c2858ca7009e33f40518091003a0034075808519d231c401d81b301e60fec6aa40f380b60cfc0228439080a228c1f780f322c53bae6aa840518e13b862c1857f078a145c35d82a7099a131c8e6867d1a8616ec77088bd914e227c1b488bc9dc316ec76ec61b0bed39f6641805104da35441e280510b0615fc35d8ce500a2013c67c8e331c0b07ac68c4c8384da014464183d507963ecc73c85851bfb040c76c4c83856e320c1364ced809e3d140f68f0e99273b441e78ed29923129c647c39d0732187c70e4c83878a014400e8019001a320c253839d073203bc30f8fd50b16160c64781031cfa0f3c7414c8f9dc20f3c76e4c8380a2320c1e78fa71ce216146764c839f5639d42c281031da531de0f68f0284db09b44724c3d878a17da471c1ed11c530ee028804f1e963bac7a448e39e2a0f6478942b7856e014402b8c868ff70144643804f1c0a07b46fe42b780ae31dc647826d208612d41e28c8d098e133415b88550afe160c80642b7987a013c63e8c75187632041e280450ff6238c64584331906324c8f08c91056e170c8528c7f009e46b663e81eb18f5429632a85f4856f1fec15b88dc9927027c04880bd017e31e48528c7e990731d404f809102ea05a46418c9318f10ade6409081187a013c63e8c75187601148f082b719220a642e74c77991e0f1463b91b30a32323263bc04f18fa31d46408045235a31e46458433017a23641d291e5210246c4030805d1912148c63b5081809e31f40508091048e091411c8c911906420463f51b182d21bbc81d91b0a3cb013c63e81b318f546c607c81da837306ec0dc86ce856f1bac3ac83af000e0d241a3872f056e46c28f0c5c5048e1bac3ac83af000e0d241a3872f056e0acc8d8c69b0d9e1f528d6c585230f3234821c3cd1915403664591d311f3473435d426d8ade118447c8c8b0ade118447c826d19d13ed62ce86070b6909b647c826c9d3719dc33884da9c3b00640068fd501dd1d863b087de84db1184050809f009e33f46538e1d1ab2140c27b84eb118a235c8d8869704da219a70ec461078a423c28d84a51c3a347471990c91cc317dc2fa85a50b8138ce05080910cb217dc31082909c3b013c6f8c1eb19f923e623083c5009e23e46f8908f1c3a38cc1e581ed1e8938ce028804f03da3d2270ec4611c3a0f2c0288f129c3b23e46f883c5211e11847874df19be20f44230804f1bff3c640f68f4c9be3141423080511f61376e34991b09a07444467d48f988c223e267dc09f195f02440d648f9809e381c0f68dfe904739840818ec48a270f2c7c24461878a014428984611a520f648e78f8d1046423c70748238a2601442308d2901fe398a230c46110460f641e280a3013e14642b68fb488c3208c1ea83d90a26114c22c846108be0f1402884b511f232bc8e3908f1ce233b60818ed0995f027c0488051009e007400681a9035a05240aa832f064622b435d88e9073639c47a18cad9f3a1efc74d48ad8d76187c30c88ac91f3208c1ea83d90a26117c1e2809f012201446578cad035206b41978ced01fe39ec738851b093623e2676c51310460f646578cad013e02440d6832f03520f5422f83c500a2474c70e8e1b098e146c47cc8f90aa233262df86ba995f04240818dda995b014471980ff1be123e604f8091003a00340d481ad0aa20cbc25886bb073623a6301861b11f2240c474859d1d1e1a82411c50500a2144c6a7804f19f2328c2298461078a027c0488519096a208c66681a9035a0c8c69a8175056a09143df8cbb029605246368c8700b6032c39748238a2601446518d4f078a146425a851b08a611642308823195a03f46434cad80a2353c25384a5195a063c075880c995b01446518187009e33e46a8861b08461aec35f86531aa6148c1238cc91975208e1e280510a26353c28d8ca308be03f40c78c8701d6208a655c623010210b2289c45f0a262412649c3230359218619786ba8a270f3c1e683c50146027c289856d0a32357a289c46108b2114c1e78ced0d7e194c32d851310c2027c048804f008a340464c8d0319e6148c11e8cfb00c20d141f787690de205a40d68cc090c3120c430852319252186050809f00a2358c26f85c50d2e1a4c1888cab10c1324e25a8c928dd31ba41f74c93813e02440d68c9319ae333c1a2918721460fba649c197110d144e1e2846108a60f341e783c719da1adc35f86530146027c048804f0a2615b425a8cad192633dc6508d491972091c0d68cc8995b027c051856d096a02840278ca919fe46b465e86970f7e0c4469c4c93896a027c04880450a36129c0d6900d195a091c6578c9518ea324c066812f00ba059c8214cafa01a))) (q (q (ReplayFast.packedGroup 6 0x377468e8d030eba0ebc2e185c51aba193c3204ddd8cb23f82681c05b047202c43784ced832604dc0288d291a4e0f1c6954cd7832604dc01783c5195a061c2aa85930d6a1af473048d584722352656c019001a15242a680ef1205322e6508c83878e329a45ec3c51179240e8e98c8a91ab08fc68248cd832604dc028804f115b33e43fdccf7078e33f20c9c051009e064c3fd83d51e921fec1ea819300a2320a442d11b1a051fee0c9813701e600bc1e280511f02385c3fd88851da216242c586bb00a2013c7a18e3303de3daa442c051020639c23fdc0511f4610d405c8e71078a146425a87fb10c3040c64947fb80a2013c7a18e71013e02440d681a90646052465646d18fba1a8225bce1b1a05064e1e783cb19da04de02b80f3078a064c28c800d003a04dc1cd85bf0732129c25187fb005e155463a84bd096e1af47078592896f228c46a845b1915064e017855500a203cc1e2801d001a04dc1cc849b09be19d425382ac826f0f1446680f30da2129c0178517211e1fec09b84b70ffe015c23181931159118e0b681771929064e07984e10da2129c46683c5005e1554430908f0a2e04dc02b86bd0d8212dc15387fb06be335c349867d08de064c35087d7118e1dfc24a419392062214231819319a1335e6ee80a30142190466b85c511e9335e6ae80bd19ad37760278cfd017a3302456c6bd0d8212d421f8045115a1bac3ac86f720be17d402785c3075e0b5c0038009056203ec0ed8c98915b1af436082a70142027c18781cd014602840278d3d0c821a4c8444861894e238c28b46d18da2322c46686d1115a152c1e28c8910c2382a644ce3311d122b6368802f0ff610fc46680f3009e322c6ee8e0702ee22b46be841f084223a40f78e0a91d3433486481cc915b0f141fe802d015a21847058e33115a43340278e070142024402281cd051a19541088e21048e1f4a456c4a30a35218602781ef1c0d1b4601787fb087e233407983c5079e31d425e8861071e1b442b7851a8da332241c7908118ea05dc1fe83c5008a23a423580b3017a316463c841f0a36162c456446b8da211aa474c46311d1322602d806118b2106c64448e9a10231d40bb80450ab61bc2430c7fb079e03cc0178c75097a0ff421f83c5003a00341ce88611c22128c63a817711d2476c7078c79017a3f8a707c4e1030e340c28588d7022e1c043f086a091d3238428588d490c303cc00e800d078a0e7425188cd0ff60f3c1af84e1005e027c048856f0aea117c4748c7910c206b23fdce0f0ff5384632285f69c1f014407983c501420074006801b094e3b841cc8137211e1b0435e8517039a439c20d820f04662414439888711fa21240fe82731ea1323e0fe82de98771b5c35048e380a219dc33884de919b03cc02888cd094e320470783cf1c21233601783c501e615540288517056e0aa22adc7950ab512de00e800d073204dc2c5851a856f19ec33a84de84db1a2434d40f381e600bc02882b7191e386c25b826d111f238c61d44b78aaa323c70d9161078a233444783d1079a12dc1e488b90952350a466c04f119a0f3c6ff4e1b813e02440aa81a8991f0064006854d0a9203ba079c02f009e03cc6478e1b1a3e33fc0f58cea9c37387c2aa84b722c2386a70fc0510aaa45846a78ca30972386e28488d6991f01446478c3b1c360f640f78f709c37014461d81ef1ee5386625e88d89b97028404f86c106210ade02882b71b96386c1ec8e189b970f441e78e1e856f01448c38c8681e703cc0288e7d056e0f441e78f94856f3e341ec8f8a81e700bc079832d0cb60732079c55501e616441e2855522c20adc6e591b3119b15548b08cd31ab232a42ba84bd1199372e1e783d11dbe040c74042b7878a15548b0805104da46cc8e38fb084db15548b08051199a353c8c18ca309722332079c09f01220cac855402f878a028415b826d01e63c8c8f5802f079e0f2c1e88e7b1b963ea47ca85971fc2476c35d4e7ba2c63ea26e5cf23005e03cc647c3d1079e013c7a681ef1eed00be15b826d01e63c8c8f58051187600bc1ec8c8383da3c4a017cc3b00a20f140508045003a00347c68e7b1f620f5405c8fa522c6165c78a802f191e1aec8ed85bf1fc20e6c6418f7307fa4604311842104723eb46e5843123d147b613081ef1e5947ae36086bd23d647b402881cd1ee20f647b951ed8d7a1b041e783d1039a3dda8f5c04f23d60f3c1e881ef1e9947ae0f78c3a9e4703cc13682b7078a014473e8f231a9e30ec6a683d31a7e33948f586c10d7a073470251eb80a233948b18ca31a9a0284022801d001a165c64786bb23b616fc7f0839b190634641fe91810842188c05f82391a9631b4218803523d3086c8f3d1eb0fa53c8e73e83c50142013c7918cff1ab20f1c6a2916319d647a42cb86bb23b63f848f351eb81ee20ea8f4c04f19fe1b0435e81cd23cf07ac68f51e58ffe1baa791ce7d078a013c1e683c919fa329c6a184bb19d23c8c36086bd039a46c60f58d1c9e47458c050801d001a006c2cb8c8f0d76476c2df8fe10736320c68e84210c4620ec7918c70991f00740068c8ea2c7007400684a92087152c1cc4e7d80a234a469683cd1a55387630e86ba99e3013c11c823719e1324610a821b19b521ee46a887b04e620ea641cddb0bdd04de253904281e7320c13682b7078a00740068e7d01e6) (ReplayFast.packedGroup 6 0xf1476e90b6882f0f1428c80e1078a027c048851b08f612c42a881a9195900ce01780fd005e00cc20b802f01fe0f143b08239083200cc1af84e1026e0284028804f07be33f4674875f0fba14742c28d5b097a171c34988e30bca42148d845c78d42235a28ecce9009e33f428d84a3191246c220cc76104720f1420c851d0a3620f425186bb23b616fc2f7451d84721384019835f005e03fc1ef875f0fba013c67e813701c216146ad84bd0a3a215446888d70b8e1a6a28ec2390b160f140b988f8883300cc017841781fe3342019c02f01fa04dc1e783c504721d8401984170832317c28e887a8b0707ac6604419813e024400e800d19f606a441e841907320e6c229c4a319911066195804f0aa61aec2108c6318ce07ac6304417826e0f1411c876102e6105c2c588e0882f0f140b983cf10f500ce09b83cf078a08e401780cb0ec203840358033082e128c20c858310aa114c66784010ff240147f391db0bed1fe60278cc1078a0074006839b115216fc2f38cbf03d6331486681cc88a7128c1e2801d001a162c3fc8585016601ac21983cf0142006c1fe8fe70c46082402d80a1009e01146ee88f319e6348468d8d0511aa05dc1a2845291e701146788c9123cd160e25183c50b0620f4470c6bb0ffb476c2df85f68b07128c1e783c5003a00342c1839b0b7e1ff22c1c06b078a401421491db1879106611c81370ec2105c251858308320f3c1e286bb107a21ee6448cc5009e33040f58cbe907b0cbc67d47fd878a01ac6448cbf0466331410d883d08b220da20cc0a3003a10641fd4583847204dc3b0841709460f142c1858b11e600743fe4583847200bc09b8761082e038442a801d094601ac1e783c5001a23841cd85bf0d761b042c186bd191221ec66a48e1882e0f141c78ff9230121ee1198cc5097a21ea20bc06b079e0f14027801d001a0e64470841723be23cc6608cbf191207ac66248f38b164602470c3c5239a007400683991fce146a369c6d30d4123768ad857c88a7114c83e48c186420c423fdc04f0ff508e601780ff047204040174239826e08e46a283c71ab1217630f8fd4847300bc07e8cd3009e33fc3b080e1078a027c048801d001a356411c81a9035a0cbc1918d39056a46941e2804f0d7247348ed84ad10ba19cc447c67b05a508e61e2802f01c21d8407e8cd302e608e419786bb2266473211cc3c502e604dc01780e10ec203f46698d590866013c67f80a1013e0244022801d001a069c096888f0d6a37748e691db0b7e347c88f839b047202fc7eb83fd084221ec63980f700b600cc829488f826e1aec2c391611c32357a3fec00d0ff333241cd4761918200ba28ec01d001a107c3b04137826e1474028804f21623cda28ec1370ff21ff428e488584e60bac18f47fd865602847f0865b0ffa33ec2c488f28ffb014444747f9826e1fe402780511d6207b475244618ade11823fcc137021200ba3b0c4a3073114768f680511e5a0a4e0f68efa826f0144651802f1a5204dc14980fd199911862ba846088ab3814672445380be06dc363429380a20a4c6a78ca301961fe46a68cfb00a2328c1918d3502ea013c67c832b1a3208e415a8761017e114c39787bf00b632ec0a58c6c88a7014421a8453086211546a88d4b11c214748f188848ff3014465180cb0526353c3b080a10a9a068c2c585851a9a35443fe87f911ba23cc68c48dd80a2328c0bb8435009e33e4050809f047202fc39782b1056a0c4469a47fd80a20a4c6a78ca30b0a35440bb8d4d086a162c0658761034615340278cf90142142c3fe8cbb00ba23744798d19017e1efc39790451a6923ce6ee86ba91bb01440278cf9014208e41238d19210a354a3fec0511a9a04b40278cf9078a0284022814b18da1aec02d80330166473469f8ff11bba1b7468c82390dcd1d86027805119f2328c04f8091003242d40d38d5106560c8c68c8d351a9a02fc21a87bf025632ea149c0510202328a09bc02f00a2328c09b81011a9d05ce00e800d0a92410a09bc0511a9a04dc0178ca31a520f1407c80fd01ee33342c4858b0b0a354435d900d086a013c0288cf9014202441498173047209141238d191ece437c6a941738ec2013c0288cf90142011400d86eb20be05cc68547618142014400d805f1a150a4e050809100a2003405980bf18da3464043861b06560a4a0b9c1b7047e0f140ed85c30bea18642f94039807205ca231c67709610b4630590fe83271a6c3b083dc826f12d402883c5236614646a740f38a9e11ec258402f826e064c168802f00a2321465680f31a9a15d447240f3826e064c48180f3078a00bc2aa805105a2146428d849d09be1a4c66b8c85195a12d423184e1009e10fc64587fd078e15d467b8d490b8a23723fec04f008a33f461f8c411aba171446e88f30ffa06548f04cd7814602843214cad80a2321e6658cd1078e3332642c193026e240c079809f05a202440d483c501d6146a466cc71078e31aa3e9cd17078e3472168c193026e03cc01780a1013e0144022801b119a335c6768cad190a34fc6668ca3190e42dc0bb8d4d05a210d463680370166102c6ee8d1904721f4c10882151a1708246854c85995a0f1404f8e07190a32846658177216e350c1688c6b0166429401a8ce29c0f0cfc1e3843f195a028c050809f008a240c6458cd102ee12f485b82d118e2)) (q (ReplayFast.packedGroup 6 0x13ac5bc52378d161a1c55852358b4618a42fe523381d6154489752318cf60ab2917c24b01860a42916c4f50a122df286dc06521b548ae345868914c548a60d6815ea44f02a404b8290a44b05740b080c10359488e344868b152548861c7834d07f5487e90f86090c16282a90fca410c2e2f1a90bd2170c1618145225213a42618243058605140d487690e86090c16282290eca3f0c2e2f1290dc19f067148663b58747063d485e61a86111481484e9098bc30c2e28f290ac5370a6a25ea909c60f0c222812611cc230c2218345184fb38d162ada611cc230c2a28f27d5c03d0105356e7d58fb30796356a73ec5371cf9484634a85ad0cf9483e01e920d8186020a905c057022d481e33b8673240d482622c8578a40f077c2f252058cfe43fa901c35f22e948063cd857aa3ff3f3c34d50f580da43d28fec687178147ee349867ca3b7181c305891e9763181c8ed499d976225fc29a899c976314f429b8bb0a3ef47dc29a853712f147e68fc8b270a7a257a8fcc5350a6e25628fbcbab0a7a265a8fad1f5176614f44cf51f58a6a14dc4c051f3982214d45dd4ed18c3a3b428bac60722ea373a8f8c6150ed547be42f8dcea3db0dac6f2885f90be1ea28f5c1e10bc947a62d485c0a3cf1a1c87f51e386da44c28f0c1cf1fa1477e4e280f91445476e30589e6a3ab07ec8405147a28e1ea28e9c5390ef517261d284f10b91473629989348b93172434d47438e861f522e4c7dd0f6617228e3c59b0d0e3f428d8c74b20e9367e2418d9ea34b01ac0a351878d260ed426a5183831a41d278ec6870d390d661ac8f1ca2f7181c8bd4bb5976a18543098a04976b28c430b8bb4a2f7182c3048a02a2e711bc24949838e5608824bbc5c10bda0e624bac97722e625d429a8982a2e714dc29e8b9892ef14e4299853b12ed262e4c5853d1741458e591853d12b5456e0c887e2a2a3098411651498c12181c5d551478f0a12621adc35b0b5d45160358232a2430db488ac613006543ee1a9844507f543e67f685b4a1e71a4c2f250df831e2582800c57b20021a6a85ac7b90f3a373a858d0e50b2142ae1798ee2a14b00bc44e50898c1a4112842c3871955420e242802aa0f741ec34d50818c0e43ca837c6610d3521c635185a30d0e1c5c4385055892e414e3c287a8999f1a1c6678d98a08b1dac821c7d70d41405e07c9016a08313b42818b70a01b121c33e5005890e44aa7f8d1310fad3f8e05f87ee9f7b41bc34e4fada2f634b27c0c60716953d7635e85929eb7445424c4f5189f21262791c01b0142083a790c28504653bf605281ac9df740043504ee98c522fba773c3870b813b8e0d08fc29dc30e4c2e04edd82f602aa768c28711a13ac635191209d4b092c14a4e8f8fae1a6a405c02f1015396e3408e5a9cfb06440a04e7b89ee13e42718b809cb71a8c303859d2241390e12b863e9b4714f46d14e338a0e3b8a710c17120811c860b88720816302c47904e1f82ea454270dc24121051f2605c87c8990b181c6424de58c0e379270cc0b31fe1385e2388fbc9c23183c87c4201848208021f9c43907e520c62a48830919b10c4466483d8b1620f2655c5531955383e35f91d49c17181c8b94d998c0a36623ddc533228902b605687ba8d3f19fc34f47fb8ba61fea703cf5d1eb60f2c6864e05889e095c0554ddd9bba339c0f78efc9bbb07ac0f68d1a9aa7112c2658e989a9711742bc46d78dae3f1a694c5110b1934860d18dc89a1714342554d038a22340a67dccfb1b31340e23e913e99f71edc3e1864a99e3073c30a914699db09340f34cd7839e185438dc1f5228e1e8c38d4ccfa1f61a6a664c64d22ce1a8265dc67b059d32b619587fc87570cfc1d54ca7836e3b9a648d14905ca0ba44ad4c8b85ca0ba44ae4c89932a0ba457d4c8586da45ca62fcc4118be183c3068bb498bf310461186131785310630286090c0e2eda61fca130c222fc261ec54909592efe34b8695077d245e5f6836d177d240e48b891f06da246247cc47d0a5123ce0c1913a91c319f43ed88d58b5a00aa468c6bf0cb923361a083ff07dd22a62eb905485273ba40f7829290f70a3430e82948ffb03140d381ad051a0a5431dc54d0d7a387231cc639015218ea3fdc6710cee40bc3fcc24d03c51d8601f808288c30174067816f207d106627484ef09ea2f8220bc1a921e2069a09bc6130b6500ce343859b1d1e1a72017c137006600bc20b83d1079e3a0220bcca9079a329a017c0330ec204dc027802f0832105c64c8c9519f60cac64e845383d6325a20bc3c5003a00341e78461082e38d41cc839b107a114a230c3cf08c2027c0488553035238d2230c3c5079e013c7268c891c8607ac72d4419806604dc23083cf08311186019802f194e1184472417383de07c471d402f806604dc1e284170ffa00bc09b87610066105c1e2817301c21aec36087d385ae171e14e82ac8833013c72681ed1c85105e64583cb079e39d211cc54f096100ce01780ff026e00cc11c802f01fa105c65685850832351c28ec3c71ab5106601782390066106407e8417195a16242c5851d0d75156e33a82ac8a3b04dc21f8177005e03f40198cad0ff61d8411c841701c2147442a84b50ade02840228ddd0fa6171c466855b1a05171e048800d010e188445e81eb19c5106607e8417195a162420c451d878a145c2a4912e8833) (ReplayFast.packedGroup 6 0x386297ec34d00554bee009802912ed37de97a8df7191a040c6ef52f9850e08ca0e2c1c525ef151c97652f5a5e632a40848e36a5e703f407f8cd2a5e3404446852ef84aa083a976c6192221080e2fc8202862f196c18b4b7d85d62df2275c4eb0a594bae12e8642a5bf112c1de4f239e46291a96bcb1705e62af20e2c619038a17042d4867925be018c852924d25ad4ba633f9044a5cf0a7470452e587ee108a8f3c9f116be2cfc5b28ad116ba0b9c305868323cd3dc668e8f6d07963dc2970c5470916049c97092e3a47a14b2970c547256214a41fd81271fdd4b7e0e286190b4e1702969c1250a5107162f381c4a2db0b9c1758ad09eff1a54910867c85a30bcc58941c5838a084401f861905a2030c32d8fd5010d0b4630c82d10a9a1af4969865c9dcb0d2c96a42d180c600fc8528f931cf607147728b3f16ca2d745688b5316be1a0c29986870d4a0b9c1684ee580c600fc8528f931cf60714772916d1e0a16f41af86191efe0e0496a82ad01c2039401582d703920b1c817846f25ba2e5c79180571a1d4b763508be10fc22f8c3a592c3832e41d27bfd13704223dfa8b6c063007e3e4c28d50b395a207f45af4ef785d642cc77b82e0a16719fc108921f1626296c58286a3259a45b277bc2f303fa2ada772c063007e42947c99137038a08441068029053e0e641568553029e082c05280a92165337e9618cdf1dee3b92916c50724593c167b28f0504263d5a791cc3703fa2c5a0e2cf23007e0714061808725b7186432d8fd4a5b31a5c80652d7855a13de072802a838b3c8c01f8063038a44dc20d918d01223e4a0e2c1c50b7a3c8c01f80630c3220d47c98f7f0aa60e04969865d0d7a13dc94192d5853e0a8401544f7906a00fc1af8063053a432c3e984f701c2039401581c9058e40bc23792ca9eff00fc8c68093012e404432e86b70d7a3dfa7c9c3831f2543fe4ed8a2f148e27c490f86a505ca4b3433f923721fd48861519220a55f013c05092aea5a7194c35d41c59e46186410582570cba1af401f820b012a021c2a980a9014a08340e282ad029e42ce859852aa597291c5f08a1890e319fc438529f89064ac227bd29f09ed4b0e96592c2a4430a940154f23807e018c7919137069a48840518f9381d64b42791cf231f261544962c61921914ace29a8f9aa44b4acc9124f238c323e4c1c1822d007e018c0758f2325a13e6e22c857c9f27186496290c922364b1401f8081073200a4116820f014a02a401f80811eff0e641a7834b1efe15b49584f7f8a361f4c0a790b309b93a5e7ca8f931e7a3dfc7c68d2d1f363a5c12385c502e21f22968cd9d055a0a7c01552cf85ca4812966c5330a6a2e8a965c1f103d633d2964c2f305ca3b8a963c697090e0a9433e511b8a9a446a73dc4f70a0239ea953d2a716094b160ac87d38fa60aba27bcb9717f613dc60e43179efe3d9418b8ecaa5873cac77b8d12a5833cf469681ed1e094ae602092b907314afe15282aca57b055c35d52bb8102202295cc29d0fb54ade17282e29fff2b6457d8fff15e5035e06b80d90cf94ad60bf856ca56705fc0ae45958aa61652958c5470a4d4a9e56c8ae715e611649534c1383b2304a957c09f061e0b2a956c60f24094aae34e8c078d121a1c60352a98c1e3382953c36709ee3ea2952c08104614a8e1a685c0a5431534878439f801a0074028839f07d1404e2a684e10d82404a94fc5010a1227ca94ec50114314a6e284850116f52dd628084f5141913fe5ba84ff09d22dfa5bacbd309e62dd273ace7509fe13a45c14e7596f613cc5eb4e71942e13a45104ca19cea32841e78e70a53316746da52978d162aea41ac02f10694a560fd83eb0bfd4a4e1a583bea52316742fd528fa46e1a6a946c0f91ccd4a2e3518bf4a5131554803c471200d4226340908880670d7c01952878a1e165a942c54d0b2d49ae9358222a5070b5c15452818aa212b293fc6930cfa23562d588d4a4fb186c1c28422a4f7484401552798d16478293bc37f096147862ce860723c11b4636885b4898313043ea526f8c0e49ba93ac50d223d49ce30d842ca4e30db48a38c848e9b1d3436e46d18f4e1b4285ad0b50bf9236e0e788db0d4149be34d88db9f9e236a936c2d70555490e9218c1a8f070bac3c14c23984618143058607146517f62ce85fc9fdb1a8c7f68dce84430884935c72d0f551e7e380879e947b09dc51e52698b461a3c314926783b2172a932c49720a6373a8bdc0e109312ed68bd8bb4a3df0db48f75263812e15b2930c2771991497e1f5848507620d7292ec50724a9496e175819723621aca92cc26f0c95495e242867ca4ab1174929c26f1991421e3bf9087092549461f58422a49f065c415524d81d20ab23e5c79b0f95492e22e845916ed492613b864aa48f09cc32552458a722eba921c6291829490635a833aa47f1a8c61b523d888e0fea91dc3671ffd411e351876a8f07065c18f476d8eda1e0a365d0470d9545ae00980290731454e2d29152a0832d9c29a8b7294034104304860b140141065d6861714513d468b5869c987f30fc302860b142939ee5f1850316f530ee2838be297c330ec24a4b7d84d60c62275c4470ad913962728e7b208213aa278c5331ea113962788b7d09c913c65e78be109e22dca5bec4e709fa2df2272cb8509ca2ff291ccf3d1a5a07bc7b244eb97aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c0d04bdb8a0e2f6a9c7c69505a54e360fe82e2a71743cc1da85f6a4cf1a3c9334f518b4618a47a8515185ca0bcc16f831903f645427ecc6a505ca3f629c4c25903c207041545387839e3ed29c2c2591e494e0e87788f30a4d436e17390daa70344c474742c98cfa179481782c88fe7004c3f942c984b20b240f0537f807a022a9bec2eb06314dee12c82c31e494de68359377853e0aa27b7c3d51edd4dd607087d2a6e7153c1c784aaa4af495c01552b1889e4ac2988c1d9262102ee0239372816f02dc05d80bf19a14dce024804d194513f66f284fd23fd4dc642a85490a164dbe02084aaa6db113c9ad536b81aa036429453698aa212c2685c47b1a154d9e60284e917d94d961fb835ca6c705ac05e86f0a6c3095c10746db85be0bcc36d466d8cda130a9afc6830a761daa8b3d1670c99225e2fc8896a6bb07bc727535b84ba18fa8d5d1ab021e040c73353598d824d5e2a48596a6ab4d5408781031cb94d569ab8c9ca6334d540879318a6af041468f535599d6041464b535383ce078c163902ea6a3071c1044e2582d638929a7c68b0d1229ba170c29b05c143ae0c1812a9baf375c8758c7e9b37017c02e8d9aa69b03f46b9534b9e6e0ad47bd5349837e094c0f05347888a0d4c1e15345a68a2d4c0c7896aa68b065c0c6899ea6870f9c2fa5341869a48f22bcc443086e15e299fc04900960af2466c649119a49f299ec33526771ad411653398c3a08b299bc25b03cd4cd62b0858ca667140497d482b8a6e20aa998c53b01c612628cac60d0d024654330865f21f14cbe0759026a65b19ec33a84d89ce3285c27d8a2c941f141c2808a0e96eb2dd4738532b8a9e10b2994c30706654c9e3138ed0a64b121c26d532385aa409a990c2e90ed54c7e16a90caa63b0a1c822c6bf06713ede33f853d05da411246ec2e911b910ee21d843508863eda98dc17b02553afe21c8345074d0ca619486ba8fe305dc3f84dd78212040c6eb4ebb9d7e3aec25e8e2c91f3150c47c53198206391298bc2f506313e367c684bd1ccd4c5629a876a9a7739a469d8d2ea6271a5c46c45ff83fa17fa6a5c5351a95032e06880cb09254c4614d82b8a61f1c5c39982bca61b14cc27c9000a2cf459c34e52fd809e0b3e33c8671059d4bee29d9204a287450c2e652f785321b3a96ec4712333466434d52db85360bcc15c52d98cfa127415652d78d2a4412967c0f105794b2e34a85e4a523071c1074e7d85da39f270dc1711c35049e2a381268b2b02042ca527d8c0e4a422fec6070bf945de2a7927c9a431b046904ee18c463b826e7c6071b9d447630f911c9c2314d4708500d8a82403289cc5432271407e014917681e30124078480580c22012213c167203d0bfe0b582fe884b109c35c8424a3e31a048f851938d02464a962c28504fe02aa95cc0411ffa03ba91dc53924754ade02083988343068434e52b184a245fa709ce131a5a03fc73352a7846608c413f820e9e4301dc7904dbd80ca018c6de442b80c601a421552a389b64b7c26c5257a4424b628d9c2f3063115a62a38568a1d7042407e8c9ca19319e433882cca083151c92b484d834643aa2b4d2b10a5a15a40c180aa89ab4104299853916d507160e284d5109a186496d8232909b071426a90c9038a13548d986190aa216f4426911e9dfb025477e525791be4b840155229a5ae2d92864c619219208ca8f3c48506b946ce30c82310466170414085a9041d46c634b9256a23f08c41198281041d3bde0b1815f01ca3bda7ffc29d22a9135626a84e10a8e18648d880eb223e446c8d98ffea363186488d8e7b09a943fe2838b98a1b707f410e500d8abe44f226ac619223613521eec05707b93e6e1c7842c995f1a943518b1289ab135497b8547038a186407590db02c2058c0bd8caf1f353ffe30c854701d6436c7cdcf93096219dc2e04f93872a3e4a7a9c38308fe12c226ad2f709aa2d945fd8c1d0d0614cc5238c1d247e30dc305925a9e0b1a4c8064ef780ca00aa426c61925f5135626a8547038a186421492f70d42179c9628547038a213414f829d041a43fc77b818702c60a9c28d8f049def1f7c3cd91b11f3521366dc921f25ee429435087d70efe179c33f8619249a146c15682a901ca0b5c77b85c1254e169c2d486a500561dac8f382eb10993bde0708db906be4ae47a984990d0a2bcc94592ce9b7b023c04c92289b734b345f185391765135697b90a50bce0e8435087df0f361f5c3bf87390a8e071430c8db9053219e414f82a1053a17047798393008243fc26a816102c604640c38ef71f3536e697b90a500d21a843eb877f0e72151c0e28619249a0ab415480e101ca0b5c6de842d06be16f41a68ef3261636e47a982e51ffe11bc336867d058e07240fd820b05c60254052811924513ffe96e92ca9ea72d4c2788b3e9b7b36f42d385a907f6049c7f744d5869a0d7c1cc8041249a05840b1867b053219d408c8523030e146c26a8f9b256e36e2779c06925f936f630c92a312ed36b66d68f531b7a085c77f4db995e62c142998ffe9b5b36b4109821b1b7136b66d682151de54c2e9108e08a36346c43f053098a6615f27cdcb5316422cc49668f9aa58b151c9625307818a06b2093c0e5024e0582982c24b041538262418e08a5ff02a497f530384d607e2980c2e513b545767df915ca5ff025c1464e19806e) (ReplayFast.packedGroup 6 0x36c6bc84411aca05bc1f8805d00921bbc81d81231ada17146bb400981b635e422081231ada171408c8d6502de017402483f10192310c62282b1054a037c23790a70dde1bc4397903b0eba12fc9e481db001206cc0dc83a90e32015c0fc4123804a048c0f493c50ff235c20f4c119024607a401284b904a609641268d6f1aea35c49f582fe8973048c22641e981b635e401284411b06096c0f482a50916037a091c025024609649e581e08247429c6ba85d30bb2048c06d8d791b0611046b2816f00ba0fc406480270022006400f80250e5e12d425e84bb1b0235fc25c8d7120d63dfc240851707ce4f3225ccd750bb2360c09180db1af2110417f8445a0da35ba17fc0db1af2359402e816f01920fc439784bb1afe12f46c080490dde1d0483e8705023e0b74860812d05fe0c543838d688247036c6bc8d83088235940b7805d00920fc406482b127da35c49e2934920fa35bc38282dd0245036e6b280db088a35b46b982b51aea316415881e709724f244608d708973093c0f78d70888b177c62c8027088a4fbc1de444581b60ac46b28025015207a46b682b51aea35cc81b93dc81b735941f880c9004e036c217844b088a36046bd8d7d02ee01849f1872f096a12e46bf85e307ca0efa2f1cc590bbe1efa06dcd7d004e4fc41dd80db1b02459462c40dba7c6009c9f883bd0b860eec24384b51aca0fc40648177086a1cbc02e80011ace35b406d85e2a2cb132c8b253f198b24fbe1f291648df31be465353dba7b602aa9f6c24d004a4f829f5c2b103c94fa63c8855ca2e30fec2a28528a14f4f8c6be4d7783b606cc6b545e38bc2178c33e444d804a078a1f8c3f1046a00940f083f1089a360c12486328ae30f3c62c444d87e208d401290a687e335b411f8d6f046a009410741c187e207040e193bd22ca31621f8c02907864d1c22683bf085e112c6bd8d831b024f5c6b681bf1ade17e41f283e31afe31646bb91710ae20d041f887c0a40f0a8c9039210a79f35d40ba8d64a79b4f349e78d68a79b079c06283e90b0a4f340d653cfa7b2316270dc25d0487079c4604007800e05e40b68d751ad24f3c12781e70ff9001e1e793e308820134121805f011a1bc47f9875d27d2386c2e28d6d19da0ac46b284bd000e1fc270dc05f0486110402693e30de21d741e78e1aa7d301349f186f10eba0f3c2e18e1b9c363592101c24304053f7e2e18fdf1ada093414893b90c4217c27efc5c30b8a3f7c6c141e783ce31629f3cd6b03d635c29f2c77908cd079e0f387bf8f7e35b29f1c0b918b14f5e62c87bf83da35aa36dc3c7212118f617286da8c674f2c6ba43c18bbe078a0f3cc5903ce360c6b581f10c7a35c20f3d16527b235a49eb804702f605fc0be8d651ace36046ba81e71ae635b49f193e5049201740b280a70de21efc3de84b5097a18cc6bc85c30781079e0818d691ae601240f393e5817235f270dc4bd0759079e0be8d75049205fc6c0844302f6359c02e8165014a0234378873f0f7a4f8c31985c303ce463c1588e1b1add4f8e05286451fc235c43238d7c8c7b029c05286550bb218f2002c0051ade0ebc2e1918ea7c30ac40f053df830a0c4a226c44d078546a612e88a9089a008c05540038b8635f41298d6f00be09346b8825b1b06012411a80bf086e191c3c940018002000c8d44fe38c8e3f8a9eecd69020631629edcc59018a040c6b453d9820635929ebc4371af94f560958d66a7a7017c12086eaa7a3113c31f53cf864235ca9e6c32b1ae54f2e1618d72a79307ac6b553c7886635f29e2c0bf1af942a60f88d6a8bab42a426f45cf8baa173a9e1c3e311513ea69e18d45079e3ea29e1c3c7079635629e0c5010a0e2f629dfcaad16b60bcc58653bd899e132433e53bb93e24b4e4e282f313b538e671a85711c7137467658cc7020e38ba6c6c107021a043c6e84215842a085c1098d8c842b361c10a8e3e9ce3283c7384ef98d2e1362778c54725a53bbe2a984229047208c6934237846e3bbc11d8ef0846f08dc1208ef8922f17942f94773922e307a1f8c7730eca0fc29dcd18f0461001e00383a6a76f3abc9dace4b020633d29d8c1e305a545065488af305e62cfa5a4cafb15360bcc5a4501596420bb4172894091771a9456c413d827a3612450c47b23f5206e22e857c902f11c427384929027187c9d8480f81c6124a16fcfc3202a0b7a0adc6bd2281005e03180651d26005c0ad880f0a7614f429b88a1103622ea407c8130a7214cc407881b102d4ece2889122a763153c1c7842aa75f0e2468550ad80c6019c8564ef78a2230f200bce93002e018c011801f001e008407785471ded4eb610b82151bf548662a086baa07f01b420a4e5f9d86040c72f4e0d81fe3832475c43911d5319e04d8099061d047629b82e90d4a064490c411b8236047481f4c6598ca4eb4630821318cd4eb610a821719b932962a0852c9937329464d53ab8eba4d8a632cc6519b6086c68253a9890614ba9d3c3a10851118e2a7838f08c644729d2c6a30c1214f43b553a3a74625242998944a74714dc29d8ae8a1df009c24490ef21d743ac2934b35966a14dc4ad51ffa3fe373a9d0c5350a7a25229cfc231273b030c042539b8d461814902539985de14dc3b5539786da373a9cac60d0c9516460d18590a72711e40055391a07a16ca3aac7550e9d3fb63038fec8343)) (q (ReplayFast.packedGroup 6 0x3ffa83fc0f90ae141f607c8e80a0c31a3c988505f8aa2342a82cc1d903ed01de03b80c685ff05fc17f47078c1e1c1a822c19709f6475a81dc2990e2d3ffe14d90189fe71a0c8894fe18d824a12260c4c10d353f7e8b4869c9f930d7c8bd4fb18a72478a226c68308993bc607c84e91bbd3b9607191988b2315342c84ecf8b36499a756c2ef0c221c42755c4f525193a860e78c609d3f18748784e9d8a76038c36bc6d7102d39ce35e854b0b25096e12d8fb085831afc1604e6b986630e43148c369cbf397c6924e539d9e39ac0818d309c7b181c30a89ea9c3715ac778472b85de01b429e872b0445384e2d6820e9bb317b40e24dd18a022f5a10dc05f20c1085610d82151b15360e23e850b0abe439c1a684d69b0303e415e4d7f849e0a44049914a9afb0c2c7af4d7b8d4a0a6c38b4d798f8a1e949334d778092011c08a426d89da09b26bacb97170e13b45c14d73a01e41126b8cae708b62b626b7c535241124fe23886892331113e22792ea8caf077c0e446518cae194435d45d98bb24cda488c93f12260b94488493f85d60b9c49f4d6d85de0bb44f249d985de0ba44ec4d6b80a23b926a0cd43080235026b4c8fb1ce5086e03582151c7a086c729402d805a00d401b8ce29acf435c1dd4d65802600940774d0181d2039446a4ca78082413a640c0c1011131663529320988b151421646cb85e62c8208fc05d036a1b2c08f48eb80c223aa0e0c1fd0381310e38886650b652f6e1b69264979f03648414983853a3ffc93d48c18c26182461348978c3a31723fcd10b036d1fc606087eb807a02123dfd0d7077d1d967db8b2084071ae4101913505591d0696a867c8ac7158c778472589f248122c1c7250b0633140f68eac8b0707c42c147259d4232fc0f78e9c8e3f49ac2da47198d4a0ba4902470788ba192237dc61b0d7a3f2237ccd010aea33f237bc2f3031a0682273c69109ce4b72377d2d505590e461b6813684730e4411c46d18cca3f42319c18d1d55178e331865f0a76444a2b8c6a102221bfc3ef41f9839e185413585b50da21eac3a5871f20ea043c0fc444d8a76113225fc27326f912e628784dc889b038c8894419948628b422e8a0887e310641f885010a0e2f3a224c50117b51116034844722f90fce35a833487e310645fe841909f62f521d4ce13075237640868c9e8753041c0808c8085ff3fdc2b642cd8ce619ec16642c1850e0cd212dcfa907aa353a129d1ab1ba1090e23d937284070e0c1ca84a925a107a615080e50559079e177861700da14f44c141c18c0a48d20dbc6210b8103de238836d0a72124206dc2eb23e1032607682ac803f188c95d4003852244441464001800635c462c80db0001001e2e183ac800b0d2c1dd40018002000e8548c58800335c40008d7d27ae35b412685df01ed00060008c5903ce000c6b78067213a1efa001cd79000e35f406480031ada00146b240039af2001c62c8d7d000635ec84987570eca00040f3801f07e6360a064c0031af635e462c8d7d079e00040f380c91ada093474f801f213a0a542f588971b0503260038c5921261d5c82c81b7047e1f2483f8d83279e080c127908c800b10cc62c93e3008e35cc1908d75279e0ad49e9905f194d000e00081e700d24274001400180021ae406493d71ada1fec9dc81c10bba48c4002867c83834d2411840c998b24bfc6b9832b01910006054800105224bfc32c81c0800310bc0548c59008e00040f3821103d2196443d82271ade35ac02f81b51ae63f841908d6902c635d405a816b04821bbc392820127a907a605486bb0cb60a540e0d0cd1ae5001e0018d7d0b86463c6b781e703d2360c1268e9f038235e462c80071b023f7c32c824327724bfa121d31f19d907a632a86388383093407b8d7c837340bc0f1412388660f1c3f540f783820f0206dc0c501934f646b4401f84b6176474f400986964f0a002c2c11ae5000606d8d79278e0004001d3d71ad900060008d810006094c6b7825b1b06017c1f8824d1ae24f146b2804904b235d40ba86f10ed200246b380db1af2148c1f98d7a8007000c6be80db1af23594064802518b20f3c22685c3075a1d6c7f981e1056218c431940039afa00046c080091ace036c6bc8d6507e2009407b8c590a4635ec00287c8800300940008d6d000609649f080011ada35940bb80db1af212f41f880c9214e1cbc02f8444800b170c0f140039aea036c6bc80c91aca000c3f886fb0eba1bdc0008d6d02ee12f402483f1214e1cbc9e98004800700046b682b11aca05dc01281e500060782000cd6500020ad40918d748003036c6bc801f1b0617146b28177097a0fc406490a700021cba091d3c91ae2036c6bc801f1b06171409181e7056223046b9412381b635e46b280c90496093c6b78d75056a1be43f8401fa79235c46b2817701b635e425e83f10192079c12890a702461cbc00f82b1056a35a46ba83270611048e012805f041e35ba00fd3c91ae2429c6b2817701b635e425e83f101921cbc9a682b1056a386c6ba4009824635b49f380091b06359400c801f03ce094485393db0012360c6b2816f00ba036c6bc804907e210bc224844f0de235ec6c08d7d0eba0d1425e8571074d00260918d6d27ce00240918d6d1aca093c6ba82b5214e06e2004d0a7024635b49f38d65024635b40dc8d73056a35d400482428373) (ReplayFast.packedGroup 6 0x39240838eff03da3cc2724c04f1c7e07b4724489398ca36b40838214911b18a490843a788660e9a3c7c0eb0a29155e2ab878f0eb242441d384730929222e01788990a36153435e86fb1042222c449888d2229397e31090d89b9706347714dc99dba200a5d7c1891c61227644e85eb11e904066c68c95020231e2324c0eb0c912d2602781f103d633fa432c6870c0a18a47ef48538102188c11947f78c263bea2c3c5ed073d113e1729286861339b446383090b0e34ec8ce804f276e221c050809f0fee397c18892d711ea17142278e528fef013c17882cb0fed161e44380191cda00341848ded01de094c2aa85870a2a37249578dcb1cbe1fde43482f310e5161e2aa85870f27014402787932255161e1848887214a094c28788e5032e331c29984e1121237b4070910f0afa02e47178177096a467421f804f276e028404f83111cbe091415a87f70d421cbc3eb877f01950c26484830910a6061c4438f0101f22362184c8530562027c04881a7061205240d6854d1cda429405180a100a2013c28791610b0e0c441f486bb0b7e0e7c37d91810c7e3a5c42dc501118d214e04f8091034e0c240a481ad0a9a39b485280a30142014402788530a1e45842c383e90d7616fc1cf86fb230218fc18792af1d2e140442b4853813e02440d3830902a603840d681871cda221c86591b110b6215c542869b08e21f5c3f0877f0e96205c24a853906be214c71286fb105a22144324309813e02440d68187214a0ea4813850f10d2221c04f80a1061224247808baf01f22d22780d19b10e539b6852809f012239b40d681a70a2203ac1d44e6da14a221c051809f04a637b48ce850d0a2203ac47281971c5e39b446b84bd0ada34ea736c8e5032e38bc12984e1233a013c9db80a31cda3c04165910505e21a1434d90e10fc234ec3a584bd06360bb440a4f01a3621a6c3ef879b10b6200c25e902a9cdb03e415a881505da3b8a45fc0eb117e4da245ecf091e01229e028804f1cd9223645388bd111939b69a58e6ca6e7013c66f4f098b8a3c22975c6bd0cb934a62a48d28a5bb013c16b829d271d495e0f88cfea46b15249d951b18d121a2c42d50db85ce0ba4493504d85ce0ba448a4faf84aa494a7a8c9b105de24aa324c5510965102631484090c913b7629d80e3102d3a3620080ac9d0341b41154e7f80ca3b72396c72d21b51d562058037078e1c4e19f81230eaa0dd2220c71314890eb622083ac9c6f1a5c26d8e9b0cf638da737c26b04ee290a6dbc6810d062fa2030c6892469017e02f805b00c236da6d3c0b3017a369a71cc5110a9212ca718c33f1c6138de8d892569c630134220904c8ae7155471885731c7138c674085751c6d364e33e8d698916122401548fb91f635a46c9840b1cfd389631181ae9c4710cc21b84311f5d38362cb817f0b1905c620f8e6e82d31a1c7a8416782ce05bc0b481751d19059e706816702e238c2706ce251c452ebe7068d2492fb4b744be8537175d43b636d90ed21c538160338e04a4f706048745147a4f62552204c40907fe17ea4c5d2eb1fc915ae094856b227925fe4c5853b0a7225fa88bc2ef13992a1654284e90a022a62542ca8509ea2a3a7f1c4371fc5428e5fd84fb18393afe1bc90a8887310e48518ebe9cfb39f429b91168e3f0bac30a826b039e1c7a3b0c53906da451c1c8442988521d842114db58b3636d29b8cd670bc94d36340860d18b13fb63408fec8e6f0bcc39b9286a6731414905533788ba193299acbf10c122e7a990c99f09f22632988c5a5036d4bfe2d19266a5f3041463a52f38c1e18345dd52eba5be3a6a93dd27b12d54b9623d913ea5c3142c8588854a2b714dc8ad52dd8a6a14f44cd52bb987209dc5b252ad852a08aa943c2f305c14a164c6853717c549ee179893c966b2cd429d853312bd49de5fc8533183549c65ce8605173d43fe28090fe9f03181c5e34b4f9f022d3a935c197031a2522559cc350c0e30a2554caa90c0e2aca932c24504823c7a837d06f169e06344cc4877805e21da92ec957032e25b292ad00d0abe4c6c2c950b1a01a157c85852538cea19ec94848f391e64c6c2c75247a1d614b291ac68b153548c62a790c2a45f1a4455e52118c22491a7d8c6131f6143be1fb90eea1b7182c86d52098a824cd28b2c02522c947762889030a1ef14dc87b4439887247722c8c6c10b21225e35f88968db710cc36d51ef8c46406a112c225245d478e2a79276a1ab186c86a51d1850e4ce2894c50d225146ae30e92f8a20f150c88347f182a61fc26cdc05b1b3545f623d9370a03f008c80f517b8d0e4ab2337c6830cdd15a62418568a23f187488f51698c0e47ba87ac61724a925de30c8976a16f0bac87a45c98d121722230c04908c112de25b8589216d459600892e0a26b14e493851138c22494a860c61124b942d608092f2a153151497250a78a964a1a7d4c60721693e9615192109f470d2c1aa84b09a9b3fac2144d3f818239ba65dc4c90f991e4e3398cba879305e43c9425b84b63ea41e883cd0792350a12dc25b1a7e0f5c1e98d4c9a7f3e8c1ec8d3e84b7096c7d24f8ba3a23e2a3dfc6710cf21efa84ec54b2127187c1c38422a0df063c0cb89649df714d41b684f9270135be2838efb20551e662818d6f0f2e1e643d187d920de36d27f8cff10d41206e29a881aa11b187486c508385e6))) (q (q (ReplayFast.packedGroup 6 0x3bc2c3858926460c4c98e401b8a82006a0e6c827100220644019279103d006e080802f0d8202840488051003a003400d86bb0df6208404382090bd619642d79373039a0e7c1f4835f04ca0a9c250867d0d0a224c422883f22ea210a132c26505590736080802f0d821aec37d8659001a006c05082090122021c22a850f0a22073407084b70612200407188388613319407f8214839b003400d80a104120244043802f009e006418480ef0346160c0e68845105a20ec41c88370a72139a184c04f0612155c63e81eb18fd155e0f681f11c01115698f802e820300bc08082d5020200bc36085570e5e1aec31084548e5f00bc0808019001a15242a680ef2645155e0508091009e202a22ad2fd01460284028804f0c7e4b2c2f84101820221a2229c50101c61d82184c04f1bf231ec0f78dfa82df14f4670416d80a2013c14984551e59043607782ac820304042aa810d09c2143c28889090d163f0c3ea878911b2401c463410d88a6043442d8908821b04349ac802e821b114c0b78101005e05b4048805103463f741f4835f0b7e043439788d7119e1a2c184869c821b01441f485bf005e0cac0508019001a006c077839f236e188c210810d04120ab4632867b0cea136c41d445382de0404017816d01420244028804f02e60ad40d18fdd07d20d7c2df85f108a63a6c9e890f288a7235c4678fc306133f3c3fe42b5809e160c9aa8b49263105ce017832b064246ec8e48ca9056a34e20b7c16d005e013c07c845302da00bc36084f509d223142a4816f0656165a0b7c0f9009e05bc0b98e4882df013c0b7410182da00bc360830922c2155c08088d68deb3b8c6544557a2c200bc02788d909ea03e4229cca92392393a184c4e10a1e1444184868b08a622e4017809f0032348440a853b01c646642378541025614a2229c4e11f861f5c3bf85110a1e00bc36080a3013e024400e8019001a03e41f38d2101de150435d84530c46020c15684250cf643a48b844538146024400e800d08a602141fd88fa8613143c0b688d701f21444462802f009e006400685570612348441380ef0b23038c6ea45578a2223140178019001a348441380ef01c631d2184c1ef1c9200bc195802f0d8215042c9416d809e1bd42878511061205b42c888d6861300bc36080a10122014400c800d0b0a15fc6f680ef22320cec35d82910c420aa49b6867b0cea19e416485f082db13847e185110a1e0f1402785910fbe1bfc3eb877f0ade014445c88070aae05b41848e63056a20320b6c0f51cd205b40884557805e03840718ded03462052184c56f005e006400685571c2a0c2469d480d805e4674453832720ed201e028804f1c963cdc67a8f3f01ea03fc2abc43f0aad1bd6484802f0d820284048804f003200341d482530dea068c07785490d761cbc43187d70f46201c310880b8522337a403c051119e1ff41af83e88ffb373c469472f8a921c169d78ddb0be11bd6027859181f2392c64f81ed1c8112ee1e58ed8896f00bc048800d109a18ec37d80868613068c077427589d24712132c67b1879043e00c800d01f2038c0778dde820300bc2c888270032003469488c501de038c778402f805e0c2496e80a1013e0c3a07dc277272900be07d88870202043c2f98265005e06340cb88e50a2218ec37d8811104e207440c9121101900be4848101005e09d4343889c84eb0c2407d84e10d421f843a5810104ca187416b829d110e013c13a82610cb641ec18e82ed05ca0bc41698697100e18ec86c851484eb027c048804f04ea069c2c14453913e228c76e880c851b150c89742758202099404f8091009e18ec0d6858284cb0c2407d81010146028404f8091009e007414682650b0606b40d385850b1220f435d87d323b2052429542658202221c0cb88e501f6043c2f98511001a006c04880a1051a13843e986fb0412038404381cd107e20e441b87610b3621020e6c21502063192087c10101f6138401788870bda186444c88950d421f843a5810f106a41d40c688772236202a087c887061203ec01785ed1132138435087e10e96186402787d3096e043c2c18261063e23a417684a51116202a087c887031a21dc31d880a820323d4482888704ee242443288fc81f703ec18480a1013e043c6758b490202347a087c10f0612028404f81ef1cda04066568100821f03ec050809f009e46ec77687fd16923cc207dc0a1013e043c3fe80fb1cda07bc0f891b481f70284087809f0ffa013c07d816f993a114c64c40fb8142043c04f81cd0ffa02440d38153029204b44438051009e011407d8cf319f232cc63191b504ea099402e816f215e1b743738433112103ee050810f013e07343fe8091034e0524096830900a21cbc0f58d19196e12ec07d82b1056a40dc68a40fb819e05bc07d86f50e0a0482397c0a1021e027c0e687fd061202440d38149110e01446728cdd196212ec13a826500ba05bc06782d705621cbc2198ce8839b028404f91b7021a1ff48de81eb237d0436086810703da374a087c101009e160c9aa810f020a4c640f58c988203040485281cd0bda448c91a854b073d04068528309110e027c0488051009e23940d681971df6141c27d81010b06073432c83e9118a12a44744efb910e23940cb809f012206b466991bb03da3a9a771c04f26ba397274bccc51c5a041c75e4e6d809e) (ReplayFast.packedGroup 6 0x219e0d18fe090bf2b4c1728b188d97217c52e885f0d962afa42fcad905e629da42dc1c70419215e86b87cc909314dc670484588f6202a421c097014e069a420c163007e0a5a41fd319107e3a9c0838e28907f4c6465f483d820607b4751483b9b1e390410b8e54880b101441cc83908020ffc6df48399f06102c6e0409181223bac1ff840b18dd10166e18f91080a3e1207ec55101f920de9aa8ebc8c7b07f431e483581860a5213ac275157e0bac4e4482981d620a2416c6770cf64dc20cdc099014a066a414c67b24d9209e6b282ac90471a24670481f8186022238fc06d0e3d00360068e04903b003471b4819801a364a40ac00d1ad11bbe00686ee8ff300343fc4445801a1112408c00d179d203600688d49017003493f4807801a3402101c00d04051d060068740900700344c14801801a35ca3ffc00d23511ff60068f7e8fef003488547cb801a4b123d7c00d25611eae00690408ad300342b44793801a3bca3c7c00d26151d6e00692d48e5f00347c9472d801a4b42382c00d24411c0e00688e08df300346c846f5801a407a36fc00d22fd1b6e00691588cd7003485045cd801a3fa22c3c00d201d02ae00680aa805700340154481801a12022bdc7b70f5d15de176818d063d15ce14d903c83370034053819a8aaf07ec1308d94884f16746bd412185364a1c17986d9084e0c6c067813302421c0c29f41378a720db43fb86610cc6217c09b44f79f623a3a25bc35f19550b6e28082da88c3185430389f888af140422643ab85320aa21a3c3471f690e9e31192a4868f1cb43d54309a4962dca16dcfb120850ad6173871084eb0b9c17289dc84db1a1c670420185d245ea0ebc08b1a0e00f425841d58a0e2e1a0e6cfb10f8503de1c8905301ed05e63e5870682e7186c0d7406f82f605240d34035806a085c0da806f20e20802087c4bd21d9040600680e909ed028e006808110a60a041448553229a058473f80a187ea007a04fc0c51d4902466a08c6a80a30f2c7a2404f8a6e4652017c4f520fd007632f86672331006e30f90bc80331b0482b400da14a0064006801b11ca00bc13687d70efe13b425a801d0a86145402788570a8e3722027c0f91cce05cc37a4019801a00bc00e801b10ce239427784b50a86151c4628515021e209a006c909005e0074298801b11ca024400c800d11b221a4283869f0fae1f7c3bf879b00a215548b0850d118e15142a38085116603bc027882880a3141c81585471051013e0c780e30afa0b6c000402f805e0b548829313121200bc16a92d72646007400d88e509da038447a90290fae1dfc3dd88c7094a12a4027404588e235ea00ec0910036027c022801d00a222fc0d48d0b11ca028c04f856d02f20402028c01d008a006c1f3809f0122094c07e81a8809f01441f4401d808a0074050801b009e0f9c051809f003215b423e88f9096203ac095404f8122006c04f804501fa06a400e80a111ca028c2b6804e81fb03ac881867b0959013e01782d5009e21a42b980f901fa141c46b404f809e07540e68f1b1abe07b47a741d5809e3aa466a81ed1d6907362bb81051d0502862868704803b00bc16a804500362394051809f0122013c00e86bf0bda444470e865923b2028493a80eb035207340c785828143028c04f856d220d011600d809f012201140d4801b0142145400d80a107e2011400c800d01de37da0bcc04f02f207b49db41799d463c1c2ba8f028203331c69785751a5502860228019001a028407782ad00a20ada050c555008a006c47288291ade2422022c8c700362424050804511ca14cc2838187005e21a4080857b221e03849914101805e0144027855502021e4c34b912b0646223a080c02f00a2145446c82d51f19011600d88e50a66242428380a1030e1a2c7e1930d0fae1f743ea87df0efe1c74398879b0afa21cc14d82fb0202011407ac0f502f21b62080c8e50a66014428a88d907d20d7c13a4045896a1ffc21a855500a201142ae84830f22137c046869300aa02fc82c88f481fb05cc15a40a1820221a4050801b02020c2428a84b5009e4edc0ea81d903ae4674096801b11ca0f1402283e71046399419f83ab08661d5c3ac86df1c3203f40ca818b23c903f66f68e2f198e368402a8053029e118474540a1803604041848515096a138447283c500a2013c05088e3121221a44638fc30d1614cc3eb87dd0faa1f7c3bf87b30e621e6c1d386270af243cc47a81d901fa173422b8e2b1d6a15f407a834727d21d6a22bc04f08ae040c37c4457809e39442ba8e4c874f3f0c3ea87310fba1ecc3eb85330d1619fc02883a703b223d434984558906137a1d3c77f00a203f493388f50d26137c2378d7b10e503f602786690cd6124c15e80fd01fe3302050c01b11ca040418484e10a2a155448484b5078a0284434416d864a1aea050c68b118e14cc80183a7261a062c0ca87ff1f861f7c3cd87d50e621f5c3bf802f0142027c022831310e60bec3758759068e1154866816c88ab1a9401786030d6a481419c82e710920a1c7eb89051a9622ca1d3c02f08a2115c4598905073f186c88842fb8536075c17d82b8868f1b6c1d3834709210c26129801b11ca0c2428384fb11890c2615a817310d1040600d802f26460b5488286970f1e094a00dc02f0d82040400d8e1d005e18740ad80a1013e0064006854d0a96)) (q (ReplayFast.packedGroup 6 0x11525d2cba5093138065e5853917f12e9624a853908e22e926a0c55f21ce35041fd4bdf8a2244e481892091b7e0dec1fd49a78d3641ec3eb82610e12469411949399272269c4928967191e25425cec4830abe461a581c0e1051925ee58189870a7225ea581c53b0a7a2e72550c4f51529266e0c7857c9313266c4c4853717bd266e299853b133504865508b5102422c0a6c7c50d224d2b2e56582eb05ca274a56ecaeb0a722b7263acd8f18e92f965a58533166d2616700898494232a245f28a11191e2cda74dc931166a46cc9d14a978d0e2a5a513c507144d3a3e07592749d1714045f54b118a022fba4c2cb111309367e2838c1098f731ec6cf89609d073a0c49082e913a53a0e17782e7129939fe4d2935f17dd39b617789da821b009c00a810c9cd343ec26e4e65a4f6060489d82aa9cc703ac45f82ab1cab0e2c1bd875a8a6b282c29a8a2e9ca31a4c1da850d235d393654185391521392629c8a5e9c832eec29c8bea950f42cc4f84a7994f229f429c8a8694f314d42998a789c7b2d4c2998b3e9c6f0cdc0c284de8cdf0db43374e2f8cf6136a715caa509f22a42714c2a9055e03a43ad4e1b82020ab24d9d16d260227c2400c18509b9067e04a8093012e067c1898800936326cc17582e5136126ce52482e7136524be49785370a7a29f270ace15131a14e44c04e158a7614f45d14e05a2c614ec29c89589b2324b429d8a609263364454385371261380629d853912f137ee17782e712a9322635780610d361f5c644877f238a263438c8af29bf32b9c0fe8bc69bd30bac4944ddb8c0e29026b9cfc30fc21d2c3eb8caf063235cc06d93ba8793110c1e44dd59baa26ec30389be9bab182c30a8aa696af38f45d88b569ba7182c6134827853e209a497c92f0a6a24d26e8d2151331372e1b68b309b93372453c853d1261372629d8539125d2a5e344868b152d1db63b6841285c3157c17046ed8dda08b26e1c5a50d2611ec285917d25ca0e0c3a04dc1872a0e0c0154dbf969244ca5c4c9730a7a2dba4fbc8bb170e25cc9cc89fc88c311844fb860b1711369631190be9b430e0c14f88c49b3f0bbc4f34c17982e0b9417589d6982f27b41738ace971b187c80d4a2b982e2d445508a2b1ad22c0a4fdcd9f171a182c4fd4d9f8c0a18444fc4d958a7614cc4cf4d938a82491a6c8c53b2399363e17282eb13a135ce5ad8c27146e2c346b4c1fd05bd3506421858e9a5f08c411680c30fd532ce8c78cb29a2b035c0774d01a4e2183c99a4cf9890e32c2679c48109551eae70485a90f55337687390fb118d335666a8bdf0a6a2e7a66ac53324893306280850717bd32fe28790e724120fea65bc621046532b62d38cac9967078c126822c99631a5c9514915a4ba255c83a8914995b16a44624c9f8b4e262a63fc24d26a531f680580d698f70bac176891e97a3140427a8bd098eb279c1738ac8959727a41738aca9057063c177882a9737184c98a452f902a14ba488c40d043d238648888e105d20bbc4e34b118a7a2e6a51dca3b05ce2c42637c47b09bd318e47c844716912ffe0cc8547024a36925e7c4831c352d2623e8543248e03542964b19934628dc0368bba95a7024c9314abf870a44ba4e4c2ed128d260e23e867c92130bb49d2490591822eea000c001275a37a247ac01311e923f602082ac91f7092411e8f6891eb0ab4474c03d223d1bd600a86f491cb19dc2d588c50959238e27a850915a9231607688c491c30bb448845e385da178a46cd36f0959235e2848b8291ab13d46e848d389ea141c5ff45e381c6178a467c2d5265d22463528890918f157c6cf472b8c2e1caa462c0e7005522e62b08d209167205440148a78d46309a183c3070155228e176935e902320448fd4485890a202a184c30916cd227e2a890ce913b01f41cd48998a023b92445d01905e221ca3a4c16f172d1b560be86d503510b862a482e08e6f0d7c365c50b25c90b86285858c83ab1504878416f94ee1a2c2fb816f03aa22ec56c8b8b12e621a43658737170e14dc1708ce08e6f1cdc2a486bf09ea4b845c1473797161a2c44b89fd1d1e1e8c9c38b908d9725cc5c5868b0d7e2dec29d86cb1cf61c64301861320362dba365cb7b171614044b98b7b0d163a3c29d877f01c612641b686fb16dd05be0ea85f70d9629dc80a867f11762b645c58973164205bc5c3915b05c3181c5c8416f964225cc34588bb05c2138439b818711162dbc309816e8e6f0c6c39b874911321f647e38b8291171af4445489982324032445c54b0b2d0b864b98dcb16410756170888b03aa19fc56c8b8b14ee2e44345859d0d361f5c6bd846f0aa203ac258835f23fd224617391f085c30b842fb888b14ee2b645c58b9111320bc480988909133068c439931d04c227f444ac1cf068d222e17085f714ee1a2c5c58b7b0a021afc27b8b6f0c36406a170c6cb14ee222c170482981d620a461e488b95b22c844458b870a0e224e17281972155222e56c889109ea222a448c29b0db203e4445d02117050b8653b86cb05c217da26bc483253e146c26e84d7076e0e82170c68b11762b645c58b7b16420b944458e7b170e3f0c85585330fae061c902873923e2184c17089fd16de0464447c0810aa6057a445c6bd05ca22ec5c886071b5214e484d8b6e910f20a425648778d863f52439c6c120c921a656c82e912e5) (q (ReplayFast.packedGroup 6 0x35a452244c58d461a2c5158a150e4a182c26289d693431a8c4f68a2b0c161c920e0c9e1167a2ce40e08ac2931f2b0c0fe89e092f3186c77783eb150e4202495cc7519c1248617282eb139521c64ef82e715811ba67e187df0f361f5c62f86e9134225e440d8ef285bf3f0c0ffc7d70e723b92069cfc30faa1cc43eb87390d1619fc14d844f05be07fc6bd933f01a64e4a409cd6905e638cc51248058c521c1a374d1f718be36a2336c6751c5e0ec43ad45c98c0e1722317c2af231203841af8f068b9316748ff835f0b290ace34585a30c5221c415985ca8ab30bb4172892a8aaf0bb4175890e8a7f28746478af6898b0bcc719446397621a8c4f1895d217a4e649d28b4123ba2c920b4c1690aae2192099d11d102632b4231402f8536277c59281fd026600ba17bc16f098a0bdc37b8b0c85ef2a5c34d87d70fbe1bfc3f0874b098a19fc17693a50f6e1e8c7da860706c243f4176818d0c660c7c6bb82f905ee1ba49dd427185da0634319831f1aee0be417b82710426420440285fc898b25ac54b869b0fae24840b791db0d361f543c487310fae1e8c24684c51b6a263a262cde90b461a8c2b787390cfe1dac7a78947074a03e42e4866d098a18bc17c85590f1a14fa490c7391242323c4a646e984e2084c84085fd087a1ba24a7c94f1259263e4c789612106252a5a7cb4f028d437e6ce87f9036e19e40644997932e063486f8b4a847319ec11c4c9f8b4a327a09bc4f9026d43a6344922e8da3197c36841698c0a05a2397c72f2465398e4528e62a1c3151487750d9804e45926dbc67f1b6d433e11990730461233630688cc8237017408d4def8d4637ba621c681188523ae02688ea97b7184c5ed46f785ca1bda392c5330e493f8e11e8fe28da31a9c36850b78a8a4e0a5e8cbd126cd322e29c9168955314dc85b4aa79156080a3fcc8ab0ff1167e554860d0c0a2a9a2cac3a7252a16521b0c3610b3e16ca5a7d06f0c0e265c0c690df169d265e4b08197132d253e0cb8934928b010484c44fd8b6213f40b7491992320ba488b4919928a0b9c48c492392460bbc173894e949f0ba4487492393aa0ba449149c99916272452744fd8d6213f433191eca17f42fc4f082e7158542fe17582e5139903ce28486b105da0b94935894912561a8434587df23fe1bfc3cd835f06d215f44ac83d501e6038408b491b923613d485e4d6d9ada257a85ec9e305de2572566c59d15992c0e17286b10d5e2c048388137226212dc5704a4994920ba44964ac792be0ba45634a4f99162b124e7c2ed05ca24ac4a3926b160600ba4e3c18f005d26464c3881713211cbe452872e808b293c34d87d50e621f5c4d888e10d621aac33f91ff0b3a0d7c91989cf008a0b9c5618acd1589011633f8a0d13c601144e349cf91c2293c8ff835f2466167434d87d50e621f5c4d886b10d5619fc17582e5141a273c566c47125ee421a4f5d0b313d60b9c56650b385d60b944ea491b85d60bb427a891a949f1a24345922b05ca293a857c95909ee3242855cb2b05ca2b82838caed05ca2cea4acd07115820ba44ac50a5a0ee2b341748964a1432bbc1728b3ca1370b945734daf85ca2bca591c69b0fae1e8c35886af23fe36bc94c903705ca2c8a848cb5b20ff0b94586482d8ce620b283bc2ed05ca253a838c2ed05ca250a832c61d02b510b6311807f008210b2807c6930cf2403c3ad505793522adc5af86f716253f5633d82a71fa9318e87390fb1d490fee5a483fb014e44ec63150539efe4ba2821c07d0085410633e87db09424ada81ecef7106140de1b5836915b540a623d885522fa039c4055027950614f449e5007863e401c18c41ad92d614f45984017811e02640d68016824314dc29e812097e319fc2ce9175091e1b3a171d29719c104ce09982e297cf2cf4999896693432d645f388a31341285659e8a8d17e228546b48aeea03f2294809d2331caa440a807c3b70bc9237e46f8483101530f6270922d187a39d25eecbdd0a6e261a805cbeb0a76268a803c18d228d3ffe60c853317e93fa65f5853318213f867bf8f829133199c351928b113226a27eec67b1fab478c11c4fcf951214cc54e4fc79b522a7278dc29f0a6208e446284b106be3c6a11cc29f118a08e43ad4f9389c2165c1f84f8d85a20c62506c9e1139a420c5064f8597ea4d7c4d44f83a40a198c3458a9108ae24f2336c0f90cda40625e9c0f917a53dfe352865f0cce1a8c4a7889915d937466578da8975b4ba4670850724452a561af8385152a24bc8fb868b22ea48546e8853d17593bde1c5837b118a120477b4f5b80c2338254ac67f0e2233843ce86610d121a2c2d98a949e9f35a494382f3215604cc7ff891a9e371a843eb87a31e3624bc8fb91f91b9e48546e886f716013c6e35087d70f461f6433f92e91886229a259c4ab1e3612ca796c3b50d2646ba78dc47f11893c2658a82e714893c1e3588f5a9e0714447554f019e02252c17789d09e030b9c174891e9de33bc44a582ed15913bee8b9867c924b3bec4a882e712493bee17482ef13ad25e659482ed12f13bce4cb82ed16953bc617282e912c1178e33f85e326653a3e2a88e8e9dd72eec29e89a2891316ac1d9837909124d925cec50f17392ffe0498bfe9dcb2fd45798b3f191e2862771c29b27193ad61c492329d533aac5a348298a22219c4144ea58abe) (ReplayFast.packedGroup 6 0xa245ac8b4b132e25849348ecb103614dc2fb83e507ce15f41e28cc71d8e3b14029871285130b5c0fa868b0d46181c1448b3519c2238485787d3104e188c84c803d219d0a2616b801703ea1a2c34d86a30c0e1f5c3d18fb5051207440e587b721fa373c2ce847706e617da23bc6070d4619fc3b591f91d2611f48708f1b25050dce1e2848d0d161a6c3ef879b0dfe1f5439887dd061a1f5c351867f158e1f4c15480e105324cfc38b8343102625641b990950e9e272423b86c490271c1c22e881b0c5a18ac326819508f303c40f8811285132d447e08c7d12cd07d600b85f7010a07d4345869b0fae1e8c16b88130512373c1af92830cf60a6433c8045096a11e42a98dbd1c520ec49b24813802e02140fa82d7102621f42a98dbd10ff32ac1bc8e2890fb1a8c620887d24c22eec22e8c1090fb335497482e51611204e00b868b0d361f5439887d70f6e1e8c351867f0c0e16747da8dcf21fa17240e8928305321c5c1a1881324c221f427b8bf12136481243ec87d01a7420c069487d95b61174574481399aa4ba43f7c2e5214213dc57141f5802e17dc16b868b002e1a8c73181f518461bdc5f2892a8def398c345869b0fba1ecc3eb87a31f6a47846bb89ed106638a4934848913d107d65ad82d71cc61a2c34d87d70f6e172441e8b3e805f2cf427b8b2c802f0b5c00b802f05ee07d437b82ed0d161a6c3f0874b031a18cc83a92d28def1a2c34d87d70e721bdc64789548def0bdc49441f58d161a6c3eb877f0fbe1bfc16b8017005e0bdc37b81f512d61fbc409860b0d46238434592fb167d204e4ee89e100ae14ec0718edd0932045c4f18367030e157c73989de8fdf0b5c00b802f0dee0bdc0fa861902b507d6345869b0fba1c7416b81ab0fde146c76585e703ea063c58e821980ae34b20fac68b0d46257c489895712b6258c305805703b24164392821903e91fbe4b5868b0d361f7c3cd86a30f76182c177813323f24ba23ddc9e513ba063c959813313bd1bde2f6801685ef22ac3e991890552368417b43f987061d6a1e1c50b1a590566751826103d608b49a48eae805f376400bc68b002e1a6c3f0874b005e05645ad83c3129635a448f43c38dee063483a89d082b30ae40ac42f78fa6209c474909882b3005c01781590d161a6c3f0874b132e3bc49df831a82b3056415cc6bd0a8238720acc87d10fe22044b0868b0d361f7c3cd86ff0faa1cc43eb864505ae19fc4cb8b4b1ade14dc2be84351de22b249d2829b05f62ca407a815901c2038c1558fdd166d056608b933901721fba017c68b002e1a6c3eb873905ae00bc0ac91a1051231d4351911b0df6180c6d48add1ad2284429c8a0285131a2c34d87e10e9631d440989d125862bf20acc63b002e00bc042868b0d361f843a587df0f361f5c3bf87390c3a4a0c3e99151053e03845758afd223e41143dd814f02b2155489e8af684e332ac3c9801e810b0b5c8d0402f96b6005e34586a30c0e0ae4042802f1f8647fc93787d70fc20d7c3db874b11c236a400b82710d7a0a2430d90d507d649f4313865d04c2401a144c1cf1206228c7db89fe84e319ac9d1401785720b5c34591ff06be005c365828902de0fe413842898d96144491a883107d2210c23f85eb078509c615c80850d1600bc93788e11f861f5439887d70e721a8c3038da923fe0d7c00b86cb1e9e1f843a587df0dfe1edc3d1864502de0bdc94c85c3128609c44e540178d46181c01782b9010a1a2c93788e11b52005c335828921c208e4941466b9f861f843a587d50e621a2c17992db03d60c62144d3a1039e272a017c0850572181c34586a30d361f5c3d187b71f6a373c1af88e1062e31f4144802f1aee43541f5908126be263a1fcd0d51fd63e2c1e383cb1a5500be345869b0fae1e8c6e7835f1f6a1a8c30388e1062e31f414486cb0d7a1edc39c867f25d24e941468b4901c203b41f5927d0c4e00bc30d8173241a1972017c02f15810c5e0e789128513073c4f2408585720b5c3e982a9053e0a8488f8063007a00ac14490e101090a2630e809505120b7e929822c8573181c34586a305ae0ae47e187d525060a6418b83f90df619ac34591ff06be22fc16f40459f861f54398868b24de181c35180451b522fc40e78a0c87f31a2c15c92830cea19ec18b885b23fe0a6416b835f117e0fe425a84790aa6186c21590a91c5111e634591ff1f861f5c33f86a30b3a1c5c1a187d50c0e11e4335c4f717e224846d444799f861f5c3db90fd0d1647fc937803b0b3a034c0e789cc87f31a2c8ff8fc30fae19fc351859d0e2e0d0c3ea8731267e1edc87e926f0076181c16b8515008a399c7ab8da901a206d45f8800b01f211e218bc68b05724a0c14f86790fa60b5c8ff835f117e3f0c3f0874b0fae1edc39c861d0b924544856863b223e40dc714815302b21d2435d830b062e14541d891e707d60fe48408bcf03f619ac11642b98d160b5c34d82b90fae1e8c3db8fb5234225e46bbc1cf13c213dc4ef49799b9e0d7c4bc42b985ae1a2c8d0859d0c0e1a6c3eb87a30f6e373c1af92830fa6165414c829f223e054c185868b0d361f5439882b9228220f627b8b3085730ae415d883d1a4931f629b92e897630b5c7554b25a3de3722581c59514bd0076071853b003a4d7a515cfff1ba1289663e80ee943b2c0c5834a158c1618144f649d7962a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1143e991891c522984070835f0702392424c402f8b3a181c16b86a10fae1e8c3db87d32342373c0708a6106be1d84581401781a61a2c34d87e10e96048c00b812104ee2384803401d8eb60aa200bc1230c0a034c01780170d161a6c3eb873902420454470896b003a3b9208ac28f0d161a6c3ef86ff05ae09d415985f512d60f7c345883313ba370c02b89e301f2044c08a813902764e6a159c5490d161a6c3ee87b30a220e249d7913f1e0617a4733846f05662d1213ac6050d161a6c3f0874b0fbe1e6c3ee87b30fae1a8c33f926904ea0b8c3dd939916a50b8e48a891312be117c889427584ea17a417142f9831e2792171cb4d273227a213ac5e912c5048e09180d3002e0484345869b0fc21d2c3eb8739127211042bb41898b4a2282091c0d3002e04843d8802f0d161a6c3ef86ff0fae1ce43518967142a27b463e8b5117ce0b5c0918b1f00ae0f0c5a380f9022604540978ee3159d048e2a48511275e3aa2090c0d3005e0b5c079c0f30fa625148c440f391561f4c8c48da10551034e01780170d161a6c3f0874b0fba0c343d987d70e521a8c16b80f3024215bc06981230c0a09d4147827724d249843258f650c5a18ac0c482e30bd20be4175888516fa45bc896827b0756226c5bd93630a724f9217cc3ab13f90b8e2fa88f7078a0f941f38d131ec63d8402a8e3083130be40c4831c84eb034c0918605005e1a2c34d87e10e961f5c39c82d70c42498445591891c5245441be83811ae1048e069801713ae034c09080f3005e005c345869b0fc21d2c3eb877f0e720b5c31088ab0fa6462471482a922a203841af83810cea048c57740d3824203cc01780170d161a6c3ee87b305ae034c1478b6324d209d417185f5062e0f7e1378b210757015c68943178d260b5c4198e29076e3a92171c50f0bd23d9413789e884eb09d42f4851705c509d65a289e901f209bc72c40d3805e1a2c34d87dd0ebe0b5c13a88ab231238a41af838106fa034a13ac017005e0484079868b0d361f5c3bf82d7167a220c3e991891c520aa4070835f070219d4091cc6317490486079802f002e1a2c34d87e10e961f7418687b305ae0484091828f062e181413b92690c963d94316851b07ca17a41e283e704ea3d8c47b8f6106e709ec5d7831e862f005c60b84c482471a2c34d87e10e961f5c39c82d70c4222ac8c48e29055245441a5834f06fa19d428d84db1a5a2ec402b8ad4824303cc01780170d161a6c3ee87b305ae0484147812324d20c5c13a939b0a6236f47148fdb16ba1a4c2f48343876e0cfe28d84da84eb0b5c56585e90a36086413a431785ae1454171cbb11eca09bc4f14123967a305c4d041218d161a6c3eb877f0d460b5c0908605024622ac8c48e2905520df41a582898cea146c71741238d160b5c28a8bb116662d04317872482432cf45a887d3231214cc7e4409f90a6027c1d340f3805e0b5c02240d396422cc402b845b07bd011645f88a5070638a2017c017005e0114069868b0d361f843a581210d161a8c4b08b3716b214ec3028ef119c1034e022802f01e6005c069868b0d361f843a58121985209dc2bb89a281a71a2c34d87dd0f6604845ac926916a90116022868b0d3600bc07980170fc21d2c16b828901a60cfc09140d38c0e1a8c7e08da90756034a144c0450d161a6c3eb87a31f6a00bc07982d70512073c19f939b0a62381417183170a762782171c2e30fa50cfe47090af0fa6152c171c42d21310a260228607005e005c3518b3d12ce14ec7e082e2824709dc803404581e61a2c34d87d70f46373c00b835f08fa20c42fb402f808a00bc345869b0fc21d2c091909104ee4efc18c4123808a005c61440458d161a6c3eb82d705520a648d0802f01e6005c3db812304ee0a242e4828f008a3d9428785f6851300bc00b86070d161a6c3eb87a305ae468415482990246498413b8dcf0fc21d2c3ea86a3051236a418c8bf1080e0bcc56d4289805e1a2c16b91a105ca36bc0fac4f715cd048e303868b0d361f5c3db86a301a6481460b85c90fdd034e345869b0fae1e8c6e7867f0d46167438b83431f6a00ec3db90fd0faa1cc45f880d315dd00be0178b5a82430b5c0908b431e0617da090ce510bed00be345869b0fae181c00b87d50d460b5c33f91a105520a64017876b17e22cfa017c68b0d361f5c3d18fb505ae468415482990fba1ecc0e7802f24d20a7c33c86750cf61f4c6e7835f0b3a181c3db81210b2a1bdc27e90be82431a2c34d87d70faa1cc43d18dcf06be1edc591816f107a21e45618b3902020ecc1ae83eb24fa420431382d9205a1792017c69b0fae1e8c6e7835f0b3a181c3db802f0b2a27b2088c46f106103ce16b801703ea06ac351828901e6265c76585f70be20f941f383c50b86331c7648ec71d8a014c091833f0eae1d441ba837707fa123437440f38d161a6c3f0874b0fbe1bfc3ee830d0fae1edc3d186a30c0e3ed46e790fd03960744079812104ee49842bb864b0c5a18ac0888e9b1b5104461728c910fa649ac4a4836501c21194078811082433f044c48da881e71a2c34d87d70f463ed46e7835f0c0e1f843a587dd0f661a8c246812104ee49a42bb80f30cd649ac18f40f385ca273c4a680f31ca205ba090c68b0d361f843a587d70e723f046d4866b02422542144c2d7002e07d40d5868b0d361f7c3cd87dd0f66) (ReplayFast.packedGroup 6 0x30bc88a8c26810b005c27a8c0b0067032c00b85011522021400b85070a1213d406584e10066034c07980db0a924ebc53b40db84861a8c49a8a71125e29f4176860901b503ce28484f509c203cc53740d394c629745328549275d00ce04280170a0e142427a80cb09c229ac069803314ee1b2c1af867f212a394491b869d22ea1f5c49b890914fd00ce3518a9d126a29c4019860705da14c406dcce10d0e3cb454f40d38a1213d4270893314de034c29e903114f5034e1768aa10c0e1a8c7ad4085802e140404280cb152100ce54e8a9314e2181c7288d0b00662a7a065c0cb01a6005c280868b03fe1a72065c0d3002e13d428485070196036c08281110a92048436593af1b05048600b80db020a238c00b80cb09c203ca088c6a309c22bd41218a0115ae0e249d7905f0a6236a417682eb1239036e06580170a0e142427a80d30d16138406d854902224ebc5904111963603ce1c4913881b71a8c4f280f30c1614c42a88d6d19c1032e00b850909c2044406d80cb034205ba065c0170d16048434e87d7020a13d406981230196238a091c7390a7d032e06580db802e1384088868b02421a743eb85070a1213d4069867f0246036c23089f681b71a8c84a8bb501b631ec8fb8fc681b71a2c34e87d70d4645d41af8d0b0a62036c6d482ed1239048e351801709c2286c916891b0c162a5489c4121802e141c28484f501a61a2c270867f0d3a1f5c3d181210222048c365835f1b9e2d6a091c4631635048658e8b41212a408c5938d6d274a257a069c01702420414069850115e504860698121002d034e09c801709c2034c455826521be368494140d3802e14240b7868b01a61a743eb87a3027219fc09182ed274a06bc365909506be373c5dd41af802e13d4601813901971a2c06582992505048e0698017020a04e427a812309c2251c0d0c6cb212a0dec6a040d3802e1424069813b1641034e00b850902de1a2c091801709ea04e4069869d0fae1e8c33f81a1274a06bc365909506be373c59441af8272005c27a868b1686032c14d8ac48343034c34e87d70f460ba456286cb06be373c77840d392ba034c4b04139802e04e40acc501187504e600b85070a1213d4091868b0cfe04e4082869d0fae0564099813b16d624244b64159970e1a2c351815915ea42548a48da90a6247dc9018d0a82b30bb44a44139802e141c28484f502461a2c5a08139163904ee1c490de827342548fc8b270c121a8c5638ce08247048c00b81050a0213840888af28247005c27081110243140459f41118aa203ac44341058d161a743ea873105ca0a6c17982bb020a0682079cb41275e2c72069c73722e9032e34e87d70d4619fc2ce91750e2e00be1af8110802f005c55b80cb005e005c83b905681971a2c34d87e10e96005c01780d301e642cc09180cb0241048e345869b0fc21d2c091907516fa065c1798b00824727544498a2881e7034c017868b0d361f843a58017216603cc090c2d116fa28f418c40f385ae005c345869b0fae1f843a5802f01a603cc8d090b30c36446c51586ad1ae609ac52040f3a34203cc0908a3116fa0bcc58341219f62281457082f316f903ce5098b7d05e62bb2069c02f0d161a6c3f0874b0fae1dfc39c801705ae034c31088ab008a1f4c8c48e2922a203841af838115da2b8429c849881a7005c01780d301e61a2c34d87e10e9630d413b8f8c81e7005c017868b0d360b5c17291a101e62c1c00b90710102188c17286b10d5e1f5c898835f035e2872079c2d7002e468401782e5160e005c345869b0fae03cc7d890aa81e7005c83840d3802e00bc31d8c19032e4b2458940cb8c32446a017cb5f002f032c35087e10e96034c00b826b16fa15dc8a34017802e00bc06980cb0aae243c9dd863281a700bc00b82d701961a843f0874b01a60a3c079812104d641d468981031cb104864e0827710ca26f42f483ab136903ce06986a10fc21d2c8d080f316fa02b49df40f3851e1a843f0874b0fba0c343eb87a3105e27044dd89b704ee373c6f2939510ca3d942fb83e5136218b41b98f6281a7034c6ec8dd481a7376435191a1138a0bac05692e91f9e2a2429c86fb14fd032e00b8a6a815b182c46d402f85ae00bc07980d3005e005c05686a10fc21d2c49e857704ee2aea056c017005e034c2ac86a10fbe1bfc3eb877f0e120844351812102464ba43038609126e2a240c6863301c63a742b88117028e032c31886f30159048e49886bd1649048630e80d30d421f843a5802f002e0b5c0ad81ab024215640ac831e824306344a740d3805e005c35182d70cfe214449680d314d21a8430287d70552292497493a514be438411c8d9081a7005c01786a305ae187417b8a670c0e034c35e815b164a29247c140d3802e0b5c01782f714ce181c49686a314ca292463e402f802e0b5c01786a10fae1dfc0698dd9008a22ac3e991891c5203841af838102421ab424c8d00824346241af86a10fae39343bf86a30cfe12646d7876a822b42140e240d3805e005c16b80d30b3e468455686a10fae1edc3d186a30b3a373c1af8595150619fc7d88a8d149a498417284070ed5034e16b861d2236468406986071559034e35180d31f9e4ba41728a5281a71a843eb87b70f461a8c2ce8dcf06be165453c92e905ca29347d88a4a805f005c16b88510d4200bc3eb8a670efe)) (q (ReplayFast.packedGroup 6 0xcdc15482af0a7e196432a93790cea19e484c910d002a17cc2f285c9077520f6413809323a24d84768452ba3a20b047d782a888970eec2258ff689ff0e5c12d445f8d3234521e1cf6f1eed0eae67f8f4707aa3d32123c4e51f5908fe11f82471a21091611f8247048a3d62028c0511159024e0498517263e13fc2fb883d00b230dc44183ab003625ec909852a87570eac1e1892308be3dfc5d6445f8bee180c9098e61072603ca1e1c4ff0d421f5c3bf83ab08be17dc2fa85a501c221f44c88e6101b6180c1e1825b05de176c5d682df18922f4c54548838bee17d42d28827036e220c00d92b9055a19d405848838a2e17dc31085f50b4a06dc0498c37104e13fc35087d70efe21f416892a71a7e37da43ec3ab06be038424c8bf48a57248c7f044fd8bb6096a22fc8bb12de2dfc4fc89fb14e62e3c177869119c104fe013801501dd037684c82ae816306dc31080dd21e1024e27e8e75107a0b54030869b0fb217dc049801b0d82209c33f86a30256484c10680b106be16fc35d853119121c42058d21300c2145c3518e610d7208240c383230656320470a8e750a2e1a6c3ef86ff0fae1dfc3ec867f11061c4402b8d0f1a8a33ac6398d391a3e045c0da82d9007604fc05842098d82165a095c62103a9024e41e812b064613f42fb85f50126209c43c820905aa07842e185171cea0c5443e8057110104ae27e8e75107a1a84095835f0bee17d404985170cfe1a8c43e845f242625d497a852a88bf17dc413820d0d421f5c3bf85bf06be01641c980f301de038406c80d508be14be3568499187d117e350835f0cfe1a8c29585311312433429691371b5a2864517845f125114ae3eb877f0fb212640b842df81c20a9c77d417192321c42095c4fd0bee17d441e8093104e39d42fa8517041a21f412d8feb0bae015c3cf40938b4a024c0db40dda54e00fc20f8171273a434c04a82de8127188404990cd196e08b489b8827041e0294054856d01ba14aa049c62100b2209c953803f083e05c489b8ffd01262b4c095852e910719fc388904d1232250476e8ad490fb39d435087d70cfe21f2440cd0f19fe32a470f8d3890fb27ec4fb483d8bee145c73a855721960aa415790990cf60a8400a80411cc2036c35c883d11e64b8c892483d855219d433d883d07e64e1491c483d907a094a43cc095014a06a2434c869240921462eb825a907b031441dc1a9014a0a4241cc5db1067435c7f78d66905f33946778c6119b233a467185c50ea917e66738cef0bf2336a409cce519d20f1c67147ef9a4617e468247bb864e1312028c05107aa0f3c7a1405180a23d223d8cc6b18e20f1c636479f9a1e35842fc8d568ec3345c1e38d188eaf0f541e58e788ea3010415746d58daa0cd239ecd5d1aaa17e46864737a27e19dc339873704b518262798a208a27152430485f684330c8c2cb405985aa0162048c4fd0a2617d42fb85a504321bdc04885db0e6f152489782a725b2359c225c44b2249024612d85a505aa1524360801b239644bc07682a701164b642ee873d0e6e1d442c9923d179a015c04847378052083439b845b17991d461958bcd08b63dc402b8df119d11cf64d58c0d14862ae45e4805700da03e462d47379e46381a39aca090e4b015c63246f78a9218262df90f08a27086436085490d7617d42fb801b239616fc28982a921960abc7f585d7053e083407686f7011620e45d38a09150203e441d45139f1618242898d2a810b129c1bf808484330864282c50509e62ff2389c2d500b21cb237bcf991f2217e47aa421984320b5428c86f70bea17dc2d2911d1f72015c6ac42198a32086237bcc0d202e2ae2379d31f22951ba633c835c8d8b231415544fd9cea145c27e8b8112e22de40718c4b0f0e1c0436282d514ea03e46ef81131aca39140f681f11c9e41ac72e46c58a2e432c2accb81251a29d227ec51709fa1b1416a8bfb181e181423890171276038c2ac8a588d8b145c2fb88270aae08347918f568cd703e455544fd8a2e26ac6068bf701c6312c3c3870104320b5455c80f909f918ce53680f916e118c613788948c5f30740c789ae8c13473c1e38d268b9302a482d459fa6da0b222acc53b0d4a0ba47f94105a312129c0824557a31214fe4a282ae88bf117c0c7805701c64c243cf811689fb015c08944c5867635fc19b44779af21c1a232c59b0ec1118e2a391ca8567337481882b288c313d4601403388fa00cc1a6852c887b455440687fc885b214c1d3824b25210d0684085fd068210f48334407952214ec49e43df839e09ac1a343c3940a284c50f923b13f10eae5ee85330a7626621b9c1cf14810c7634e87d70fb21e8c62143198da2338218bc06700c6464217bc6a51b510bce3d1877f0b6619a424b42e389f24c22168c623055a0b4433c873c85a322ac15686ef0cf23b8215dc67f0d361f5c2ce86a32076421a159cd830d9509d623d87348487439c2af8e6883ff150c9d741af838a1b0a0d0c67905420a7c2e08381072600aa09ccf53225e0e543964123812a083a090d34707d10446351859d2721041655388ab21be0ab47a983950eb503ce30f82ad1cc20e043ad40db8c3e3982069c8ab03d20ab433c829f01971be40db408584720aaa019c47d25c623e200bc033002e14045fa8085002e141c284803318322e44365835f0a92425472893af178e) (ReplayFast.packedGroup 6 0xe5a0f0c0c7005a15442a981c5072d031e063802d2466145a063c6bf018e00b4919931f1cea071435d865903271d2412d84fd0be5031e2a3802c8127117c43c81e0805b064c0498d9d005a14ac02c80c7072a0e0c1ae802a818f031c29582d50e91064e063802d0a56016416a80930e92022e257808a818f024c01686bf018e064c28285491c3a1afc2828549104248c468385090c12015c2798ba7132630040368ea08327031c1af80930a560b546ce802d0d7e01641808519094e128c24d86f7055a0a6433a86791faa111c70e885b0cb2193c683851307463fac74c8d5321d610bc2e48e27093e017c030869b08fe064c3ee804b048a36ec3af86e70e4a0f6c36e8ddd03de07b47468daa8a27196442d88f303a611fc24fc725148d11fe030869b0fae1f543d1873108fe1c948ef447f842a0af44dd8dcf137d0c06063802d0a56024c1ae830088971f1c19c435d8d7e48c400980290fe61c4c25488208603031c0498d9d0a5601646e080930a560164180802d018e36742f9835d11b24444256802b0cb20a9c44987da86bb14ac2f9802d0126031c16a86b90a9212a415686750cf211fc225835d07763fdc6fb447f86960d74225d06b0bb223421aec5e50caa20f2063c02d01260d7401484af0be616b406384e10a0a152489f867302b611fc22540c7805a0d7401480930a56004c389849f053e12bc2f985ad018e4b6432c85dd0bb60a4a24fc02d06ba127c257c61923d1127e1ae8013005a024c29580290e260a7c2f984af093e444432c825b09fb177c41e44af8be616b427e867c86bb14ac0498059005a022c2f983011b3a0d7428c84af01da0a9c41c825a86bb14ac0498059005a022c2f983011b3a152489780ed054e20340ad85f30cb220e433e85dd0527014414981b3902607ac45f408b8c32170433c85a7036500b6045802d053e00a4009852b012617dc2fa85bf0b7a1c4c25084a9094e144c282835d0cf9022e04591390125022e016829f0bee16a42fa809325b24c4404586850266138445d8b970cfe1a6c3ec89fd17122e5475689728117024c295802d0052004c389808b094e12a425085f70bea16fc2898505093b0a7c012801300b21c0c1aed0cd1125022e2fa808b06ba11fe2ef825a86bb14ac049808b005a00a42fb85f52622096c1dd87370152025c14885051079022e29585f7012604cc01680130bea4c440458e610b8616ec2d880290e260a7c24e92d90b9e17742ed81c9260a01441ae8293852622040f783cf1ed90d7602887b1105e07ac7b88d170eaa3462016c0930a560d7401644478126146425190f086bb01642fb83950706231438943018cf611fc0d9c8c50559031e0498519094a43c2016c0930a5601642fb8e61026616ec30186b9027203b41538481095619f42708685005a2e5c45d8b8910d1024607c89f4805b14ac2fa809300b217dc73086b902720a9c2dd80ed090219f42ee8685095614642708d9d107223141ae85cf067a04cc988808b0d6a170c2d882d501221a6c3ef86ff005a031c07081872415031e3ab83390b26031c0c284470db6477c632811f91022182016c75700a202ec18a832b064245e42c982450a46059c016811f105e06cc18083c79a6a0f1c69b411f87960f546fe402d90c21ec46998cb91a1220bc643802d019e04c408f488187960a4a048c091186d1b1635c85928a574c7c15780930a56209415488e31b4222042a490f101da0a7c362837f0c4a0d2c33c86750cf61b0446d88f38c9e245a471c8f311c6337a479c0931102152487886590a56220498f86c1098a024c154867b227e161415788e9a1ca23e2471c881055219ec33a931f0d82236e9bc9385066914fe29f8cf488971b04410864f0be6179422585968eaf32843ab88da8fdf1fbc68d488181264c7c15788e3110212a488886bf0cb21b5636a833a91c7024c15482af0a564c7c41288811b4217da440c51901261414154867b09561ae433c85c1263e220246dcc83194514162828d74917f34647b883c71a2d14ae049852b117e1b042a491cb0bed22fe049852b117e18842fb48bf85520a7c33a867b254e22fc1168faf252221e419948bf85520abc07686790a564e7488e85f6915b0a1c30e8e0f058205f497881a88d8b1d6c3624505a45a1412083cf3d020e392a10bce3b1c8e085c6c4489b913633f41eb8f4491370f641e98cf69127177441e453f9e6e0f3c79d451d9a8e14746a8410d9cea20f2049c10d104e4c7c04985171cea14fc195883d09ff07940f085df0bce21e43a486fb09fd14fe28b8e75104e4c7c04986bf0a7e0cd48ab92388a7f14fc98f8659221a22067d6874888bf41ac8ab8338821b145c73a8827263e024c08685e703ca117c41ec83d238633ac0f78efe907b3cc492b8eec8f7f010468a445f8a2e39d46fb8093021a0a2c98f883d104e083430c85e70f7e16f4020845e90fb33ac78c83cf1e291efe41381e51cea145c2e086790f7e0ab412d89fd23823eac43e81ed18e6085c687487d9dda36cc10b8f26821b21f428b8e75263e17cc3a48881021a024c35f83390a2e39d498f825b0bb617246b382a71bed220643e85171cea2204086cdf7054e0104086839c910321f41908827263e41ac3a4883d041a0c542f985171cea0eac2e18881110f37fc0f683d51e21220e020839c90fb4c7c04986bf0676))) (q (q (ReplayFast.packedGroup 6 0xcb4195805905aa0214153808b104e117c08f861f0036433428d8e7b04060a1c0978393083e03bc8bc80d50069047e042805900020cb404482a701160cac95c811f0a3604c42fa8e610d26169435c867d098e164a098c001010a01641968089054e022c08f851b0a82208208fc089010a0164000832d054e022c95c812f023e17d201ac1a5197a34e46ac8c731a1e33ac6698da7026200d2097c659193e1702045c18901150226000832d00b20b5404285f30bee1a4c14382830cb219541458135055a19ec792900f20360222066cc8d197a34e43cf8d0f19d6334c06681b5025e0812044c089008631741cb4135800217cc04282d5054e059c09a41a5a38207b48dc4167a0d61fec4508d64826b00042fb82a70cb2444432a85f3010a1a4c09a84a50a3615fc0b385e50cee137a0b3c5d1277904d6153811f890604363498ffb09b502c605883c707960f547d040b19f3e34cc1e78f9c81271694028cf05090a00aa004c3d5079e3daa000c09300a2006c028809300b20214086850b104e00242fa86930b4a059c156867b016208340008323034a06742ea85d70bbe0ee4103400182ce02140498051021a00242fa82ad0cf6142c41386930b4a02c4106829909c21b0416a833908be0bc493d81b30996084c683800114ee2e5c2c186d90206047c09a40018002015c09ac5831bae46b409a89288003319410a80ff02060002109c6c50b8106ce349859f09bd059e0288093021a00242fa85a5010a1a4c15384830cf9047e63282150206160a004c6c1010a186408f82ad0cf619d433c88210b8223442bf800909bd047e30c850b0d824ae42e086770ce2169c41088d10afe22a426f410d8126090c04240518bee024c37d810d104e024c0b38051055a19ec33a86790d82016404285f3023e0c8c0d2819d0b12175470e85d70bbe0ee4109411f8be61b0416a808508be047c35c88f30996164a08fd0f111a215fc2eb84de80a3059c049808500a216142c490e522790146049816705aa021408688270e920e5c360845f0436197435c8593099601443ab811f0365086e3a485f3072e175c1494167821a209c04986c100b20b5404281670d72187432791251c1a165c2b28323034a13fc109c20d040f097c0554167812604341cb85f30d820b540b3410d81261b041708084812701640428093021a04cc28d882704061afc5c6420381b60e041c9875b0056327c78285f48363186c004865c821b06c4086419b804e0e72086c2d5021a146c0cd41678e92214432e410d812648c42fb4093821a0ab415081670a36024c98d828d094600ca049c10d00b2059c28d8139012606c635f85f68273080c09c4093821a0ab419c927b05aa0a7c04981670a36138433c8675010a1d240d8835f09461aec2c185f711e6084c70e83a3007e081c1ee875f0fba086c7e2862e84371c945174213855a0a7c15087930e4506c60868167051a146a0b3c10d055a0a7c16a81b11cf6084c19781668427021408682ad036239ec10986751c5e0ce435f84fd0be9084e33a867b26f620f20d8d133021b06c408641e189561ae42e041b1854e016404286b50d7e06c495c8e60836311ec6ce80ed101617d2086c1b1021a146a0d8c2d5021a066e73d882702cf024c41e410d81da3674042847b054e0164405808b8bea17cc41084a9011503ce98f8312818f06140cd4085810a00b406385190346153400c91190a2e03ac997908b02b9031e01680850a2e03ac2a8805902720782048c0fd072d0216063802d010a02442a981e10702230c7144091810a00b406382af0ea203f41cc834f1ffa45ac3c9825302aa05242964085818e00b404282d50bee03f42df8e750602154c42e90cd065e214c0798b9514ee470441b81f104de024465440f3805a031c04285f70b7e03f473a83010aa605b4866805907020e4c079810103620b5442e832f0bea127410d9137029e059c08693490bbe176443e80bb061202dc10943099a3e3ddc1e78f72821b03f4086421b8aa62024292815e84270c2471181f11a1e1e7c69e821304350c260f88d58860300b404280fd018e39d42fa8301065e0cb46fb80e9054e224c8694301805a02142fb80c7048f16fc8d140c7a63e00b40f080c72312209471483010d6a42a41234301805a078442e8247848e00b4324886709aa031c2728f871a5a399c2ac8f950c6603fc9a7869b04a60ea43eb87f10efe371440b840b16d1091e01680c70c92219c12340c7810a031c35a8e60818f00b40f0885d03c202142fa85a5005a192443384e506ba0c048e586bb0c060c241568299018e37dc19584e5269e1a6c3ea873114ee20f40e982bd01f22e0a184c02d10ce021427285f501c2031c1bf85dd172a20f41308308818f2e0453a80c720f90dfe26a934f0d361f5c3bf82df16ee2dcc5b390f513e50c2626a934f0d36459c3eb877f0612205c5c14301810a0c021aec1e1010a17d42d2802d0c92219c272825b0bbe176c18091cb06ba37dc195883c86bb039407482a71ace20cc054820b03910c0635c8e6083c302142fb40c797262db422e8b84810b031c0f0802d0a2e1464075884d038a00fc042839b06960c02042c0eb114a0dfc389808486030714075884d007e0e6c1a8932303461afc3f9845f220619d4479815a848b15442a9839683c300b40f080fd005a071406386bf2186) (ReplayFast.packedGroup 6 0x2147ed80450bea1a4c1a1403f807e17dc00086bf066a0cec00781990626096466f408997b20d9c5d5403f904a003c0008085055e0aa4714867b0cea00fc141828b01120d4c2b440898d7e024c2e48659229d00fe000800f0552209471491a1007e021202fc36906d62e6201fc6750cf60cfc1db85ee801f4c7c00786c1000200fc19a938919bd00fe00786c1010a03041438825007e06742c3856500020aa433d8675265a17542c483b9104217ca01fc0850002003c0608287104a00fc36083370df60a0c2b782af055203cc73285c90cf619d40b285671c6e022481c90fb01e2426400a805f0bce1d2440f86450caa366c02b84051a7610ec6638cf51a5631a4057804b047e11aa01fc6c1007d03060608001055e003c36085f72396155c25490de8183000400786c1010a030419a8e6520190306000800f0d821eec00082af001e1b04042833721ca403201fc50b26ad003e98f803f000204bc00786bf0c3604140d8833b066a05f409883a101821ffc32e40c18182109209ad0db13b2254a098c03f001e1afc0008105066a186c19d817d062618dc32e410580020abc0078001050e04bc01f920f050e209430d82a901e23112007c03f020a04bc098800f00c601a4412842511561f92098c12f007e000415480f101b617da049c2830d7e024c2c3412f8002041404282890551041601f854f073e04cc2fb403fa63e00fa066c97d124a481201fc0cd007e17d2066c0850d26033400082a90cf60224082851b1cf64b02082c03f0bea000415780cd007e00042fb82a9053e021408283b719862312082c2a90cf20214349937908f6136c2f2810504a2489c31f40cd807e17d40428693019a000428d8e7b1fb6136c2ef9238821b0f2c78940cd80020abc000810d019a2092086c10d053e00fc0008085118a17d433c867508f60edc26d84a71cc20fcc2cf927b11f1043600082a8819b019c0478099045a06a4920405f85061afc2c383bd012500fe98f803f05161afc000805f014e21ac01f805f014e0a0c079405f807e00041438283104a017c35f8085021a0cdc28d86df01990436086803f05060a2c1438825015602140c2818121f64ea2086c03f050e209402f8001010a043414186bf066e146c36f84dc821b02141438283104a0a2c055851b1001017e01f82830d7e000402f80a71fee03cc19b405f8002017c15740f18ea235aa049ce370dbe137a02fc03f00020a1c1418825010a1afc04983370dbe017c066d32d0551024e01f8001064e094c02fc4a50cb24442021c89b075500fe98f86bf00021b5201ac035007e0f5c1ec8f6c807f34741e98d16806b0f0c68f4001800200d42a9839f007e006c2fb403f806a00042a9839f00b200fc06d838107261d6c156803f006a021416a80010aa60e7c42e832f01b60e3c73d851b065a0c9430f84b50bea010c0a7841b09fa17d42e1805f107a4d242ec809303e23c5c78c8f15046e3a9c785816b0f91024e7b48ebd1eea3ddc7bc8f7302d623ec3e4405f9a3e34e46698cbd1a9e355c6ac823b00ba0134219834527560eba021c5531012057c29184fd09b900fe01a80010aa60e7c2fb4035800202140978001006a1cbc28d808500b2000401a805f038a010c049832b055a19d47178d6b007e41a2049c0e501d603a415392b7090a17d2021c08500b2000401a804310ce348426384cd01e2024607280e901170a9c3fb867c8087021402c800100be0cac01a81c5008648cc028ce7b0a3637da021d2330a36039407482a70ff21fdc2fa8e61260a043404986b9052e07240af85df0a42137201ac05f0656000401a8245072e43340758840806b021402c800100be010c2fb80351a41010e02f82d5010a000408f851b1cf617dc141828706420cac02c8051055a1d2433d86751e4a38bc9a883ab0be6196432a90cd201e43ec0218151110e0332028c2a7010a000408f851b00be016416a8287050603a407285f3100e202c028874904b6177c105900880bf0004042808b00be03c404290210a9a068c07482a721a608242668d2080bf0214000805f0e5e146c16a8059011639ec04882ad0cea38bc6b5803f20d20cbc12340918e5e45ac7fe80e9054e1fdc40881e51079022e042808b012203c6156867518c5024602f8001246639ec28d808b038a021415685f50cea13f4717408b8002017c0e28059010a039407482a70fee17042fa86b911bd017e2fb8001011609141cb80850122142c07584e100b20b5435f8e1d22220ab433a86790262486c19c918d030e03c43a487f3072e17cc327805e81e3132c87d910680bf083463791eb0aaa4d0411a80f100be1c9409a41678fae1e8c4804135976a28dc1b087a90a6a480451740f18e6a015c6328a2d147e116439e405f80be015c6328a3700ae04d43f7873d0bf2326c05f8e230396074407889c4826b28a43cc8a0482630c8c0b1819f2319022e000808b010a047c28d812f8d82068c2a6855f0b25047e23d87ce81170214000902310ce39ec16a81928113093479240358ace15942c34001800201640428089006a0ab409c829f023e006c28d808b0405047e0428001011200d402c8139055a0cb408f851b025e16fc2a090cc825f0a8433c85c10d72495208fc001065600d402c8089027202141218e7b1bed022e33a8e2f0bce04bc1a592df265900d604480010642)) (q (ReplayFast.packedGroup 6 0xd665f58c211806268c1c98aac819b03340168085002e0004657867b053e40f403085eb090903360168085002e0004657867b053e40f472a81e5051a0a9c5da80cd08be3c0474191c703b2073c8ef8e4a819b01848fa8ce0810b00b4150867b002e00042f485ed010a033470a92131b260fac1ac892508be3a0c1ed892286b332bc7ad40858cf20a8414f80010df2170435c86b50bda19ec2588105054e131417f88e8808b26bc5e68a4704123c8c0368d8a805b0114156808526fe126c2f385e9005a11aa042c359055a01140709283000217a42f58084893b2bcc52d84e715f510be34d92050fae1dfc1d14085815e018470a88d50cfe1a6c3eb877f010a1dac1d1c6a50cce124c5794399874633821acc2ad26fe01141ac842f0732126a235c30b05ae0a3c235449b935e2f345238209042e109a1ccc399008a4a0c1d7c5eb00010e6602282ad06b210bc342928300020ebc3528399090b02bc8fa88d3175a0e8e1d1869a87331b041cc43af962a2b9c4ed90c1075d11ae16492291ebd10be2f385e90bba00b416b828f19bd109e0368d86875f2c3452d8afb13b62c1407c84f5039e144472243a38fae02163588dfb01090d9e2f48000842f30ac0e78a4683631a9457340458d320ab4070937f06b211ac6578827027e079410685af0cfa11bc213897f036201140d883af176a36dc5e88b75150a166c10b857306cd01165da83a3008a10ba213ce151b6e018446a869b0fae1dfc2498af317d62fd42138a9088d71a641568359250600042f68827041a079431c846b1cd63c8c7948ef503da3442235d213195e018470a846b19c111fe5f78cf1143111ae492845f08d6248a1d5c3ab25d1078e34484c08387070c3fb809b03c5111e031911f05f90d6e3108d6506b641cc697435b9aca32dc1ad812382461faa1d9cce10d0e289a1d5c26d08910d8630f85a50f7e17021adc22d0456188401e8a2485fb019c031808f01364ab2131c61f04c50b267378b611cde111a131cee70be906f6308839482230ecc16440d1853e4a0a022c0d115022a3c5558ab5008a2a62068cdb7075e0a6c0688c2d183e1dcc602811117d9034614d8db7075e07641b085a306b60eac2d181d9053636dc0fe836719ae073c23f87a100aa014c1a381bd0e621eb4367826320c20af484080d105fa23aa1adcdb717d230041ad8471261d0d865e28c2518120d845f9448385360b9c9c6445588aa120c24283cb13a643d456f448593aa43d4570448389062bfa0cfc3b5053e0a84153819f208600aa241c3cb16011206414800088ff1a3c0ec914319e111ae1e58e8288cb1174283899a88bf3d441738a4e88ab295c5288a4b100a2952223c26f13dd10ee09d85f4885f2bc45729169161510160e780f287f33a4c2d281b513050f6e6cc857b24d10f2e431874324d10f1e23884e319150f0e16b8556876f4ddc0f243b18c262e7a1d7c3af15321a3455743af8d1e1a4460243ab942e28244e18a39144228fc1b6868f022311c408843a9944201b45d343a397e630b42328bc4873707646d84217961e296410b8af88363307c6008aab0362076407c8e468733189462e4367839e0d9c6788772842f03e40ec8216872f4d0c41e439584de3f7a0b8c545073d0336909897507e219fc54b869b0fae1f743ec877f0f663dfc0b89205019a3a0c49186290b46172c0ec886504de26e4625890e8727076407c8590867f0cfc504860f148505e60bc881a871f09dc83d437f8d2611541da84d680133dc4004876086f32f3429e89ae86d71a043f341b1836230921acc3fb06b22d221b3c5b71c16166c61643618b3611c4337435da34e3b321adc66b18010d3e3f8859686870fc41a14345854e41021a1c5151bed0cfe30b861117910cde6eb8deb198a03fc7164189807a03ba041c0830186062219ace0906b6439a101c0e701da00ac3ed8202864f30d42ff8b1484871a943338ae704862bca141c19705050c8633080f286030c043eb85310d5223847c29251199d0c266ca928486032fe429d89ac8383070459d42938326484450c41218242108a145c68b09ed0a26571853915dd05060c681408507063448e425f95a20ba44b54189a0224baa097c12f13de04bc0c44255990e324c1ea84ba84a7186c123c38526550916172876b0d661d1c39d915084870db482a8390847f0ec425c42378d3a1f5c67091f10c1a291210dc08106f2389210ac5630155084e5d3853917a9082660780f91579081e76a8edf07aa334a094c12901bd081609f8882820b03b4082420381da33ca0dac39507f106c658581fd146906960c9853324863ffa0cfc67b0dd10676490887083272fe47748bf483130bb44934157a73e08b20a8c15102ae2fa20c0cda91559055e1b3836b177105461b4836b174104c635c858c825f0bbc1758968820b120481e40f38d0243e2078cc0f17f6385c4d740c789d614a2060c6b70662057a057c0af0c22183c3068a02815f02bc5198617176d02be3098615140d024e3ee877b251e04d2042c929148a28dc9a689da808b11c4645403f89b20f9426f400f8c321702000d31f001e00fc00091190d82031c00c86f3223100fe0078001010a00fc04985f7008a46244558fdb055238a41a58675067d024e35f8e1d050e383c1608157196a066412a8312807f003c01f81c5104a003c000803f1c52) (q (ReplayFast.packedGroup 6 0x432c34a924d055a039404285c10bd2180c35c861f25360a3c35087d70efe051416f853916de282c5988bcb00ae09cc46f85171a3d021601f872f010a06741c3929a833b036c14e82ad00aa1a542d285e9208102161af803f01b60a7415680e100aa4c7c39781bd0702067435087e10e960a74465808502020bc40ef938e837b0d7c01f80db053a0ab4070872f00aa179c98f86a10fae1dfc2978145033b2f842379152828b2fe465790bf25d21a843eb872915e62fd459f8a19174607f4880840d24c1036e02a8367002d03360fe891081230b9c5794055807e3764048803f0e5e015414e931f249a0ab407080db019a235470485a70f55036e2a9861f04c610ac07940cd828a32bc066853917961a8450587dd061a2cc45e0888d178d033690986a10fba0c343eb87b70efe126424992e90cd227ac0ce8acb0812305a02ac03f0e5e01540798263019a138406d801681e719e42d385a91c350336048803f0e5e170435a86b901e606f494787d70e521ce46dc86b10532484c00b81a3098a0a9c066884d02ba14e403581191416070c144938d1785070e1378df9043d06f69098caf25d23c2491b8a3b03860b9c0de862916250706287886681e702442e086b9242600fc00b8001246e32bc39782ad01c21a6c3eb877f0f6e03340e08699035a36e424983ab0cd203cc1f581e5064e29120f2d2370d361f74186845505ce070e51d8a41079627120e0c03f002e1cbc154924d055a48dc34d87d70efe484c0668bff00aa206433e82df1b720704439930519da40220e0d0390626096480441ad8d721ad40b9c50f2161024601f8dd9007e024414e872f0b7a05cc70488d482e70d7c01f8091053a0ab4070931f21961a843eb877f0e5e051424a846f051e16f433e82c7072d051635087dd061a1f5c3db81c105262fe2048c03f0e5e015400b8001071a0e1c1be875b055a03943fb8977002e00fc397809109c2036e4339237141e33040de85010325024600b803f0e5e00041c3805506fa38a41c6875b055a48dc34d87d7242603343bf835f01c212646dc86c1092a11bc0488cbf0d31033691b819317f20e5450c403f807e17a40a2929b019a051401f85e701b61a541b081c281b74c7c06d40838d7a486201fc083019a4c7c47081450bda32bc0b981e511aa06b434b82630cee2c443438ce10612157c01f4173810605cc2f68145019a4c7c06d861f195e238490b86a120a61f5c1808e7e82e7020c066931f11c205141c38173195e2c4470a921f04d906b670a921304da2c420b9c083070e0af206dc8e11c2a484c8294083828a4a6c10682bd01b6187c0d686710cee216c066931f028a07d4041851b193d020e0b986bd0a96020c0089254857b033498f8145057908360a280cd263e0a742fa82ad104e4ae410682e103eb4a6c4708517180e1bec0d5934503ea2a1c75b42e18b7a382215eccaf11c2385490f92e883eb06ac9a28ea719a607c483d41e58a0230fa0f0c5010bc5070e2e380cc83774d142c14145819a0a740a286950b4a260a0a2c0cd263e0514099921f195e238433f81bb0d964d148fa92e919c21dac1d986870e8e41d45ae41bb819a0a7498f8145055a03b40738133243e32bc4708c07037617040d686b519c22f7c8fa41bb853a19c43fb81c318ce0b4a0d6c5c10c3217d20a2c0cd028a1a541fc4145819a0e241c18133263e0a740a285bd1d0d05161fd8caf06be11f4603921f187a1a6c3ee87e10ebe1d2c0a288e125d105160d68b89028a14f4505811b20e905164ca89a5074a0f7208dc18d1661044e98f829d21960ab40ad84a9208206ac9a286bb058e196c2c140f38ce6149c26684d307d103c65488bf907962fd2066c055005a04cc00b80010bd217b491b801b0d3a1f5c657867f015e485c3b58e7f1f0a101c1e58988810b28645be8b3e80ab209400b4045927a2a4422985010cc213da016c02d00aa01140578bb5010a03c406640af815e39b44aa40f19c2a47d436082e0819b03343528ce10cc21a2c07981cf1389033652d89db0d16073c18c4085976a3c047758b0d05ee2ab2022cbb5010a47d477581ad204e3854345869d0fc21d2c3ea87310fae1e8c47086cb06be16e4022900703d64b6a042c8e1010a1a945da8ce10cc21a2c5418a6b127a2ab438f89c4810b2ed44708b0d15a2296c4aa8ae713b61c7c345866519c1015602a80170002021435280af1c2a17a491b921f19c102be17382e91251021670a8af314b6255457389db0d160bbc30b850101c610ba02ac02d08f6005c0008d9d22520e2428680ed0fee0782022cad112aa460c4ed402d810a48fc09a802d05322c5c4d78bcd148e0de4036804500aa126c049d37f1a0e0a32022c085135e2f34523806d06f22c5c91f8135005a0a640228055981e2fec2388683157a1a4448389af041203c40718c4b09d21df43c387310f121b3c380870f05f60af42618349022605140dd843f00a6015408d4045810a00b414f867b036a08342a184b126fe0112042c02d010a005c066809300c202bc35288d503ea2c32057c001015e235470a80610bd60e62057c0010bd602ba049c29f03ca0d6407082a7176a024c35286a90939024e9bf809318422c641cd8aac86b301841c986a511aa0d640fac1f515e50e4e5da835901273854030867f11aa338404989191d061e9c27b8cf11415) (ReplayFast.packedGroup 6 0x22dc45888b5078a19fc15682af178e2b341e582bb24de2ea45e0847503960ed40cf800b0a8e0dfc1f5875d0aaa148c840927d075a400c0ae82d90c8e3d9a0b9d01f0c260b6c4648be317f22a44579869f0a0e1174345829b0fba1f546649003061a1cc413382790e0e110c5fa917524de0d8c1b781cb03d64b3a07ac11100b20004022901f1b724c7c016803f155a23c45dd88ed11de30a46088beb27822c3434592f310c6117414d87d70fba1f7c66490030ec60c343cd826704f203d4383881b0886061c046879102e6038449f855c82e7000480f82ad0cf241a4035807d082a10441a186ef06be497a02cc045005a187435f91a2808b0444000931f007e19fc8fa8173008a074434e87d700b22f2c4c08ae725e6316202cc03f022205cc022931f0002074434e87df0f3606b43ee830d0fae1d8c3d191f5005a19fc30981c300b2141c07080ed049e384499b881b04c2063c13689a903f645d47da81bd1279093e4d68c591629016600082ad055e016472a828c8387267c62c8b04835b47d45dd89a318521194608404582e64c7c01f804502224c7c01f8aad1776268c6148c1117d6117443187df0f36063c1714173805a21bc8d591d1263e3b4412b936102e6004c01486ee82e71fc43f587ed26390446000931f038620a40b981110d162a4416d8a82822300b401f8001038632bc98f8829049e05cc34e87d505162a0c5d18ae7178e044414d80e117e2139c5d481ad03a90a2e01f802d00024c7c0e18829049e05cc34e87d50e621f5c657867f05b604445fa8a9115e6167414d871708de2bcc14d885903aa06b445c856317ae1f2c4454263a0c6378a0b9c02d000200fc0e1824f0a9a4c7c41486c117763a2c5f581110a72038449f81731805070e360800117be070a0e8d2371ca201820e1c02d0516098c98f803f008906f61b181cb03a2218c3ef86ff0fae1edc84085fd07da0ffc3168cc904f211e2022c045037a1a2c54840459c2a01145418bcb13022b9c34592f30a021c62022ce150c2601141b68ff10d16070a131c6c1000246ac13185490a220d3c132428ba63e00fc33f8aad13463bac345828b18524bcc34e87d718b22c32145c2b90059044642c8001055a213433d86750cf20a7c150807d254200ac14b8d210be221cc9b6811084db055c35a822b0fd61fc42254263a3a2093c768882726c1093e2a688590346187498e8f5d1e42173476840918da20c84670402da63e00b404841e3945e271449489c7144502460f1803f176a36e4131824f039e1b441368be30a0e0244974426d8da2140413692e905ce2b9a136c13709ee1a2c55242639b7200fc5da867f146e4f0435087d9161a1a9415a424f945e282c09b8a1883c709b401f82630002078c14581cf0002070403088d50d361f5c3d18fb512022f1c1b68bf483c72ab45f58e8b049d03e607c81e28527300c9448d20851727145058a190a020a2a144c36d06d22dea016c001104a404c016426d8902098e412802c849f07046908c030aaa03e4044c47103c5017e02f8088843f0b9c51b4123807a048a107c4f511ad083605490328403077c16941f588fa0a3487280c683cb36fc8999139069a0fea0cec2a30cad0516743851881e3046424140d39ef63df41e78d2480ab14f4209403f810a1cbc6ec80f100024c7c2f4803f0a02015201fc03f010a22ac07980f1263e06dc00080d30bd248dc6ec83e710ce1cbc34e87d70efe03841c3835f00aa36e424c40f1807e22ac04280f3036e1cbc00b829d249a051407885e90d2a434a078c08501e237643978501033903c601f8017053a0ab40708085115603cc0db8dd90e5e03c40a2c29d249a22ac0798dd903d2154c0408263013e057c4018525003d03c614e835f01e22fe459f8ba30c1e498422d8b7b0bd20672078c6a10fae1dfc24c8be10a7211c47048ba8810b03c414e803f115619e40db81b5010a17b400083c281e300fc04282ad0226179c0f281330bda23d400b813f01de03640a28085022603c20f2c03f010a0ab431088f503ca00a41fd8d6483cb048c88f41138bda0002078c03f055a02142f3862111ea044c4138cb3223e048c2f686fb03564d1428d80f08247048c0ab4113802e021401f8621026604ec86f85bd022503c67538eb303da334a042c03f010a06dc86f86790ce216942d480f1263e0154280803f010a437c0db85a50cf219c42d482ad01e24624310835b003632cc2cc867723de0c941968df3263e39840fd820f20e621e419c86b703ca0f9441e41e5a46e1a743ef879b0fae1edc41e85150846137c1f5855503ca26a44d28d99135907960f286012056490a0f2cd6f183103c63108cb3055a03c41e1419d967e2fd45f78bf904ee2192042c03f010a000409d8387263e17a491b819d038714040dece1515e62e8c4c68bf90d4a0ba4954419d810a000401f88ab071a0df4377813b01c24c7c2f49237070e0d7c34d87d70efe38541d1849915e62e8c5f7898d04022fe20a2c4e1196239d2042c03f0fa6188404286790ce216942d4843b002e32cc078c35b05a63efc9778df301b7093c14a4085807e1f4c04285e901b604cc1c183fa81b71f4c1e192b90d2a0d82042c03f0fa6010431088ab04c617d421d815707ce0f8c1e18827231e207446a9073107901560788bee807f00fc39780550b4a179c06d829d263e))))) (q (q (q (ReplayFast.packedGroup 6 0x29698380a505290046008819a852b031414a42cb9bea334407f8e34858f49740c7818d1639031e2a380c6857b09ac81242bb8aa60e7a15acd5b0a3a0f3c1ea8fa680f74ca41998233060a01ea159c62123d10abe0bd930681bf0a9406f42a7986e3c8c61985a31bdd0a8e308919724b10a861af836a85331a045cd42978d4a276a03dc07b015508be16583f3066641b40a5822e82e70bfc0b9428b983a14cc5fd4289979a0db45fd42799e1a3c3c1e7881284cf150c1334157838e055a133c47d018d097e579834717e9093e51785331431037e24380de80c7019c031822e8473039413841e3814a029c32141cb83f63ea207cc65b1fad037600b800b801602260b8802c801700b401d800b01123f5c1988852811302042a9914d02be03940748065047238a4014827080c3154c0758abe801700ec2a9800100161b040d18481214e34847c980610aaa1a6c3eb8089049e1e8c48093870396302c55b848f01f10226005803b000234842aa86c10346429c2a984811f26286451191df0111002e06e87d50fae00ec000800b09c2078c1c2864883c739c471581e30d160a6c4488caf049e2fc47ff400b8076000480f800a809f0f942f2400b81ba1f5c0058bf9183614cc0e58a448017013c2d88c2301ba1f7418687d70faa093c12f8ff10396002c4e241cb8f464e1c4488b1280171a2c01d824f06e20d9412f8caf0e621edc34089db109628bc4238a4105f60aec566926f08ea288c0e5837f00161b1c2aa87692002400c46681950316431a12fc5331ffe02b4517424f8f4628649c38bf4809f03743eb87a3009e29146788c30809f03743eb87a308fe1f743d98caf0b62308c027825f2112093c7678a3a84bf14cc0d28fff25fe3052127ca3b238e18a41b940dd8d421a7434580dc8473188c2a990cd10a508de35a833883c7141c2808ae881bb2a94715850309da29dc84a8a9a815f1854202404f956233c44e2403b802e03d4000804f0c4600ec331868b00c224f484a84071522075471586a10fae1dfc407403b81ea013c34e87d70f461edc0f191751f6a00ec11c80f5009e02bc34e87d70f6e078c2a2809d21c215143118827219e01fc06e86ef102a433485b8df307d647520f1c0af01ea00040f1854f070a425489780e1183226a455b89c71815078e34e87dd0f661f5c057804f000226a455b8fff03c630d49a68b1283c73b4431385eb1d9e30ba057c0f52176013e1278237009e000407a917506be02bc2a79095225e03848f081e2815f181c35180af04cd08de330865f0d162714552893d08be185429b8404809f093c00080f5046e4254469825f015e29044d48c19186a073c0274237815e093c12f823704ce1aa444c426799c236544c6884917c508de35386ad046d097e0b880f482231854088424f800203d4360824f0d46181c133825f0cc61a2c49e845f08ae2a42133c54b070a34a428888311c72165c28f904b0849097e057859d0c0e1a8c34e8fd119c21f5c151853b0f464e1c50c424f80021b0452089a91f66185417781cf0da24ccc5ef8bf48473188c1af854f0856123400083c507fa43841a0823903f60aa4866822c83cb0a2c12f41e18bd622b207ac03f01ea2eec0f0802d007e03d477841e1807e03d4775803f01ea07840f28c030d12229c67041e583c2079401f80f5005a005c13388a7049e3bc46cf92e8849f00b4127801684cf093c8fb41e581ea00fc4c281e1005a229c77881b083c300fc46041b19d164ba207ac0f5051609e407a41238246433a08dc36d092d03d607a81e1023626045e38bb30d460a6208dc1b104da0a7407a802d1662260445b811b04ce282c0648d9d08fa079415c843d09c22f2c8fe838e84cf07e483a86611f79078607a8f80836307844ba80f504ce2e8c5d984f903624ba2133c1e112ea0a24136829d01ea00b401f860316622e8c5d98bb5032213e435082ad0fae03843bf919f134d078607a8267051200b45988ba315ce1a940f0428981ea2602133c03f176a0ae402c40f5851247d407a861304ce0d7c65792e909c244e2144c26d01ea00b4144853d08fa0a5c1af836910622e22144c61304ce0d7c1b486cb05420a22151c1cf12510a8623e91391062138445d8764851325544ca86a5104503d6309828912ea099c07a836d0d4626345f182998a0e31f2144c26d005a3854309826706da0a24579898d167e1a947db8ce109c21a243438bd717de0ed44634297849e26a48ba868913290a2e17682e512a909e6016825e84db00b400b42678cfe0c74330865f1d11090e332824284af038417942198a2215243608218849f142c15940338a8600ca10ac0130ddd07460138cf8833b16b40ce41c385da39f20dec249079106ce2d688e4835b14e45ed419f8a1e44920b9c17b11f104de63f82d28223073c04840f5983204dc5fa40598c2618345e5404590b222e410a402d8222000498f802d007e011480f8db900b203d40b98a83116a22c445b8bb317962e8c280868b0d3e4bcc7f887d70fba0d941b887a30f6e0c340cf80e101d203942739199175211bc33484750b6a072c3648767178e0f2c4668bc10c4e201c40583b527160a7c15381b3269241ac99e419f8002011480f811101ea4c7c01f802d1b7201640b98a8317661a7c3eb87b717462f2c97985011fe20dc41b2835f0faa2b9c352868b19c2) (ReplayFast.packedGroup 6 0x98c34b829d1d0e097c0ab847b0b5a071c4c583a1046208b4252842324664e72131c697053a0b4c74382cf04be22bc23d84db18de12940c286bb02da23140e390792675097e14e8e8704ae16ac2f94157915e0a7434b847b094e136c77c834b25be035623d80d50879048e0ab8122821b09e440983d50219095e14e82ad053a3a1c31088af1959093e2d781578026055a125c37b1b1d074610383d90341069695f80d581aa1a5c0d283e3264906961f380d5804e0354073888281ab121c15280d522a6074206ac0d5201a423a09bc137034908ee2cd80ae845f43a4607411b872219a408d420f8466098c11540d3a452034a019c8d5041e138489c838908c2138489c837b226608bc01980d506be010423e8e93047603746e78705087a1e9c3ee92aa847713d4605422f91aa1384818820e842b39dc6a481031dad082e63b8d2a83eb0b9479741a5836e0a3a0d0c20719a20f5c769419985060be4489413d85d61854394813d2325064634087e88313152477b84b282ff184c29c836d04ae0ab20bac51104c9059630f81a08253122c094411b8a72046a0a9c8cf0901043e29e810e829b0ac406e40698d0e01a20a4c021042905060e98886824b150c0fa410f8c2e40fa083c2ed0281041601f8b8a81ff304c55140cf8c46214c0c48232809b0edc02640b98752264a052c59d06d5028680f80f4813b4c7c00540999f4a2312037c619010501a63468c0e80cf00fc5cb405d83da22f202dcb65183a06444d7401d8a220994076810500520072026c1d9000d01269148ec280731d341f7400d807a0072003cf3b000e4ed47578e4b001a33d408380ff0b16380c3f88fcb2095001e01c8f37276a3abc05080490352392c0bf8f3f097a05ec74a805d02fa3ccc0b28ff7035621e4219804d001a33d429f80b901fe380c3f8904b21ba0ff41608f2b1fc608ec7a086eb0c821d640034049801a4ed475781530092380a01cc00d276a3abc67a80390092380c3f881532096188c033810700b6107435d858b000206aa033ccf507ca041a02dd04b007a054c3f890b9094a4262024c04919e900e600693b51d5e028401c8e03009303fc725403986961fc40a9841f0842105c053810707c23a640928cba801b00e479a8e4b001a02640538cf5020e03fc7018041094e01241a583e11d32220c7fa83bd099216943a0404980723cd467a81071c964ed4757800d02f605fc79f80a71b623cdc29f84bd00923ce41a683e7230a2e0a024c40108710036006810719e9003666f8e4b009236c405993b51d5e028467a80ff1c061c54799800d034e4c1c037812d02aa16142c58e950d763cfc067805a801b4ed475780391e6a337c7258cf501fe380c38a84a70082003488c9098801b337c9da8eaf0662392c05080391e6a33d407f8e030e2a3ccc0ba80491b6202cc0d4812d0292453c74a80cf001a3cfc02dc4351c423c7c125822704150036059805b0142354c79b84331c423c7c125800d088a3d0479c824920a2457a01cc09d1b62102c1af93b51d5e337c01c871500cd00e69da8eaf033233d4023840b01661c54034821121c61b943bc87c108d215bc32280a50072427c0bf8f3f1c96041c0878f3707ca000201cd3b51d5e0cc410890e30dba3ccc0cc81a524ca09241138f410d76453c3d7814d1c063cfc01c8e94834b3ccc059805b049d01a69da8eaf0e2a3ccc0cc8cf5008e102c059805b014201a40968e190dba1b943bc84690c8a097a034d3b51d5e1c54799819919ea011c20580b300b6028403487710ef20694117825f852208d4127422f833202cc02d822f1e820924127c6e702ea392a117c7af0ca206fe2c4831c834b4ed475787151e6633d4023805b0142427c0b286f1049243147a040698f8211a42b786451075019e799806500ce01a474a8f1f084a0b744364199886e10d47a087af1e7d049633c8675094e1efa063c3e5099e132442b40a1a76a3abc0628cde813b0f5467a407b81423ffc06383091b720274361885d24ee01ec3188fe8818f2c142998af281430c246ec807b013a3ffc0508e3d1fd214cc13581cf04bd028604e807b1c7a2c141ef8fe8813b36e498f828b001602741b38fe8813b028404e85f081430aec184409d8a624bb493b853125da0694145807b05ee1f143ec86a11e3a112203dc309049e36e40508531061206fc1278db9052a0b5416882cd00f61a5c216407b813a188c063888f00f604943e540c783320ca4868822f018d0b3631191a30a4a223c194832f05990b461278db9003e0c2214ac1bf061236e412780d11fd2002c14541bf9b72093c18480f98c4621dc07c8852822b12dc2d940d181a201a400f40d18102045431082d103d232dc1d380f30b8203a41c38381000217d4015829501a206fc72187fd0f1e20b2190cc4f1fb10c7635e85410b190c660c785370af90c4e189831919a20f346694319879e0f4476f43139db233341ec8eda8603374c51b42fb8002005a17bc61124b10af615e82f6840319ec339820085ef2d6413789e6826f19c433c813721910bce0ac90a285c703ac2e380dc85c315342c642df8c0e1a047f6877b06be1ed42ca42d98d06474a111c6810c2e1e8c394876b1202103c111410b9bee363416c90b50216325216ccd8d25f231e2157c00105ad036e867822d0186036a14ac0a9212d066e0b182af02c1)) (q (ReplayFast.packedGroup 6 0x8e2d683510043231465340118b8e000c008829d22061a543ed8ca7007e243408092071fa60672008c0410d2a0004008820501de169406b401180821a5414e80e7094200441698c670879004634a829d0ba619f2007c05b033202444cb40058c4622ba001c003001e0d2c14e8001000a004463388fd00550046007834b00020a745df8003002200840454011800a0d2c5df829d0002008c419400586962efc14e800100220014054820d07820b4a008c34b177e0a740008011004302a410683b9276100461a592c7077a16940084003801e0d2c5df829d0026008401280030b5a1fdc1df83a1077a413c3f99103012e03242a784290c3617d2001c29d000600d47048516806b0d2c2538148800700841a5829d000200d400180430aa2408c07584ad000a4a4c10682008087000442181ab077a40a41dd4003804a004c1a58bbf000245ac1ce80030086033c0a440438696004c1ce916b0c3e00043e98827209605546a693a70772067481c808a8007187c14e8715018a0b4c3e9882703ba05540688002806b004c1a58bbf053a0004085867d20821284413839d038a00d4068828e806b042c009834b177e0a7433e84a1073a00fc41381c5208200940008035019e0b2201ad3551d2d00466ce8010804701043e9400f806a009c1ab8015053a008c1aa843d21ae01a400785f2806b00d400080b3041a0a7406383ba806b432c05982c3053a000401a80a702fa06141dd87cd0136163c7f2804308f639ec3e9883d1cf60004633915d036e032c4138cab028235646a28d5f0aea017a065c101268900d65df829d019600d48c584d8806b00d406540b980021f4a01ac4d10cee22a40598035001e04bc2c78ff901720314098865c806b00042fb85f5262200fc83c82c9006904be865847b1cf602cc161800120f220f2065c0b300020eec054830e817300042c78ff905c2069a059cbbf053a02cc1df85df05a502ce5df829d0172132416980b3077a02a40dc40b98002022c1dc85f30bea07140378843013600fc02d408b81160ef2059c29d277a17849c7408b853a177c9c740698bb617d202ecb5b1b962cfa025c0cb0be900de749813908fa0e240ff80370a86155429380b3186e48fc09d85ed07ee0cfc75a804b06a60fac2f48c330c7239ac03485a30bf61ee43d687a50b9602e4045805d1a6102e675a813b025e058c3c540b38a8600dc2aa852707d607fc1c485ed01da3ad409d875b026617a491f921d186e0aa40258c331cd6168c04585fb025e058c884403781ce03b43fb85ed071220c475a813b03fe00dc3ad85e90cfa0aa431c8e6b0d32022c162813700b606ac1648ec0806f0e2441880e703fe44e42f680ed0fee3ad409d85b1026617a46f0921d00960f9431c8e6b016600dc6b18dcd1d0a022c08180b903560b241478eba816707fc1c488311d6a04ec17f8e53011604d40b182a6806f0cf489c84e10a8620c41e2848d18ae149c62a8f8907ee0d4c90e937f1f1e371c01b83770ea61b843ba8f97083210cc059840b1c3220ac2334163827617b42f4863905920a3c7358c5081170b54000847d1d260e242f4828d0d3203b4073808a82af0884642413d85ce0a8a088c2ef0475012e4bf8d031339011e025804703ed002e47f81570222242c87e87b90fb21e7407a86a11b9e1384019835f0016227c09e400b9216044487e87b900160c5400b87d90d4200cc2708cdd02af044448588ff21fa1ee43ec879d0d42373c270803306be09d428088c8827b242c46484f911cd04b6302904682230444477400b911204b4485800b007e23ba096d31f1111044601f890a81ab073c06a4091825a037408880910c2a0a740e791c7134a1a5498f896b130616640fc412d822204b41af81670d42138481188d2825b48cc088c0dd263e45b403d81108123073c096803b05de18540488537263e04f43eb87e10e9603545a9413d8d3a19840fc8b5281ab04f483a4073860a0c1a01cc0b3080200e403940d3811e11ec2a880d301d621549b4816101020354349817b244a137c0b1834b02ad05ee047800081ab023c06a81c50be90356047817b01aa17ba0bdc47b01d6034c2a881610102023c42a80c905ae48940b181571f460adc15540d381d6023c00080d282970d7416540d38192023c069855110aa058c0a586230102066c119416390aa023c0d78e5e829703242a882d708f62154047815703363a0466f40d38aa2005c16b885508f64da41c1834b0296058c77e817b0622034c3a4414b829637b204dc09b040e0f4c0d0409b83a2332a024c30b0091023e091838b06f60324728808f0e5a0324728808f02460dec0d288c4811f023c04d884f115e21d443d41a59d1e048c1c59095019200840d281c7273a1fac3f882d701921f1c72890111d1e425407a812307120d7c19c8ed118564cec73581cb186d071e01081a501923944091838905ae46ac2f841a58a1a03b433682a88247143489c40d58d7e4232064c0c91d1e03240d2931f0a1a0a7423d8123095623641bd8e87038e03542d68446838f425412b829d0d2e11ec743824f0c3a17c2091c0c9034a425434b847b0d72048a0d2c50d212a095c14e869708f649d41258d8f1d0e4a0435c838b034a22bc422824e82af22749b440c9853a0ab412b8f4b053a0324457869708f6097c0ab902f1189055e12f88af118a) (ReplayFast.packedGroup 6 0x2fe2045c041078a022c505827324223eec25f8885086e02f4233824902d600863b880470041022e4d9817f25162864007809680e301f402040698b6202cc41489b300d21f5c350869d253a198432f8071015d01a603482d7136619fc14780710ed6003c6264071829a3932034c6070c2a290201dc041018e00ec00887d70f46034c0348913270e2592034c0d300d226cc494803b00221f843a587dd0e3a1f5c39487a30c2a073c4808b7d19e241d4135808b1b0a1b442da8223043a07cc01880b500e2168412086e303b5034e01d80110fc21d2c3eb80d301aa00ec072853b1431039614b80110fae26cc33f80d79bb61daa069cb3f0a7627c400887d711222b42067d38716bd032e02080c7801a03d203ec51101f901de5058539143101163608463003334842b08001038215340d18d21008a21cc00c82190d823e4c03b88671d3e17c40c2936d2176317c42c80730156436412c820f005a01ac03e8c2b101a013c3398675055a03843938ca507d60a245fd8bcd0a721db424c40458a9a43c4114828504fe068c0af80450a423482026c2b1009a30ca05cd01d2031026e2af823f197d026643f8000810b16040df406196ca188c48680d1010230ac0308187032e223c8a68c1d023203a407286fb1872183458b8c370b3a04543d087a320ba1f0c2279249157a39ac40185251011018658b80d11856018437d8c390c1a2d940fa8747186e1e8c2ce811480c303446158b6500c201ec91f8c370b3a2c5c17282de80c30034075809b2265016e4d78001001a2fec311890d00b648fc58b817103aa43842a282e91872209c015856b181e0fc4238844d0c0a30da02dc62300fe004c867404999de33942e2871a8087003403d404180120bea01ec6911b01003601e85eb008240c4288803d0bd20184615800d247e308c09a8a47183a010c29b89ae80871a04388879d039e3ed461b4041807a17a40068c232062144403084e10132037445380430d6201044d14043914e308c0218c7d134501060c082ef146d003604c90310a2201840208da5007a12242f48385051a3a4c84a8049001a0374076875b05520cb46f9906d0b0630440c789a2801b42541c290310a220184024862f001901260b98124801b0264818851100c201046d2800d065a02646f993490b0500361c2828d007a1224749800d0c46091a020c01705ae016c0d58048807b153c0208253007a17c2020d03101720fd42888385051a026484a804101d6021401b40418be2031c47c80eb02e24ad402040c7829e43940b88041802e0b5c02040b98a9e424c8bb85f0813302e43118385212a153c04c81210a2232ac09d85f123de225c32d81ab2676463c0dd40c58d5e4c7c5a740998172188c2a7838508560a3423e8ebf013102e605c838508fa0a34749829d026603b4073843d0be102ee6888eb90206395a05cc253070a47741469095203e40d439382668167037405440b18c1a0ec2054c001015102b65be8a36815301a4556409b81a6146204bc1cf0445017e1af83691a06017a046c009055d000e02f800100064a0a045c1cf260501a6158801680cf00dc004405780be002402b92290616349202fc067172e00240b740518356311a020c05b0091001e2f681130c42001c457816500124a0a003c5ed0012044c16b86210bce001c8c785d919da4cec32e40078bda01bc01f85e7000e03fc0038c3303b229d454084590415004635080330082014442a801101d6425407a40518082032402f806900a2010a034c5070d41017e350869d0d0e017a020c06900821a845ce929a80d31a743438b110d41017e2838c1480a317a4008404398220244517404182b21a8201ec61f1f35002e0059362806b002c378402580160232010c00b0dcd003e220826f04ee27c2004c00f001200fc2fb82b9001e00fc0018b8b002200040198b8311760a745c88607055a038401092e90dae4054171885e80430024007803f0bee1874001800117160044457829d055a14642f986950a6201ec35d82e30406196c16381ab03be160a004c003001e008400481048043003c010803f0bed0086001806f171627f4008800f0066000c0568b90802300440018b91000600845c5859d0c0e17dc45d829d172e2b640fc82e513fa03241568b7b01c2365c15c8b868043000c033401180060004590400f80062e5a004c09113f9000e86580b90042003c0088003053a0024322806f0df61af42f9803502b6446c35d8517104e03d437a8e910afe1624802815100560ad401e802504660a0411886551c26002c12a86950b86179405d8757042a0b0c08180b11a8602f40de4025801e000c0088009006a446c37d80f5004900d60088003001e02e4004806f0be61bec010829d0d7200d407a9233249a039446f8516806b004400180090c3a003c012c06f042e0432011c1cf1855002600085f71cc200fc31082c9051e0022007c00f00430044001825a801f004400180010a32146c08f80c90356095402d803f001d0046001829d000200442f985f5007e16f403781c50356016c0108051028a042a010c0010356423c1894011a196000c14e80010d2a00443e98023271e077c2e980250bce187445787db00410096020829d00020bf440c402380021f4c34a829d0586008c2fb820d0b4a4d6c2f240238002319c2f380230bca194c6538da50689))) (q (q (ReplayFast.packedGroup 6 0x14607402b800a3072012c00517f5008600289ae803f00145fb4019800a30da00bc00506be0db461585e9056603cc0254011800a2af2005ca47000b00fc02080050016031a002c011001600147808005002e006445380050361006600580052015005e0088005060100460058005134600645f580110066300c344869b0fae1dfc6254011801600640208011002e2e74413829d0669005e002800b002202a400b86c123de026a00cc00b019500460028c270022001460889a3031e141c35087d70fbe1e6c0028c11134619fc020800d17764e9440d8ef1112e30a2008c0051346304429b8c270cfe2fac27c86a10fae1f7c3bf87b70f3600445dd8905274a3bc40c780e326620c6440d849307fe30a433493270bf500460028c1117d601041e289a307fa13e435087df0f361bfc3eb877f0a6e00146b7818f01c64cc46258319022e15c4249843500a605dc23983750aba1e343a7400b80160064008801f000a23c413685470c46020404c90cd0465007e98f800a802300145868005146e0b9c61188a70022010400288a700424ba402191f28023001402081a30d82054c98f8e8b17d62ab40c086a10d1639043ea90a70f120a4a005c005003219fc00b82b100221f5c3ee87e10e521c74186874b003e308c15e804700820f146138a3716b602b461482f71f760bac83a8783049218ac096827b02d6002c01287790e7e119c0668302803f00640158623062e005c14e924d010200443f0874b000a309c5ad8c2902d2308434a8cab003e2c3409381f50e06061c292888e80570064020901f002e00443eb80050cfe309c5ad8c291c8241fc0964019803201c400c86fb0106180c31d802b00221f5c00288a70cfe4c7c63a8e410ed500ae04480168033010400c8005005600b400680810146154c8d5927301c2005c1af80110fae1dfc2788bea805b00140168b0d002e00ec0028b5b00221f5c00288a70cfe0b94482876a807700148f9402b800a3042010c00509c200cc81193c08033006400b86bf0042180c80d8bb4804300640208005114e407c03d8181000a087c58640198082001400887d70042233c0068c750031008601080110fae0014453867f00f61dac98f8c74804300443f0874b00424c7c5ab4021800a3044002819720ea28da00cc005114e19fc5da91f30ed5001600280190142010200cc0dd000a0064015809d00422b9a015d31f0d4a006401580110fc21d2c3ee830d0fae001433f805900760b943b592cd0a723804458808b0a0209ec02083c501f607d43a2807724c100ee00c800505b62cc2010c0110fae1dfc3d19375023500660028ba300324c7c01d4019853a0174010924d251600ac00280b100221f5c3db87a30b6219fc14c876b17c6006486c8bf51b9e100c840927d05fa07ec0c9819d1165017600280f480570084002809d00221f5c3bf87d90cfe0a7415680e1005601ec121806902fe43fc24c85b100ba2b9c1728f810e2101a6002829d00420ab4070809d005601ec12180110fae2cfc5f18af305ca0a645d1403b9b5e2cfa015c63b01e9001606e80210082001400a8029001a0a741568239027d001606e80050082003414e802100221f5c3db87a30c4600ec303859d1b9e0d7c2ca82ad104e433c03f802b01b201a485b829d0c46181c2ce8595001a209c867931f0b620fac84081fb1be6036c41a824d271e17c2034c0dd053a008400887d70f4600ec15687b70c0e16746e7835f0b2a01040068827000a188c867807f0056036485b83eb210207ec6f9865b23dd00ee01080dd00221f5c020800500760034311867f195e01a415c81d5214a01f43568f8480fb429465787d90fae16c403e871080d30084020800d01ba001401d882700d201fc015829d0122106c15680d9216d024602080dd000a008400887d7007601a4006882700fe00ac048807b00d632bc14e87090fb2188c33f8545091605c421190a520de0fd438880970252027c8b88119028626a204fc52301be15b204bd06f00f600443ef879b0fae1c242d880e126d603142aa89992642475c4c34091804247bc98f86c280fb064455940698042010400680dd000a00ec4138623219d00ee14e86230b62154c0408e29249a0b5401d8fe70572049c015809f02be14947d285f080770b5407c4005800a008604e807d012e037400887dd061a008490880ae8043037400887e10e961f74186871d00fa02442b7803b00d20ff402083c5012e26cc007937d063e09240b580af1f7610dc05e802108cd02be06e80110fae1e8c03e803b270e30d204bc07d01ba00443eb87a3019d022e134931680fb00ec4d985b10cfe010414b807d0ade037400887d70532282c006807b18461daa03ec9f113b601041e2803b136629140078a2f108e183403483fd01ba003400887dd0fc24a74186874b04f61b4c66480fb1e5e0bd403bc43727ca002a01dc03b00fa0b8c657808b136619fc03b807b01ad01de37d807d05c632bc04589b300ed01f665780dd00221f843a587dd0e3a022c3d189b301220a7404b807d270e073c5be8cf104d607cc178822303a64e3c5de40978df6024203bc5b10cfe2ed403b876a81171f5c00880dc80fb010400b8011053a1f5c3d1807d167e05fc4ef9387165501a601d806900e200443f0874b0fba0c3438e87d7053a022c59f817f1661022e0458bcb02fe) (ReplayFast.packedGroup 6 0x1c002807b0026006c04b80190012002c31880328027009429c803a8013001c98f8005000e00541b380970012009401d801f002600ac38382f30399004e012803b000e0d9c04b8001002600a4011401f804a001c1b380970012000400f8027005311c45ce802c804f004c01d8023835a006200fc0090076001c1b380970b86001432280730056009429c804b01560bcc7d887970f86352c40d85790c9a06540c5823d006a1e543de8635078e157200ac0050c8a001c027808910ea005c00a8010802f00143228070802b001c000807b000a00243228025007600ac179870708ee05e43e1866901221dfc24881e9002d00260048683004900260048015000e00cc004802105d232bc0128099042202ac85d802b18b21acc38886fd0f2e1c3c3c082f3031e038c22693310632045c0a38473006200e200ac021000e016c04c8019000e00cc1748caf00a60014055877b0f6a36640448367012e396c7f681fb06be37cc3e5854507ea42e2004c623000e3f5c04085530012007c7148029004e0054138401f80ca03040314005807e007c003931f000e00042f580050021007e012803f003e008c0158007000217ac03780970112166c01684e901ee1bec01d4023800e0004022802a803f00fc00f80e101c6008400c8007010a00cc16a801100160aec6ec809700920b9c055803b190a023c3d0806b0a8e41740788160803f001c00085eb000e007c27d8021010a151c0b892ed0076006404b80492269007e0038085011214cc000805d031e002c0b8803b00da051c385879d19e217b404b400982da0cbc1968094800f001c01f80250012008402080ab195e228c3a382770aed002600380ab003e008c0218025007601040198caf05ca0b6418687a7001201dc325801900e24e5c2f48096808700cc0038023003e02ac0048019008e02240388061001e17c402183eb19f5011e00485e9012e018400c86310015010e30f909d10ed008e003803e803f00cc02080110046011c14d82e500f601a400382d7003e010c02b401f80f6001c29c801f04ee015e02b800501722e7403f4047861601a400380ab05ae314c03b8fd880470c2c03480070156008c030800f051e0c82011c00700f6008c31180d1062e0b5c714821b0bed008e003800f001618f400c40078066008c0038097004a016401182b900f602ac00c859d00ea0d7c0238041007632bc34187d10e1a1dac3a382b90c3a1514655842307d63ac49a2831b00420b740718106808f07941728cab008d01d600c8023057201ec03a8fec80b301040118007012e0db429c8683057232bc30e80ab05ca1f443c2824500220a7415680e105e61262011c041010626cc057806f1b6e002c011826b195e02ac05680591f9902be0058caf008201ec055802500561a0c92d40ad8df601ea047c1fd02ad020e041800b004200ec0128683008209ac0558caf00660474015806f00461caa041c9b30076002c01285391bb2025c0118083011e02ae05580970c0e0062055c0190c1602ac003800a815700fc3028018815304641f5852c814b04642aa88f8813b06ac9a28eca812b08dc1194087810e025a047c019195e029203cc08f00f2000404e408f806e394404780970a1a022481180950d56021a04ac08f009232bc28690230132025c044859b001a023c5da82a10245021e04c800b0222008203cc067263e025c06480091d1e2384064804900123a3c23d80c9013200345da854325ce342c2cc835f195e0daa03ac2e5008101ce01f845d0055010e0218277008d013e09585f08093008c00540458a82157c0cf40138152009400980e30041004e360854d0346164c36080e1109a013c061921b012a4f7c02280e1034615340ae86c1109a013c061921b0676004c9508079058a0afc29080490cf9013e022807320720384039804f26461722027c0e1034615340ae801310ce01cc000804510b217340c180ab04b20ab433a8679009d01ce0548013008a068c360833905220384128824d109a219c039855b01c20ce41128de7009f013c0388059017501ce2af8516809316ec31240138a9a01bc02286c101c221340d1815d015a02bc19d88730df62ed40c18859062a15bc43380870026005403a923d0b9a412404b856100e602ac11a864501c20abc19b814b0bd60f9405b8e23011211b43bb86cd04fa073c0248582810f038405680af10e6213402286fb010d01260848048810f021c99187c6815f068c2a6815d030621642b08586815b068c2a68f5c815303840ba8000807310c401c40a78a220622051d01f0001026e00480688133026c04c80a1801a027e0008009013b0abc02b409b804214f401d4099804214ec012408580023b442f582870d7e026412e80850676078c3fa408581320c8c35f861d0d7602140f092bd235502662f59011263a1afc30e82870bd6026405386bb010a06a495e823281330a1c30e86ec809b13849274005800a013204bc00518550186002806080b7001402d4091800a18ba033c00500cd015e0028056804700140114037800a00da045c005045d02260028c3281070014144407f800a084a03ec005041101de00292ba80e300147354069800a48a202ec00513b101660028f2280a70014486404b800a241a023c005165d010e0028bc8808300145b2403f800a30e201dc005179900ce0028b16805b)) (q (ReplayFast.packedGroup 4 0x40f28099012e006c01d8613013e005c3408005003a48d40c38caf00661f443f1870d003e002c024806d03ce0b740a1401f800a419400ec00d0032006e0508004801b00148d0800d0119006600b80210002079462f80970d02026465786b30e9600040c68077063d005e0008040802b1a043bd87a71b46079c395836b1c1602fc2d0872080270084005803b00da01240008041012e1a04002805f268a0044135872a80230004002854308fa075c02840098002026a003c001000a01e428c809c80034c7c0008007001a0044042804f001100460028001006e001c0068caf010e0222006d01f0009001e00883af000e0004004c005001a00dc04b868118be32bc004401181460012004c099000a01e4016803b00420244015803300e613bc46e4007800a01e436080010a2215240458037012e0034029807d0022029c0d9829f000e05d400e834f21e2002400c800500f200b4019829b00260054399803d03a607b40e48227193900562ce86810f4635ec0178dce802709840f581f1045641b464c4009907e325c1958e3f045607bc8368e3a800f00140a980210002003401d80370126002c0248426800b001c01286830012002c00980150009001e0038001003617a400b401b8012025c002800b04de00cc44a8018802b32bc09e80328027) (q (ReplayFast.packedGroup 3 0xdc86f81b500050006005800900de0034002803700ce000403c82d70a0a001a004c005001600dc0338001001e0a3c16b80091af9002e00d800d00320074015800d004200040f28099012e006c01d8613000a005c3408caf0a8611f4005828d0956038402680a50385002e00280010022002c019800d004200740158099012e1a040f2801b0076184c657847d0a86005c08e82610fa21dbc386861d06be451487b80a900a900460068001003a4d14010801b007608440368011042201240068001003a4d14015802103ca026404b801b0076184c02580170d021f443f1870d0ede004c554810f08a2005200ec00d0042) (ReplayFast.packedGroup 0 0x1400580011156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31083 : (runProg 6 (evenMask 217) (s31083,get4 s31083 0) p31083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h75 h76 h82 h84 h90 h93 h94 h104 h109 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31083 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4054,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5261,Z1044,Z1044⟩,⟨Z1928,(R Z5805 u124 124),Z1928,Z1928⟩,⟨Z2745,Z7096,Z2745,Z2745⟩⟩,⟨⟨Z293,Z4448,Z293,Z293⟩,⟨Z1212,(R Z5462 u124 124),Z1212,Z1212⟩,⟨(R u121 Z2119 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7283 u75 75) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1578 u63 63),(R (R Z5568 u93 93) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2258 12),(R Z6815 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3439,(R (R Z7524 u28 28) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5011 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5678 u124 124),Z1744,Z1744⟩,⟨Z2484,Z6898,Z2484,Z2484⟩,⟨Z3710,(R Z7741 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5283 u124 124),Z1101,Z1101⟩,⟨Z1969,(R (R Z5856 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z7166 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4516,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5491,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,(R (R Z6756 u68 68) u75 75),Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7400 u82 82),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4932,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1637,(R (R Z5597 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2334 109),(R Z6836 u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3519,Z7569,Z3519,Z3519⟩⟩,⟨⟨Z799,Z5044,Z799,Z799⟩,⟨Z1764,(R Z5715 u124 124),Z1764,Z1764⟩,⟨(R u57 Z2516 57),(R Z6936 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3775,(R Z7777 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4234,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z6011 u68 68) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),(R (R (R Z7205 u28 28) u75 75) u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4576 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,(R Z5510 u93 93),Z1369,Z1369⟩,⟨Z2212,(R Z6780 u68 68),Z2212,Z2212⟩,⟨(R u126 Z3306 126),Z7443,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z675,(R Z4967 u93 93),Z675,Z675⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6857 u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),Z5219,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R (R Z5746 u63 63) u127 127),Z1816,Z1816⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6995 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4350,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5433,Z1182,Z1182⟩,⟨Z2048,(R (R Z6717 u68 68) u82 82),Z2048,Z2048⟩,⟨(R u57 Z2939 57),(R (R Z7249 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4662,Z440,Z440⟩,⟨Z1470,(R (R Z5538 u93 93) u117 117),Z1470,Z1470⟩,⟨Z2242,(R (R Z6797 u68 68) u82 82),Z2242,Z2242⟩,⟨Z3375,(R Z7480 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),Z4985,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1715,(R Z5650 u124 124),Z1715,Z1715⟩,⟨(R u109 Z2429 109),(R Z6880 u68 68),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3658,(R Z7689 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z964 u84 84),Z5237,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,(R Z5772 u124 124),Z1846,Z1846⟩,⟨Z2655,(R Z7050 u75 75),Z2655,Z2655⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R Z5266 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1936,(R (R Z5812 u117 117) u124 124),Z1936,Z1936⟩,⟨(R u62 Z2780 62),(R Z7108 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z297,(R (R Z4467 u63 63) u127 127),Z297,Z297⟩,⟨Z1224,Z5467,Z1224,Z1224⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6742 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1600 u93 93),(R Z5574 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u12 Z2262 12),(R Z6821 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3452,(R (R Z7530 u28 28) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z764 12),Z5018,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1752,(R Z5694 u117 117),Z1752,Z1752⟩,⟨Z2493,(R Z6904 u75 75),Z2493,Z2493⟩,⟨Z3716,(R Z7745 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4118 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R Z5294 u117 117),Z1118,Z1118⟩,⟨(R Z1974 u104 104),(R (R Z5861 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2826,(R (R Z7188 u75 75) u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),Z4534,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5496,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2180,(R (R Z6760 u68 68) u75 75),Z2180,Z2180⟩,⟨(R u62 Z3182 62),(R Z7408 u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4936 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1642,Z5602,Z1642,Z1642⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6841 u28 28) u68 68),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3528,Z7577,Z3528,Z3528⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R (R Z5724 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R Z6947 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R Z7808 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4250 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5418 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6219 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7216 u75 75),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4587 u63 63) u127 127),Z387,Z387⟩,⟨Z1378,(R Z5515 u93 93),Z1378,Z1378⟩,⟨Z2217,(R Z6784 u68 68),Z2217,Z2217⟩,⟨Z3321,(R (R Z7448 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z679,(R Z4972 u93 93),Z679,Z679⟩,⟨(R u1 Z1675 1),(R (R Z5624 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),(R Z6862 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,(R Z7613 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z859 u82 82),(R Z5223 u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1820,(R Z5750 u124 124),Z1820,Z1820⟩,⟨(R Z2634 u52 52),Z7003,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4366 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1191,Z5440,Z1191,Z1191⟩,⟨Z2053,(R (R Z6721 u28 28) u68 68),Z2053,Z2053⟩,⟨(R u57 Z2945 57),(R (R Z7254 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4682,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5544 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2246 12),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3384,(R Z7494 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4989 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5654,Z1724,Z1724⟩,⟨(R u109 Z2438 109),Z6886,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3670,Z7701,Z3670,Z3670⟩⟩,⟨⟨Z969,Z5242,Z969,Z969⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5777 u124 124),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 Z2695 116),Z7070,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1948,(R (R Z5842 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u62 Z2787 62),(R (R Z7132 u28 28) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),(R (R Z5472 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2157,(R Z6747 u68 68),Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7309 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4923 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1604 u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2279,(R Z6828 u68 68),Z2279,Z2279⟩,⟨Z3477,(R Z7542 u82 82),Z3477,Z3477⟩⟩,⟨⟨Z774,(R Z5025 u117 117),Z774,Z774⟩,⟨Z1756,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1756,Z1756⟩,⟨Z2503,(R Z6909 u75 75),Z2503,Z2503⟩,⟨Z3754,(R (R Z7754 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5299 u117 117),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,(R Z7193 u75 75),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4549 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5502 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R (R Z6765 u68 68) u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3193 62),Z7416,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨Z1652,(R (R Z5607 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2348,(R (R Z6847 u28 28) u68 68),Z2348,Z2348⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z5208 u93 93),Z811,Z811⟩,⟨Z1793,(R Z5736 u124 124),Z1793,Z1793⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,⟨Z3787,(R Z7823 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5424 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,Z6529,Z2032,Z2032⟩,⟨Z2908,(R Z7224 u75 75),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z402 1),Z4602,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1392 u75 75),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2226,(R (R Z6788 u68 68) u104 104),Z2226,Z2226⟩,⟨Z3328,Z7461,Z3328,Z3328⟩⟩,⟨⟨Z687,(R Z4976 u93 93),Z687,Z687⟩,⟨(R u65 Z1695 65),Z5635,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),(R Z6866 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z7636,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z880 20),(R Z5229 u93 93),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1827,Z5756,Z1827,Z1827⟩,⟨(R u116 Z2642 116),(R Z7038 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3840⟩⟩,⟨⟨⟨Z269,(R Z4412 u93 93),Z269,Z269⟩,⟨Z1196,Z5447,Z1196,Z1196⟩,⟨(R u57 Z2086 57),(R (R Z6726 u68 68) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7265 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4692 u63 63) u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1553,(R (R Z5549 u93 93) u124 124),Z1553,Z1553⟩,⟨Z2250,(R Z6806 u68 68),Z2250,Z2250⟩,⟨Z3390,(R Z7503 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z5000 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,Z5663,Z1732,Z1732⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,⟨Z3689,(R Z7713 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5246 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1894,(R Z5783 u117 117),Z1894,Z1894⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z7075,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,(R (R Z5276 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1956,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1956,Z1956⟩,⟨(R u126 Z2809 126),(R Z7153 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4506 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5479 u124 124),Z1235,Z1235⟩,⟨Z2162,(R (R Z6751 u68 68) u75 75),Z2162,Z2162⟩,⟨(R (R Z3069 u124 124) u127 127),Z7367,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),Z5588,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6832 u68 68),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3508,(R (R Z7557 u82 82) u104 104),Z3508,Z3508⟩⟩,⟨⟨Z787,(R Z5038 u117 117),Z787,Z787⟩,⟨Z1760,Z5710,Z1760,Z1760⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,⟨Z3760,(R (R Z7762 u28 28) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4214,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z5305 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7199 u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4554,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R Z5506 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R Z6771 u68 68),Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7433,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z664,Z4963,Z664,Z664⟩,⟨(R Z1656 u94 94),Z5612,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2365 62),(R Z6852 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,(R Z7591 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),Z5213,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,(R Z5741 u124 124),Z1808,Z1808⟩,⟨(R Z2586 u52 52),Z6978,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3805⟩⟩,⟨⟨⟨Z194,Z4332,Z194,Z194⟩,⟨(R u71 Z1172 71),(R (R Z5429 u93 93) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R Z6713 u68 68),Z2041,Z2041⟩,⟨(R u116 Z2917 116),(R (R Z7238 u28 28) u75 75),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4618 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1449,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1449,Z1449⟩,⟨(R Z2238 u75 75),(R (R Z6793 u68 68) u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3339,(R Z7469 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z696,Z4980,Z696,Z696⟩,⟨(R u65 Z1703 65),Z5640,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z6874 u68 68) u104 104),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3645,Z7659,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5233 u93 93) u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1836,Z5768,Z1836,Z1836⟩,⟨(R u116 Z2646 116),(R (R Z7043 u28 28) u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3860⟩⟩,⟨⟨⟨Z288,Z4432,Z288,Z288⟩,⟨(R u20 Z1201 20),Z5454,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2105 u45 45),(R Z6733 u68 68),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2962 121),(R (R Z7273 u75 75) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4710 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1559,(R (R Z5557 u93 93) u124 124),Z1559,Z1559⟩,⟨Z2254,(R Z6811 u68 68),Z2254,Z2254⟩,⟨Z3427,(R Z7513 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z5006,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R Z5670 u124 124),Z1739,Z1739⟩,⟨(R Z2475 u64 64),Z6894,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3696,Z7729,Z3696,Z3696⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5254 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u109 Z1908 109),(R (R Z5787 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2735,(R Z7082 u82 82),Z2735,Z2735⟩,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4062,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨Z1929,(R (R Z5806 u63 63) u127 127),Z1929,Z1929⟩,⟨Z2772,(R Z7097 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z294,Z4460,Z294,Z294⟩,⟨Z1217,(R (R Z5463 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6739 u68 68),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7284 u75 75) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4722 u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1579 u63 63),(R Z5569 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2259,(R Z6817 u68 68),Z2259,Z2259⟩,⟨Z3441,(R (R (R Z7526 u28 28) u82 82) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5679 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2486,Z6900,Z2486,Z2486⟩,⟨Z3712,(R Z7742 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R (R Z5284 u63 63) u127 127),Z1102,Z1102⟩,⟨(R Z1971 u104 104),(R Z5857 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),(R Z7173 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4518,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5492 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R (R Z6757 u68 68) u75 75),Z2173,Z2173⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7401 u28 28) u82 82),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4933 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1638,Z5598,Z1638,Z1638⟩,⟨(R u109 Z2336 109),(R Z6838 u68 68),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3522,Z7572,Z3522,Z3522⟩⟩,⟨⟨Z800,(R (R Z5046 u63 63) u127 127),Z800,Z800⟩,⟨Z1765,(R (R Z5716 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u57 Z2518 57),Z6937,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,(R Z7798 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4238 u117 117),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1145 7),(R Z5310 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6029,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7210 u75 75) u82 82) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4580,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5511 u93 93),Z1372,Z1372⟩,⟨Z2213,(R Z6781 u68 68),Z2213,Z2213⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7444 u28 28),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z676,(R Z4968 u93 93),Z676,Z676⟩,⟨(R u1 Z1668 1),Z5619,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z6858 u68 68) u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3613,Z7605,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z5220 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z5747 u117 117),Z1817,Z1817⟩,⟨Z2613,(R (R Z6996 u28 28) u104 104),Z2613,Z2613⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4356 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1183 20),Z5434,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2049,(R Z6718 u68 68),Z2049,Z2049⟩,⟨(R u57 Z2940 57),(R (R Z7250 u28 28) u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4666 u124 124),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1472,(R Z5539 u93 93),Z1472,Z1472⟩,⟨Z2243,(R (R Z6798 u68 68) u82 82),Z2243,Z2243⟩,⟨Z3378,(R Z7489 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z704 u94 94),Z4986,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1718,(R (R Z5651 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u109 Z2431 109),(R Z6882 u68 68),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3661,(R Z7690 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),Z5238,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1847 116),(R (R Z5773 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2659,Z7055,Z2659,Z2659⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5267 u63 63) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1937,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R Z7123 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z298,Z4470,Z298,Z298⟩,⟨Z1228,(R Z5469 u117 117),Z1228,Z1228⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6743 u68 68) u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5575 u93 93) u124 124),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2269,(R Z6822 u68 68),Z2269,Z2269⟩,⟨Z3454,(R Z7535 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z765 12),(R Z5019 u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1753,(R (R Z5697 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2499,(R Z6905 u75 75),Z2499,Z2499⟩,⟨Z3742,(R (R Z7749 u28 28) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4120 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5295,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1975,(R (R (R Z5862 u63 63) u124 124) u127 127),Z1975,Z1975⟩,⟨Z2828,(R Z7189 u75 75),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z333 71),(R Z4540 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5497 u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R (R Z6761 u68 68) u75 75),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3183 62),Z7411,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4952 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1649,(R Z5604 u117 117),Z1649,Z1649⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z807 u76 76),(R Z5054 u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1789,Z5732,Z1789,Z1789⟩,⟨(R u121 Z2547 121),(R Z6948 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7809 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5420 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6245,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7217 u28 28) u75 75),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4588 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u75 75),(R Z5516 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2220,(R Z6785 u68 68),Z2220,Z2220⟩,⟨Z3323,(R Z7449 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z680,(R Z4973 u93 93),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),(R Z6863 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,Z7614,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z868 20),(R Z5224 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1822,(R (R Z5751 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2635 u52 52),Z7018,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3831⟩⟩,⟨⟨⟨Z247,(R (R Z4368 u63 63) u127 127),Z247,Z247⟩,⟨(R u20 Z1193 20),(R (R Z5442 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2054,(R Z6723 u68 68),Z2054,Z2054⟩,⟨(R u57 Z2946 57),(R (R Z7256 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4684,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),(R Z5545 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2247,(R (R Z6802 u68 68) u82 82),Z2247,Z2247⟩,⟨Z3385,(R (R Z7496 u82 82) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4990 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5656,Z1726,Z1726⟩,⟨(R u109 Z2440 109),(R Z6887 u82 82),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3672,Z7705,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z971 20),(R Z5243 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,(R (R Z5778 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u116 Z2698 116),Z7071,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5273 u117 117),Z1077,Z1077⟩,⟨Z1949,(R Z5845 u124 124),Z1949,Z1949⟩,⟨(R u62 Z2789 62),(R Z7133 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1232,Z5474,Z1232,Z1232⟩,⟨Z2159,(R (R Z6748 u68 68) u75 75),Z2159,Z2159⟩,⟨(R u121 Z3058 121),Z7320,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4924,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2289 u124 124),(R (R Z6829 u28 28) u68 68),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3501,(R (R Z7547 u82 82) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z775 12),(R Z5027 u124 124),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1757,(R Z5705 u124 124),Z1757,Z1757⟩,⟨(R Z2504 u104 104),(R Z6911 u75 75),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3756,(R Z7755 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5300,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u63 63),(R Z7195 u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4550 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1355,(R Z5503 u117 117),Z1355,Z1355⟩,⟨(R Z2188 u122 122),(R Z6766 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7419,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z656,Z4957,Z656,Z656⟩,⟨(R Z1653 u94 94),Z5608,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2360 62),(R Z6848 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3574,(R Z7588 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R (R Z5737 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2581 u52 52),Z6967,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3789,(R Z7824 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4326,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1167 71),(R Z5425 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z6533 u28 28),Z2035,Z2035⟩,⟨(R u116 Z2909 116),(R Z7227 u75 75),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4606 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1393 u75 75),(R Z5522 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2232,(R Z6789 u68 68),Z2232,Z2232⟩,⟨Z3333,(R Z7463 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z689,(R (R Z4977 u93 93) u124 124),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),(R Z6868 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,Z7639,Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5230 u93 93),Z917,Z917⟩,⟨Z1829,(R Z5757 u117 117),Z1829,Z1829⟩,⟨(R u116 Z2643 116),(R (R Z7039 u75 75) u82 82),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3854⟩⟩,⟨⟨⟨Z270,(R (R (R Z4418 u63 63) u93 93) u127 127),Z270,Z270⟩,⟨Z1197,(R Z5450 u117 117),Z1197,Z1197⟩,⟨(R u57 Z2091 57),(R Z6727 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),(R Z7266 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4702 u124 124),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u12 Z2251 12),(R Z6807 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3422,(R Z7508 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5001 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨Z2461,(R Z6891 u28 28),Z2461,Z2461⟩,⟨Z3690,Z7714,Z3690,Z3690⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5248,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1897 u45 45),(R (R Z5784 u117 117) u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),Z7076,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5278,Z1088,Z1088⟩,⟨Z1957,(R (R Z5851 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z7154,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4509 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5480 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R (R Z6752 u68 68) u75 75),Z2164,Z2164⟩,⟨(R (R Z3092 u52 52) u64 64),Z7370,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z602,Z4928,Z602,Z602⟩,⟨(R (R Z1629 u28 28) u64 64),Z5589,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6833 u68 68),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3509,(R Z7561 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z788,Z5039,Z788,Z788⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R Z7765 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5957 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7202 u75 75) u82 82),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4564,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5507 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z6772 u68 68),Z2198,Z2198⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7437,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z665,(R Z4964 u124 124),Z665,Z665⟩,⟨(R Z1658 u94 94),(R Z5613 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2367 62),(R Z6853 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3596,(R (R Z7592 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1813,(R (R Z5742 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u116 Z2587 116),(R Z6987 u104 104),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,(R (R Z6714 u68 68) u75 75),Z2042,Z2042⟩,⟨(R u116 Z2922 116),(R (R Z7243 u75 75) u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,(R Z5532 u93 93),Z1450,Z1450⟩,⟨(R Z2239 u75 75),(R (R Z6794 u68 68) u82 82),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3341,Z7470,Z3341,Z3341⟩⟩,⟨⟨(R Z699 u94 94),Z4981,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),(R (R Z6875 u68 68) u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3647,(R Z7662 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z943,(R (R (R Z5234 u63 63) u93 93) u127 127),Z943,Z943⟩,⟨(R Z1839 u52 52),Z5769,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2647 116),(R Z7046 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3861⟩⟩,⟨⟨⟨Z289,Z4434,Z289,Z289⟩,⟨Z1202,Z5455,Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R (R Z6734 u68 68) u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),(R Z7274 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4712 u117 117),Z519,Z519⟩,⟨Z1564,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1564,Z1564⟩,⟨(R u12 Z2255 12),(R Z6812 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3430,(R Z7515 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),(R Z5008 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R (R Z5671 u63 63) u127 127),Z1740,Z1740⟩,⟨(R Z2477 u64 64),Z6895,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3706,(R Z7734 u28 28),Z3706,Z3706⟩⟩,⟨⟨Z1023,Z5255,Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R (R (R Z5788 u63 63) u124 124) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,(R Z7084 u82 82),Z2740,Z2740⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,(R Z5264 u117 117),Z1049,Z1049⟩,⟨Z1931,(R Z5809 u124 124),Z1931,Z1931⟩,⟨(R u62 Z2774 62),Z7100,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z295,(R Z4462 u124 124),Z295,Z295⟩,⟨Z1222,Z5464,Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R Z6740 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z7291 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4726 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1584,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1584,Z1584⟩,⟨(R u12 Z2260 12),(R Z6818 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3443,(R (R Z7527 u28 28) u82 82),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z5015,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,(R Z5691 u124 124),Z1749,Z1749⟩,⟨Z2487,(R Z6901 u75 75),Z2487,Z2487⟩,⟨Z3713,(R (R Z7743 u28 28) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R Z1972 u104 104),(R (R Z5858 u117 117) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2821 u117 117),(R Z7179 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4528,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R (R Z6758 u68 68) u75 75),Z2175,Z2175⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7404 u82 82),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u109 Z629 109),Z4934,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1639,Z5599,Z1639,Z1639⟩,⟨(R u109 Z2339 109),(R (R Z6839 u28 28) u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3524,(R Z7573 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z804,(R (R Z5050 u63 63) u127 127),Z804,Z804⟩,⟨Z1773,Z5722,Z1773,Z1773⟩,⟨(R u121 Z2535 121),Z6940,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,Z7799,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,(R Z4246 u124 124),Z88,Z88⟩,⟨(R u7 Z1146 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R (R Z7211 u75 75) u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R Z4582 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1374,(R Z5512 u93 93),Z1374,Z1374⟩,⟨Z2214,(R Z6782 u68 68),Z2214,Z2214⟩,⟨Z3317,(R Z7445 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z677,(R Z4969 u93 93),Z677,Z677⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6859 u68 68),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3614,(R Z7607 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5221 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5748 u117 117) u124 124),Z1818,Z1818⟩,⟨Z2632,(R Z6997 u28 28),Z2632,Z2632⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4358,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1187 20),Z5436,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2050,(R Z6719 u68 68),Z2050,Z2050⟩,⟨(R u57 Z2942 57),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4670 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1504 62),(R (R Z5540 u93 93) u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2244,(R (R Z6799 u68 68) u82 82),Z2244,Z2244⟩,⟨Z3380,(R (R Z7491 u28 28) u82 82),Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4987 u117 117),Z705,Z705⟩,⟨Z1720,(R (R (R Z5652 u63 63) u124 124) u127 127),Z1720,Z1720⟩,⟨Z2432,(R Z6884 u75 75),Z2432,Z2432⟩,⟨Z3663,(R Z7693 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z967 u84 84),Z5240,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5775 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2665,Z7056,Z2665,Z2665⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5268,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1939,(R Z5814 u124 124),Z1939,Z1939⟩,⟨(R u62 Z2783 62),(R Z7128 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z5470,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R Z6744 u68 68),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7298,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2270,(R (R Z6824 u68 68) u104 104),Z2270,Z2270⟩,⟨Z3456,(R Z7539 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5020 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1754,(R Z5702 u117 117),Z1754,Z1754⟩,⟨(R Z2501 u104 104),(R Z6906 u75 75),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3750,(R Z7750 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5296 u124 124),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1976 u104 104),(R (R Z5864 u117 117) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2829,(R Z7191 u75 75),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),Z4542,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5498 u63 63) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),(R (R Z6763 u68 68) u75 75),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3191 62),Z7412,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨Z1650,Z5605,Z1650,Z1650⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6844 u28 28) u68 68),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3534,Z7581,Z3534,Z3534⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5055 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1790,(R Z5734 u117 117),Z1790,Z1790⟩,⟨(R u121 Z2548 121),(R Z6955 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7819,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5421 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6495 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7222 u75 75) u104 104),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4594,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u75 75),(R (R Z5517 u93 93) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2221,(R Z6786 u68 68),Z2221,Z2221⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z682,(R Z4974 u93 93),Z682,Z682⟩,⟨(R u65 Z1692 65),Z5633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),(R (R Z6864 u68 68) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R Z7623 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z876 20),(R Z5225 u93 93),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1823,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z7035,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩⟩,⟨⟨⟨Z267,(R Z4380 u93 93),Z267,Z267⟩,⟨(R u20 Z1194 20),Z5444,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2055,(R Z6724 u68 68),Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R Z7258 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4689 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),(R (R Z5547 u93 93) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2248,(R (R Z6803 u68 68) u82 82),Z2248,Z2248⟩,⟨Z3386,(R Z7497 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4995,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5661 u124 124),Z1729,Z1729⟩,⟨(R Z2452 u127 127),Z6888,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3675,(R Z7707 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z973 20),Z5244,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1874,(R Z5781 u124 124),Z1874,Z1874⟩,⟨(R u116 Z2704 116),(R Z7072 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5274,Z1079,Z1079⟩,⟨Z1950,(R (R Z5846 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u62 Z2790 62),(R Z7134 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),Z5475,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2160,(R (R Z6749 u68 68) u75 75),Z2160,Z2160⟩,⟨(R u121 Z3059 121),(R Z7322 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4925,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1606,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6830 u68 68),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3503,(R Z7548 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5028 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,(R (R Z5706 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2505 u104 104),(R (R Z6912 u75 75) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3757,(R (R Z7759 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R Z5301 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u63 63),(R (R Z7197 u75 75) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5504 u117 117) u124 124),Z1358,Z1358⟩,⟨Z2189,(R Z6767 u68 68),Z2189,Z2189⟩,⟨(R u126 Z3201 126),Z7420,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R Z1654 u94 94),Z5610,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2362 62),(R Z6849 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3579,(R Z7589 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),Z5210,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,(R Z5739 u117 117),Z1799,Z1799⟩,⟨(R Z2582 u52 52),(R Z6972 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3801,Z7827,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4328,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1169 71),(R Z5426 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,(R Z6557 u28 28),Z2036,Z2036⟩,⟨(R u116 Z2911 116),(R (R Z7228 u28 28) u75 75),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4610,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1421 90),(R Z5523 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2236,(R Z6790 u68 68),Z2236,Z2236⟩,⟨Z3335,Z7464,Z3335,Z3335⟩⟩,⟨⟨Z691,(R (R (R Z4978 u63 63) u93 93) u127 127),Z691,Z691⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,(R (R Z6869 u68 68) u104 104),Z2401,Z2401⟩,⟨Z3642,(R (R Z7647 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5231 u93 93) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1831,(R Z5759 u124 124),Z1831,Z1831⟩,⟨(R u116 Z2644 116),(R Z7040 u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3858⟩⟩,⟨⟨⟨Z284,(R (R (R Z4420 u63 63) u93 93) u127 127),Z284,Z284⟩,⟨(R u20 Z1199 20),(R Z5452 u124 124),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2093 57),(R (R Z6731 u68 68) u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R (R Z7267 u75 75) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4706 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1555,(R Z5552 u93 93),Z1555,Z1555⟩,⟨(R u12 Z2252 12),(R (R Z6808 u28 28) u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3424,(R Z7511 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z5002,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5668 u117 117),Z1735,Z1735⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,⟨Z3691,Z7719,Z3691,Z3691⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5249,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u109 Z1899 109),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u124 124),(R Z7077 u104 104),(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R u116 (R Z2717 u84 84) 116) u124 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z5279,Z1098,Z1098⟩,⟨Z1959,(R (R (R Z5852 u63 63) u124 124) u127 127),Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z7155,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4510 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5488,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2166,(R (R Z6753 u68 68) u75 75),Z2166,Z2166⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7398 u82 82),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z605,Z4930,Z605,Z605⟩,⟨(R (R Z1631 u28 28) u64 64),Z5591,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z6834 u68 68) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3512,Z7567,Z3512,Z3512⟩⟩,⟨⟨Z794,(R Z5040 u124 124),Z794,Z794⟩,⟨Z1762,(R Z5713 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2512 57),Z6923,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7769,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5307 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5959 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u117 117),(R (R Z7203 u75 75) u82 82),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4566,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5508 u63 63) u124 124) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R Z6775 u68 68),Z2207,Z2207⟩,⟨(R u126 Z3304 126),Z7440,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z667,(R (R Z4965 u63 63) u127 127),Z667,Z667⟩,⟨Z1659,Z5614,Z1659,Z1659⟩,⟨(R u62 Z2368 62),(R Z6855 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3609,(R Z7593 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z833,Z5217,Z833,Z833⟩,⟨Z1814,(R Z5743 u117 117),Z1814,Z1814⟩,⟨(R u116 Z2589 116),Z6988,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5431,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,(R Z6715 u68 68),Z2044,Z2044⟩,⟨(R Z2928 u104 104),(R Z7244 u75 75),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5536 u93 93),Z1461,Z1461⟩,⟨(R Z2240 u75 75),(R (R Z6795 u68 68) u82 82),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3372,Z7471,Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),Z4982,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,(R (R Z5646 u63 63) u127 127),Z1706,Z1706⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z6877 u68 68) u104 104),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3651,(R Z7668 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z954,Z5235,Z954,Z954⟩,⟨(R Z1842 u52 52),(R Z5770 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2648 116),(R (R Z7048 u75 75) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3862⟩⟩,⟨⟨⟨Z290,Z4445,Z290,Z290⟩,⟨Z1206,Z5457,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6735 u68 68),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7275 u75 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1565,(R Z5566 u93 93),Z1565,Z1565⟩,⟨Z2256,(R (R Z6813 u68 68) u104 104),Z2256,Z2256⟩,⟨Z3433,(R Z7516 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z739 71),Z5009,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,Z5673,Z1741,Z1741⟩,⟨(R Z2480 u64 64),(R Z6896 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3707,(R (R Z7736 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z1032,(R (R Z5257 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1924,(R Z5800 u124 124),Z1924,Z1924⟩,⟨Z2741,(R Z7088 u82 82),Z2741,Z2741⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4066 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),Z5265,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1935,(R (R Z5810 u63 63) u127 127),Z1935,Z1935⟩,⟨(R u62 Z2777 62),(R Z7102 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z296,(R (R Z4466 u63 63) u127 127),Z296,Z296⟩,⟨Z1223,Z5466,Z1223,Z1223⟩,⟨(R u121 Z2125 121),(R Z6741 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1585,(R (R Z5573 u93 93) u117 117),Z1585,Z1585⟩,⟨(R u12 Z2261 12),(R Z6820 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3446,(R (R Z7528 u28 28) u82 82),Z3446,Z3446⟩⟩,⟨⟨Z758,(R Z5017 u117 117),Z758,Z758⟩,⟨Z1750,(R (R Z5692 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2490,(R (R Z6903 u75 75) u82 82),Z2490,Z2490⟩,⟨Z3715,(R Z7744 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4114 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z5293,Z1106,Z1106⟩,⟨(R Z1973 u104 104),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2825,(R Z7185 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4530,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R Z5495 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2177,(R (R (R Z6759 u68 68) u75 75) u104 104),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R Z7407 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4935 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1640,Z5601,Z1640,Z1640⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z6840 u28 28) u68 68),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3525,Z7574,Z3525,Z3525⟩⟩,⟨⟨(R Z805 u76 76),(R Z5051 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1787,(R Z5723 u124 124),Z1787,Z1787⟩,⟨(R u121 Z2541 121),Z6942,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,Z7800,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6043,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z7215 u75 75),Z2888,Z2888⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4586 u63 63) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1376,(R Z5514 u93 93),Z1376,Z1376⟩,⟨Z2216,(R (R Z6783 u28 28) u68 68),Z2216,Z2216⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z678,(R Z4970 u93 93),Z678,Z678⟩,⟨(R u1 Z1674 1),Z5622,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6860 u68 68),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3615,Z7608,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R Z5222 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1819,Z1819⟩,⟨Z2633,(R Z6998 u28 28),Z2633,Z2633⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1189 20),Z5437,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2052,(R Z6720 u68 68),Z2052,Z2052⟩,⟨(R u57 Z2943 57),(R (R Z7253 u28 28) u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4671 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2245,(R (R Z6800 u68 68) u82 82),Z2245,Z2245⟩,⟨Z3382,(R Z7492 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4988,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨Z2434,Z6885,Z2434,Z2434⟩,⟨Z3665,Z7698,Z3665,Z3665⟩⟩,⟨⟨(R Z968 u84 84),Z5241,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1858 116),Z5776,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2693 116),Z7059,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5270,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1942,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1942,Z1942⟩,⟨(R u62 Z2786 62),(R Z7130 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4478,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R Z5471 u124 124),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2141,(R Z6745 u68 68),Z2141,Z2141⟩,⟨(R u57 Z3033 57),(R Z7308 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4922,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5579 u93 93) u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2273,(R Z6825 u68 68),Z2273,Z2273⟩,⟨Z3458,(R (R Z7541 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z771 12),Z5023,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,(R (R Z5703 u117 117) u124 124),Z1755,Z1755⟩,⟨(R Z2502 u104 104),(R (R Z6907 u28 28) u75 75),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3753,(R Z7751 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4195,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1977,Z1977⟩,⟨Z2837,(R (R Z7192 u28 28) u75 75),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4544,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5501 u124 124),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),(R Z6764 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3192 62),(R Z7413 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨Z1651,(R Z5606 u124 124),Z1651,Z1651⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6845 u28 28) u68 68),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3550,(R Z7583 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5056 u63 63) u124 124) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1791,Z5735,Z1791,Z1791⟩,⟨(R Z2556 u117 117),Z6959,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3786,Z7822,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5422 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6497,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2905 116),(R Z7223 u75 75),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4598,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u75 75),(R Z5518 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2223,(R Z6787 u68 68),Z2223,Z2223⟩,⟨Z3327,(R Z7452 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z683,(R (R Z4975 u93 93) u117 117),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5634 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),(R Z6865 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z7627,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z877 20),(R Z5226 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1825,Z5754,Z1825,Z1825⟩,⟨(R u116 Z2640 116),(R Z7037 u75 75),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3835⟩⟩,⟨⟨⟨Z268,(R (R Z4408 u93 93) u117 117),Z268,Z268⟩,⟨(R u20 Z1195 20),Z5445,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2083,(R Z6725 u68 68),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z7262 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4691 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1520 62),(R Z5548 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2249 12),(R (R Z6805 u68 68) u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3388,(R Z7501 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4998 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1731,(R (R Z5662 u63 63) u127 127),Z1731,Z1731⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3677,Z7708,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z976 20),(R Z5245 u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1893 u45 45),(R (R Z5782 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u116 Z2713 116) u124 124),Z7073,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R Z5275 u124 124),Z1082,Z1082⟩,⟨Z1955,(R Z5847 u117 117),Z1955,Z1955⟩,⟨(R u62 Z2792 62),Z7145,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4500 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),Z5476,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2161,(R (R (R Z6750 u68 68) u75 75) u82 82),Z2161,Z2161⟩,⟨(R u121 Z3060 121),(R Z7358 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4926,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1614,(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),Z1614,Z1614⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6831 u68 68),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3505,(R Z7553 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z777 12),Z5036,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1759,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1759,Z1759⟩,⟨(R Z2506 u104 104),(R Z6918 u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3759,(R (R Z7760 u28 28) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4210,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R Z7198 u75 75),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4552 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1361,Z1361⟩,⟨Z2194,(R Z6768 u68 68),Z2194,Z2194⟩,⟨(R u126 Z3202 126),Z7430,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨(R Z1655 u94 94),Z5611,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2364 62),(R (R Z6851 u68 68) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3589,(R Z7590 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),Z5212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5740,Z1805,Z1805⟩,⟨Z2585,Z6976,Z2585,Z2585⟩,⟨Z3803,(R Z7836 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4330,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1171 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,(R Z6559 u28 28),Z2038,Z2038⟩,⟨Z2913,(R Z7237 u75 75),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z421 65),(R Z4614 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5525 u93 93),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R Z2237 u75 75),(R Z6792 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3337,Z7467,Z3337,Z3337⟩⟩,⟨⟨Z693,Z4979,Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z5639 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u45 45),(R Z6870 u68 68),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3644,(R Z7648 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z922 20),(R Z5232 u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,(R (R Z5760 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u116 Z2645 116),(R Z7042 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3859⟩⟩,⟨⟨⟨Z287,Z4422,Z287,Z287⟩,⟨(R u20 Z1200 20),(R (R Z5453 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2099 57),(R Z6732 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7271 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4707 u63 63) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1558,(R Z5553 u93 93),Z1558,Z1558⟩,⟨Z2253,(R Z6810 u68 68),Z2253,Z2253⟩,⟨Z3425,(R (R Z7512 u28 28) u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z5005,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,Z5669,Z1736,Z1736⟩,⟨Z2472,Z6893,Z2472,Z2472⟩,⟨Z3694,(R Z7723 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5252,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u109 Z1902 109),(R Z5786 u124 124),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u124 124),Z7078,(R (R u116 (R Z2718 u84 84) 116) u124 124),(R (R u116 (R Z2718 u84 84) 116) u124 124)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4106 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R Z5281 u117 117),Z1100,Z1100⟩,⟨Z1968,(R Z5855 u124 124),Z1968,Z1968⟩,⟨(R u126 Z2815 126),(R Z7163 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5489,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2169,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2169,Z2169⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7399 u82 82),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4931,Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),Z5595,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u109 Z2332 109),(R Z6835 u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3515,(R Z7568 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z798,(R (R Z5041 u63 63) u127 127),Z798,Z798⟩,⟨Z1763,Z5714,Z1763,Z1763⟩,⟨(R u57 Z2515 57),Z6934,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3764,(R Z7771 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z5308 u117 117) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R (R Z6009 u68 68) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7204 u75 75) u82 82),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4568,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,(R Z5509 u93 93),Z1368,Z1368⟩,⟨Z2209,(R (R Z6779 u68 68) u82 82),Z2209,Z2209⟩,⟨(R u126 Z3305 126),Z7441,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z669,(R Z4966 u93 93),Z669,Z669⟩,⟨(R u1 Z1663 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2370 u45 45),(R Z6856 u68 68),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3610,(R Z7594 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5745 u124 124),Z1815,Z1815⟩,⟨(R u116 Z2598 116),(R Z6993 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4344,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,Z5432,Z1177,Z1177⟩,⟨Z2047,(R Z6716 u68 68),Z2047,Z2047⟩,⟨(R u57 Z2938 57),(R (R Z7248 u28 28) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4660 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1469,(R Z5537 u93 93),Z1469,Z1469⟩,⟨(R Z2241 u75 75),(R (R (R Z6796 u28 28) u68 68) u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3373,(R Z7479 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),Z4984,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1712,Z1712⟩,⟨(R u109 Z2428 109),(R Z6878 u68 68),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3656,(R Z7688 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z958,Z5236,Z958,Z958⟩,⟨(R Z1844 u52 52),Z5771,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2649 116),(R Z7049 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3863⟩⟩,⟨⟨⟨Z292,Z4447,Z292,Z292⟩,⟨Z1210,Z5458,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z6737 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7278 u75 75) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1574,(R Z5567 u93 93),Z1574,Z1574⟩,⟨(R u12 Z2257 12),(R Z6814 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3437,(R Z7518 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z740 71),(R Z5010 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R Z5676 u117 117),Z1743,Z1743⟩,⟨Z2481,Z6897,Z2481,Z2481⟩,⟨Z3708,(R Z7737 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z1041,Z5258,Z1041,Z1041⟩,⟨Z1925,(R (R Z5801 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2744,(R (R Z7090 u82 82) u104 104),Z2744,Z2744⟩,(R (R Z3971 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31083 ok31083)
