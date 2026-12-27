import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1080949679992668188) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181763) (lf 6493947543058389352456) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175194343) (lf 7453340374375221149722) (lf 16175194343) (lf 16175194343))) (node (node (lf 614411) (lf 94561624227851) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1026922976333217846) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 7231817308207136849932) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 7453367401470543560740) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570256915) (lf 1144046255204073483) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 9372026958916594040896) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 7453178241490100633620) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 12752191550) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 131953878499386) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107381) (lf 765696606900404250) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315872) (lf 7969732112650693017622) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597))) (node (node (node (lf 1597579) (lf 12080701492) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 864785691287486508) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276495052932) (lf 91268592222216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 24696987696) (lf 8191093047033168429088) (lf 24696987696) (lf 24696987696))) (node (node (lf 112711552966797) (lf 116557561364534) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 131948912115766) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101190349) (lf 7010501415318493364236) (lf 15101190349) (lf 15101190349)) (node (lf 140203773386943) (lf 7969876236634862157862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 1008926169741606984) (lf 101716973740197) (lf 101716973740197)) (node (lf 16644776148) (lf 7305658332095684329492) (lf 16644776148) (lf 16644776148)) (node (lf 3244331) (lf 7969876249829001691198) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 15301640264) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 118759604789336) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 7453340372176197894166) (lf 15504007363) (lf 15504007363)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9371900847131911159852) (lf 15503581351) (lf 15503581351)) (node (lf 126457193447558) (lf 7453376393276635529224) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 7453340377673756033056) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1144016568389681163) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 8486367067296275890234) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 891813890684928012) (lf 5704933443) (lf 5704933443)) (node (lf 3514795) (lf 12349423658) (lf 3514795) (lf 3514795))) (node (node (lf 10134634630) (lf 102266661453876) (lf 10134634630) (lf 10134634630)) (node (lf 34638307581975) (lf 1144050653250650184) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 12349243412) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 8781623064364780814404) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 16443326538) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391780423) (lf 6125039693076896153626) (lf 65428391780423) (lf 65428391780423)) (lf 3244399))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 101166882275464) (lf 1035926877187407924) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698520779) (lf 7305577262904345001996) (lf 14698520779) (lf 14698520779)) (node (lf 991351) (lf 7453250307880231714852) (lf 991351) (lf 991351))) (node (node (lf 3288604689) (lf 1144030862041055243) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 954868679756546112) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 5682272796012252938260) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 12349472816) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 14227767350) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 1103464381204840456) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 122055723565076) (lf 123710025195679) (lf 123710025195679)) (lf 3408193)) (node (node (lf 1008894837821505680) (lf 136355548954736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869298094524989600) (lf 8191020976244990836744) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040878251) (lf 90170288537626) (lf 16040878251) (lf 16040878251)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 7453178234893030866952) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203907735783) (lf 7969876230037792391194) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 954868679756480566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 84671790792716) (lf 7449731143) (lf 7449731143)) (node (lf 136905573990584) (lf 8191264186018032074788) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161191059) (lf 10469425180) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1008918473160097864) (lf 12550840499) (lf 12550840499)) (node (lf 6510288969) (lf 6272613642368306118676) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 999906881764573252) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 116561118134336) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 16442933274) (lf 12953559213) (lf 12953559213)) (node (lf 15101321377) (lf 7453250300183650320406) (lf 15101321377) (lf 15101321377)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1138742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 918828887084433452) (lf 15369281669) (lf 15369281669)) (node (lf 43435608825923) (lf 7305703361494888349704) (lf 43435608825923) (lf 43435608825923)) (node (lf 974931) (lf 7305676353091263610912) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 131948911968267) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123788) (lf 1144030862041055286) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101173905) (lf 7305658327697637818380) (lf 15101173905) (lf 15101173905)) (node (lf 140203706269886) (lf 8191246172719034187814) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117110136348821) (lf 105564659515436) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 1117012562409111624) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 828755799856988180) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 8191246185913173721150) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 17046683720) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 12751642686) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 7305793441184017317910) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 14630871130) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 9371954890327439704108) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 8191264170624869285896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019663920054450) (lf 7453376406470775062560) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433735) (lf 1144019866924613643) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 954865381221662778) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 7231979437793722482700) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529))) (node (node (lf 32437673615379) (lf 116560312827956) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437512784544503578646) (lf 9150593983432754987092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 104463537258516) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 111063962566726) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164884652048) (lf 139652607492186) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421881) (lf 5534653800828964536328) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400238163494748198) (lf 7010483408616565243930) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375473))) (node (node (node (lf 1122313) (lf 810733698323546123) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 8265096207105371308084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 5682272791614206427148) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 7231916400593078714404) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187981) (lf 1117012563684425818) (lf 1187981) (lf 1187981)) (node (lf 132504104607919) (lf 1080969471201968192) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070630109380) (lf 7305586274501646270484) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227927) (lf 7453367408067613327408) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539944263818) (lf 15435874358) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 1103492968507588616) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612319) (lf 828747003898052630) (lf 140202699612319) (lf 140202699612319)) (lf 3547567)) (node (node (lf 1008911880453062800) (lf 810733699665920028) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6644342851) (lf 6493929528659879837704) (lf 6644342851) (lf 6644342851)) (node (lf 15973761194) (lf 7453232287984164061210) (lf 15973761194) (lf 15973761194)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 837764092583657516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 7453205256490795139080) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718415) (lf 8191264180520473935898) (lf 17114718415) (lf 17114718415))) (node (node (lf 80999653353768227677749252) (lf 98965106786356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 1116998268757737526) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1827023) (lf 7010483400919983849484) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1117004865827602504) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7305631310497920057364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 13289062470) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 126456722931776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12684992669) (lf 134702523777060) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 855785094336987158) (lf 6913040483) (lf 6913040483)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1026915279751938092) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 891813890416492552) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 7453277327278972731424) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 864793387331960843) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1117012562409111606) (lf 3288719403) (lf 3288719403)) (node (lf 123159128408208) (lf 7305676342096147333132) (lf 123159128408208) (lf 123159128408208)) (node (lf 3195139) (lf 111061815083046) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 119858310889516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103915996881045) (lf 1117015860944044104) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154224275482) (lf 828759098391920660) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 118760007204926) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 119860995244116) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 1103500669115629636) (lf 140200551866527) (lf 140200551866527)) (node (lf 1603345245796859940) (lf 7969885235038023893014) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 15301640203) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 8043618184630142189620) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 118756383326216) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 111061412429856) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 954875280517398604) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1116994970222919738) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7453367388276404027404) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 108863060230186) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 126455917625396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8412724223781565628506) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 107762072190996) (lf 6510338127) (lf 6510338127)) (node (lf 3473723) (lf 130855172161606) (lf 3473723) (lf 3473723))) (node (node (lf 106113677910173) (lf 136354475212896) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 7453115184498247565320) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 7969714100451206758426) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 1188989884648439812) (lf 864776894657298443) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745468587) (lf 8412697181293080428596) (lf 11745468587) (lf 11745468587)) (node (lf 1495237412451287052) (lf 7453160222693544607756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114800375) (lf 909828290805055524) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 1080987063388209163) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 8043735284817523802176) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376071239) (lf 6051225691885624573972) (lf 6376071239) (lf 6376071239)) (node (lf 3195163) (lf 7969885249331675054128) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 105565599039546) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1103490769752735756) (lf 105015911276699) (lf 105015911276699)) (node (lf 9371954918371161129118) (lf 7969687076654419230742) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162443)) (node (node (lf 2886000675) (lf 864776895194464284) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 7453160220494521352200) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 7305676349792728727578) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 10470121500) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 1144008871808253996) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 6494001586253917896712) (lf 125908377182341) (lf 125908377182341)) (node (lf 9372026984762097385646) (lf 7231862355198526914592) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95118293082253) (lf 1116991672963498036) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 119852807815222) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 7969714092754625363980) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 999900283486847014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 1026937269984591944) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 6272631656766815633428) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 999917876880851032) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 13690830920) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956091) (lf 909823889604427824) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876195) (lf 972878684648833046) (lf 1876195) (lf 1876195)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 1138760) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1144008871808401452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6912860231) (lf 104462731952136) (lf 6912860231) (lf 6912860231)) (node (lf 2007251) (lf 909828290536620064) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1026922976333217803) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1144050653250650166) (lf 3154468903) (lf 3154468903)) (node (lf 131956429389968) (lf 7010555458514021908492) (lf 131956429389968) (lf 131956429389968)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1117018059967332424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 96766955749396) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 108864805060676) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 13288513606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099004218327990436) (lf 8191327228716233981974) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (node (lf 828759099600830600) (lf 954862082686779444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175202411205714526218) (lf 5682263784414951669772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007221) (lf 130852622024736) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 981901276328181844) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 9371972912422530613306) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308436063486623812) (lf 111060070252556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162383) (lf 111062083518506) (lf 3162383) (lf 3162383))) (node (node (lf 102814874558611) (lf 12482723894) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 9150666044325327929434) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604047) (lf 108861583835156) (lf 8523604047) (lf 8523604047)) (node (lf 3277119) (lf 130856782774366) (lf 3277119) (lf 3277119))) (node (node (lf 123705863938193) (lf 136354743648356) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305118384) (lf 5903624711100845686792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 828752501724708890) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627))) (node (node (node (lf 1138699) (lf 1026906486007955484) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 9150611980239078457396) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 6272586616372495335436) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 7305766427282834440228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1144037459983581280) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 9150611986836148224064) (lf 16174686353) (lf 16174686353)) (node (lf 6375923735) (lf 828747003763834900) (lf 6375923735) (lf 6375923735)) (node (lf 3375389) (lf 118759067680816) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635348) (lf 119859250413626) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844155546) (lf 1103492969312894996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690018337) (lf 828750302432985110) (lf 53332690018337) (lf 53332690018337)) (lf 3457357)) (node (node (lf 12013838499) (lf 981870486714122268) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 5903651732698609958920) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291503) (lf 7453277323980437848090) (lf 69826438291503) (lf 69826438291503)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1116978477548503068) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 828747002958528520) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114734831) (lf 7969849208440028119066) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155211) (lf 837764092583575563) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1035930175722176566) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 7453376408669798318116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134659219) (lf 1144050654123114616) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9372062987713613070400) (lf 3959857203) (lf 3959857203)) (node (lf 6510288981) (lf 7969687075554907602964) (lf 6510288981) (lf 6510288981)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 136351925076026) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 1103490770692259866) (lf 12685107373) (lf 12685107373)) (node (lf 193520556769312) (lf 7305658333195195957270) (lf 193520556769312) (lf 193520556769312)) (lf 3473749))) (node (node (node (lf 1335443) (lf 12080734260) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 8043645201829859950636) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 6494019600652427411464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194289) (lf 7453232291282698944544) (lf 16175194289) (lf 16175194289))) (node (node (lf 6346382602072256233604) (lf 119852807667723) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 136347495497782) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174932173) (lf 7453223273088327909388) (lf 16174932173) (lf 16174932173)) (node (lf 140204243271902) (lf 107763280150566) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 1026940568519524424) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644833497) (lf 7453232284685629177876) (lf 16644833497) (lf 16644833497)) (node (lf 3260715) (lf 107764890763326) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 15435874376) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 134704671424600) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 7969849206241004863510) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457663250566) (lf 7969885227341442498568) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859795) (lf 104464342564896) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 105562176553024) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 8855301948771138011194) (lf 11879702699) (lf 11879702699)) (node (lf 745555) (lf 909828289194442764) (lf 745555) (lf 745555)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567))) (node (node (lf 10604437638) (lf 105565196386356) (lf 10604437638) (lf 10604437638)) (node (lf 65425170161687) (lf 8412697198885266473044) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060489244826) (lf 7305766418486741418004) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359031) (lf 122058944790596) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 16443441240) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 6272613645666841002010) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 101166882259080) (lf 1080962874132201524) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698537163) (lf 7453151215494289850380) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 7969759141945038684196) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 1144030862913814612) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 981890277923422272) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530389) (lf 5903633724897170210836) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 14630469686) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862863) (lf 130851816718356) (lf 140202833862863) (lf 140202833862863)) (lf 3440961)) (node (node (lf 1008911880453079196) (lf 139654083887216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 81372987424776) (lf 1597507) (lf 1597507)) (node (lf 16040681643) (lf 6272640667264605274138) (lf 16040681643) (lf 16040681643)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 810742495758942252) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 7969687068957837836296) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735727) (lf 107762474844186) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 98959670804491) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 981890277923356726) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (node (lf 3113076) (lf 111061680865316) (lf 3113076) (lf 3113076))) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1026932871938015304) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 828750302298767380) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 13154844740) (lf 3293473) (lf 3293473))) (node (node (lf 103914654638229) (lf 119859653066816) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 909815093511405600) (lf 12953559197) (lf 12953559197)) (node (lf 15101272225) (lf 7305703369191469744150) (lf 15101272225) (lf 15101272225)) (lf 3408215))) (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 954857684640268332) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528771) (lf 7453277314084833198088) (lf 4899528771) (lf 4899528771)) (node (lf 974899) (lf 7453250305681208459296) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 136347495350283) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 1008926169741606966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174915729) (lf 7453232280287582666764) (lf 16174915729) (lf 16174915729)) (node (lf 1148553160883421374) (lf 108862791794726) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136283269) (lf 11543314476) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447589) (lf 1144034160575987784) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 7010528441314304147476) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506477) (lf 108864402407486) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 116561923440716) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 16443228222) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603345245797105732) (lf 7969876227838769135638) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 9150620983040286703660) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 111059801817096) (lf 48933166964745) (lf 48933166964745)) (node (lf 991349) (lf 8191246169420499304480) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 116557561364552) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 981886979388538938) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 7305766414088694906892) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 7969876238833885413418) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 119858847760436) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 8486529211176512684116) (lf 12953526453) (lf 12953526453)) (node (lf 6510338139) (lf 7305793440084505690132) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 8191327255104513048646) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 125359358771296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 5682227753418909384712) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 7231844337501482516506) (lf 131407143526599) (lf 131407143526599)) (lf 3408241))) (node (node (node (lf 1188959098322862084) (lf 810733704162213916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994520702001000833034) (lf 8412670159695316156468) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 5903633720499123699724) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 7453277329477995986980) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 1144034161448697946) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 1116998268757803072) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109332) (lf 7453160227091591118868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277079) (lf 7969876242132420296752) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 16107044918) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 1103500665089097736) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621479630) (lf 7010456384819777716246) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293511)) (node (node (lf 1335331) (lf 8043591149838238384156) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 7010438362724686807048) (lf 5033746499) (lf 5033746499)) (node (lf 15973564586) (lf 6494019610548032061466) (lf 15973564586) (lf 15973564586)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 10469212167) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 864785690750533676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 87970057289736) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114718383) (lf 111061009776666) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 981883680853491723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1144019866924613686) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 7231844329804901122060) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 7453277330577507614758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1144026463994478664) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426865737) (lf 7453205263087864905748) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 972888582535184458) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 131954281152576) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7084401006900703232156) (lf 1103500666968145956) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806339) (lf 882806692101259286) (lf 6778806339) (lf 6778806339)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 1035922479140896812) (lf 30239724199971) (lf 30239724199971)) (node (lf 6912811079) (lf 909828288926007304) (lf 6912811079) (lf 6912811079)) (node (lf 13651122103079349665842) (lf 8191147090228696973344) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647185) (lf 102263641669690) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1144039658134208566) (lf 3288719399) (lf 3288719399)) (node (lf 131955221430416) (lf 7453250294686092181516) (lf 131955221430416) (lf 131955221430416)) (node (lf 3219847) (lf 8191327237512327004198) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 123156845821996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 1144037459110920264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558297154224209946) (lf 7010555462912068419604) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 122058542137406) (lf 3244337) (lf 3244337))) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299262110) (lf 13154295876) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 8191246163922941165590) (lf 125909316706469) (lf 125909316706469)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 15301959780) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 864790089333997620) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 122054918258696) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040053) (lf 8781559994178788212768) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 1117004865827602443) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1144016568389795898) (lf 16040452263) (lf 16040452263)) (node (lf 981901281160872082) (lf 7453376395475658784780) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 8781541985277836836906) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 131953475846196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261812) (lf 9150593986731289870426) (lf 136352328261812) (lf 136352328261812)) (node (lf 8523620447) (lf 7453376399873705295892) (lf 8523620447) (lf 8523620447)) (node (lf 3506491) (lf 118760812511306) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 76974940848136) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 87971265249306) (lf 131407143297191) (lf 131407143297191)) (lf 3539313))) (node (node (node (lf 1188989885118226438) (lf 954848892238331932) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11611234467) (lf 8855419039062914973748) (lf 11611234467) (lf 11611234467)) (node (lf 182524098150412) (lf 82472767504396) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130791) (lf 972878685588357156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 1117015861950873696) (lf 1319057) (lf 1319057)) (node (lf 132504104607917) (lf 9371900858127027437632) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376071191) (lf 6125012668180596998164) (lf 6376071191) (lf 6376071191)) (node (lf 3244315) (lf 108863462883376) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 12482838586) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 16442818572) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621381278) (lf 84672461881366) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3260747)) (node (node (lf 6644129827) (lf 9150449837458353291292) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 7969669054559328321544) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 7453250302382673575962) (lf 69826572574823) (lf 69826572574823)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 11543830572) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 7084387488397454164012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 7305658325498614562824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1974385) (lf 7305649331493499338784) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 1144013269854748683) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 123151745351734) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8191075021639542636556) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884026638398) (lf 7453340380972290916390) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10182836931262867980292) (lf 126454307012636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11363716796102272647188) (lf 1035944469373550664) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007636) (lf 6493992585651732906004) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326247) (lf 14497022040) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 14227767368) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 134703463465030) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 999900282413105174) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 13691314252) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8043735273822407524396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 972878685319921696) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 1080966172666970123) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 864793387868880954) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 7453277316283856453644) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 7969786166841337839658) (lf 3416479) (lf 3416479))) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 1080990361923141704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 891813891221798932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (node (lf 1144019871287591070) (lf 16443293766) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 134155788124324) (lf 118757322850326) (lf 134155788124324) (lf 134155788124324)) (lf 3424615))) (node (node (node (lf 188423) (lf 16107044875) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 981883680853655604) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 7305658340891777351716) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 9371981919621785370682) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 118756651761676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211535) (lf 118758665027626) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 12885426230) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 9371972933313251541088) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 111060607123476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 7305577260705321746440) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108012517094375590) (lf 7305649328194964455450) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506547))) (node (node (node (lf 106507) (lf 1026906486276390940) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 9150620987438333214772) (lf 12550758563) (lf 12550758563)) (node (lf 13758931085) (lf 6493947545257412608012) (lf 13758931085) (lf 13758931085)) (node (lf 206716307161204) (lf 7453340379872779288612) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 1117018059967332363) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 9371972915721065496640) (lf 132504104607889) (lf 132504104607889)) (node (lf 7986536471) (lf 7010456383720266088468) (lf 7986536471) (lf 7986536471)) (node (lf 3391773) (lf 891817192172601406) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635340) (lf 123157785346106) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 846779546229620890) (lf 1103489670912180246) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193520556818520) (lf 7453205264187376533526) (lf 193520556818520) (lf 193520556818520)) (lf 3490125)) (node (node (lf 15235063971) (lf 1008892084880998428) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 6051225685288554807304) (lf 14161633475) (lf 14161633475)) (node (lf 13503521126143398363182) (lf 7969786158045244817434) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1144000075715379228) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 7010456377123196321800) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194319) (lf 7305793443383040573466) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269899) (lf 1008900880973791243) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1116994970222805046) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 7969885242734605287460) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 954875276826345544) (lf 3557187603) (lf 3557187603)) (node (lf 5973385289) (lf 84672327663636) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 909834889216999492) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 139650460008506) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 909811794976522266) (lf 12685107357) (lf 12685107357)) (node (lf 15101321433) (lf 7453232285785140805654) (lf 15101321433) (lf 15101321433)) (lf 3490133))) (node (node (node (lf 1597587) (lf 1105974) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 8855301941074556616748) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 7305676339897124077576) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175186096) (lf 8191102054232423186464) (lf 16175186096) (lf 16175186096))) (node (node (lf 7526974222789667537028) (lf 119856096297014) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580123812) (lf 139646433034294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16175079631) (lf 7969732107153134878732) (lf 16175079631) (lf 16175079631)) (node (lf 140204243271870) (lf 7453376409769309945894) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 99516339626117) (lf 11543167020) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996995749) (lf 1035947767908483144) (lf 103915996995749) (lf 103915996995749)) (node (lf 136354476007636) (lf 91269397528596) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 7453376422963449479230) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 16107044936) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 909831586185822270) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859779) (lf 8191210135125922136086) (lf 1859779) (lf 1859779)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 14630838362) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 9371927868729675431980) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177349128326) (lf 8191246156226359771144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 7969876233336327274528) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 954868679756480523) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150449853951027707962) (lf 11879702695) (lf 11879702695)) (node (lf 680003) (lf 972878683977744396) (lf 680003) (lf 680003)) (node (lf 3383707) (lf 8191210146121038413866) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 12080185396) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 8486484175180238897236) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489179290) (lf 7453340371076686266388) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408183) (lf 130855037943876) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 131956025983066) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028256) (lf 16443490398) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 6493974574551758274586) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935))) (node (node (node (lf 1368199) (lf 17046683659) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1116991671688036404) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 7969660049559096819724) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 93469494558756) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1008926172627337306) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1026926274868215872) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 6272568606372032331796) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 104465416306736) (lf 3227925) (lf 3227925))) (node (node (lf 6862900449933387776138) (lf 15033172022) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584834533905444192282) (lf 1103490769484300296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862815) (lf 5903651740395191353366) (lf 140202833862815) (lf 140202833862815)) (lf 3506497)) (node (node (lf 8265006124671624773776) (lf 139654620758136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 5682272789415183171592) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 828753601236353050) (lf 15235375275) (lf 15235375275)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 7822230229749414133804) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289283) (lf 84671522357256) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718439) (lf 7453376403172240179226) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740957888517) (lf 837768490630152203) (lf 24740957888517) (lf 24740957888517)) (node (lf 1351106279510458380) (lf 1026926274868150326) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695947) (lf 6272613637970259607564) (lf 1695947) (lf 1695947)) (node (lf 2007229) (lf 118758262374436) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035940071326974024) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 7010483405318030360596) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 909835988728627270) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638221) (lf 123158187999296) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 1103492970118201376) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062240) (lf 7453277321781414592534) (lf 123709958062240) (lf 123709958062240)) (lf 3424599))) (node (node (node (lf 872488965) (lf 12482723851) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 981879282807144492) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 96766150443016) (lf 56629748359235) (lf 56629748359235)) (node (lf 811091) (lf 8191120068630932701216) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 136348770959414) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 1026940568519524406) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16175079569) (lf 91268860657676) (lf 16175079569) (lf 16175079569)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 112161729380396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 1026943867054456904) (lf 103916265447573) (lf 103916265447573)) (node (lf 50033349713947) (lf 7305676346494193844244) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 111063425695806) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 136353133035596) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 891820486211190852) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603345245797105700) (lf 107762206408726) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 981883680853508148) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 8781559980984648679432) (lf 48933166948361) (lf 48933166948361)) (node (lf 958565) (lf 108862389141536) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 125353654517832) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1026922976333332538) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 7453340366678639755276) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 107763548586026) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 123157382692916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 9150611997831264501844) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034767) (lf 7453367392674450538516) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 118760544075846) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225552) (lf 126458870415456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 5903588682303826657288) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 7305631313796454940698) (lf 131407143526567) (lf 131407143526567)) (lf 3441009))) (node (node (node (lf 9740205138888510980100) (lf 85771235541020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 9150539922645040398388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 182524098199620) (lf 828744804203675660) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986798647) (lf 7969786163542802956324) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 1026943869671735392) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1144019866924679232) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 8191029990041315360788) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293463) (lf 107763951239216) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 16643981366) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 720652914045222924) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008928926708908190) (lf 7305604289999667413014) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408201)) (node (node (lf 2617548835) (lf 85766739247132) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 7231799291609604079624) (lf 13356277955) (lf 13356277955)) (node (lf 15168258218) (lf 828755800259641370) (lf 15168258218) (lf 15168258218)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 94562832269356) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 7453223270889304653832) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773452495) (lf 8781559990880253329434) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 1008905281906409524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 112155286896694) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 7305631306099873546252) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640414) (lf 909828290939273254) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 981901273039798344) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 7969714097152671875092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 999910180299456586) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 136352327729216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 909818392046288934) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 891813891356016662) (lf 6913024067) (lf 6913024067)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 589831) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1080958476085690412) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302181955) (lf 12349145096) (lf 5302181955) (lf 5302181955)) (node (lf 2023669) (lf 855785095008075808) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 102259413696523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1117019159478976566) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069697327248) (lf 7969759128750899150860) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3227907) (lf 118758396592166) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 125355869110316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 1035953265466703944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558295504352788506) (lf 7305703368091958116372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 130854635290686) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (node (lf 1144019871287689390) (lf 16443277380) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 134155788370116) (lf 108861718052886) (lf 134155788370116) (lf 134155788370116)) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 8043645206227906461748) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 130851011411976) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 118757993938976) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 1117004867103031372) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8043735281518988918842) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7969885229540465754124) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7969903260431649685546) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 9150612001129799385178) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 7969885233938512265236) (lf 6376087631) (lf 6376087631)) (node (lf 3522875) (lf 122060286967896) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454623) (lf 126459138850916) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 5534689829625983565832) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 6272631660065350516762) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091))) (node (node (node (lf 9731907717) (lf 981870486713761803) (lf 9731907717) (lf 9731907717)) (node (lf 12550774955) (lf 9150566944242804670516) (lf 12550774955) (lf 12550774955)) (node (lf 13758980293) (lf 6051225687487578062860) (lf 13758980293) (lf 13758980293)) (node (lf 17114783975) (lf 12349374500) (lf 17114783975) (lf 17114783975))) (node (node (lf 1450129) (lf 1117015860944044043) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 8412697187890150195264) (lf 12953460881) (lf 12953460881)) (node (lf 5973270551) (lf 6272586620770541846548) (lf 5973270551) (lf 5973270551)) (node (lf 3277083) (lf 7969903263730184568880) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 112162668904506) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 1103475377126588436) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144036915530023070) (lf 6272613643467817746454) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293515)) (node (node (lf 11208532131) (lf 918820090991411228) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 8191029983444245594120) (lf 13624729795) (lf 13624729795)) (node (lf 62129856897103) (lf 93468823470106) (lf 62129856897103) (lf 62129856897103)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 837764093523214380) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 7453232278088559411208) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 24696987758) (lf 7453223284083444187168) (lf 24696987758) (lf 24696987758))) (node (node (lf 112711552868493) (lf 102258474139659) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 125351037042742) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 87970325725196) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388927) (lf 104464745218086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10182981046450943836164) (lf 131951865233436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461588500) (lf 1080980466318344264) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15034163412) (lf 7010501419716539875348) (lf 15034163412) (lf 15034163412)) (node (lf 3162411) (lf 14899675230) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 14630469704) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 111063023394890) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 12349259798) (lf 15369789603) (lf 15369789603)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 8412670155297269645356) (lf 11745419427) (lf 11745419427)) (node (lf 113263053914246) (lf 7453367386077380771848) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023651) (lf 999900283084193824) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1116994970222805003) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 7822284280641524072506) (lf 7449468971) (lf 7449468971)) (node (lf 696403) (lf 7969786150348663422988) (lf 696403) (lf 696403)) (node (lf 3449251) (lf 96768432144426) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 139649520484396) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307680279) (lf 1117019159478976584) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 909828289731313684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 8191327254005001420868) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 1103503968053215306) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 122055857782806) (lf 1892455) (lf 1892455)) (lf 3457383))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 1008905279020531764) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893214411) (lf 828743704692031500) (lf 13893214411) (lf 13893214411)) (node (lf 8523817079) (lf 7453232293481722200100) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 9372062984415078187066) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308434414017740820) (lf 122055186694156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 909828291610361904) (lf 3244303) (lf 3244303))) (node (node (lf 120409073885339) (lf 589878) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 9150621013826612281444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 8781559987581718446100) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)) (node (node (lf 123708011454609) (lf 136354877866086) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 7453151213295266594824) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720617126) (lf 7453223280784909303834) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539315))) (node (node (node (lf 221195) (lf 1116978477548142603) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 102259413696566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 828747003226963980) (lf 112713499443340) (lf 112713499443340)) (node (lf 1693419988264583256) (lf 7969849213937586257956) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 9150620994035402981440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856315781190) (lf 7231817312605183361044) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3440925) (lf 909831590682116158) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 125356808634426) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 1103490770423824406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457315872) (lf 87970996813846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375445)) (node (node (lf 11476983971) (lf 1026906483658915868) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 6125012661583527231496) (lf 15235375299) (lf 15235375299)) (node (lf 13503584177088541343790) (lf 891813891624452122) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3506557))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8043735265026314502172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 7305604282303086018568) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194287) (lf 7453367395972985421850) (lf 16175194287) (lf 16175194287))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 105557948629046) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 7969687071156861091852) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 108862657576996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 981896874993221704) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 6051252713483388846100) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 972885284000301124) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 12885491776) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559221) (lf 1103492969715548186) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179297) (lf 91269531746326) (lf 123710025179297) (lf 123710025179297)) (lf 3539285))) (node (node (node (lf 1597603) (lf 442379) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 9371810775139363586092) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 91270202834976) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 125351036895243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1035944469373550646) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079629) (lf 90169349013516) (lf 16175079629) (lf 16175079629)) (node (lf 140204243140798) (lf 7969885243834116915238) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996995733) (lf 1080983764853276744) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 6494019607249497178132) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 7969885257028256448574) (lf 3375405) (lf 3375405))) (node (node (lf 4228112411) (lf 16643981384) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 1103492972131467326) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 104463671476246) (lf 1859747) (lf 1859747)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 14630469643) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 9150593961442522431532) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 108860778528776) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 107762877497376) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 1008911876090232843) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 918836583665827898) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 12349177868) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 104465013653546) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 112162266251316) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578662) (lf 9150566961834990714964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 8191210134026410508308) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424567) (lf 7969903275824812474438) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 136354072559706) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926222913568) (lf 5460866824533992112136) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 828750302701420570) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703))) (node (node (node (lf 1630343) (lf 17046790270) (lf 1630343) (lf 1630343)) (node (lf 25841543503907) (lf 8043735278220454035508) (lf 25841543503907) (lf 25841543503907)) (node (lf 8043708269824413548682) (lf 81373255860236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1040503) (lf 7010555471708161441828) (lf 1040503) (lf 1040503))) (node (node (lf 11879456909) (lf 1117012562409111563) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 1035933474257174592) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 7010438369321756573716) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 7305793455477668479024) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 15301640246) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 909801899371872264) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202699612367) (lf 6272586621870053474326) (lf 140202699612367) (lf 140202699612367)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 774704902646890524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5570601027) (lf 5903633718300100444168) (lf 5570601027) (lf 5570601027)) (node (lf 15973761226) (lf 7305658335394219212826) (lf 15973761226) (lf 15973761226)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 7305631303900850290696) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911055) (lf 108861986488346) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 864790088797028363) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 1035933474257109046) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695943) (lf 828750301761896460) (lf 1695943) (lf 1695943)) (node (lf 1999036) (lf 7305676356389798494246) (lf 1999036) (lf 1999036))) (node (node (lf 12013756563) (lf 10469572636) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1080976068271767624) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 7231844334202947633172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 999907981276201030) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 125357211287616) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 10738376736) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 7969786155846221561878) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 12483387450) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1008900880974020652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 855785093397463048) (lf 5302198343) (lf 5302198343)) (node (lf 811059) (lf 7305703374689027883040) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 139646432886795) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1080983764853276726) (lf 1433647) (lf 1433647)) (node (lf 131956429406412) (lf 6494019602851450667020) (lf 131956429406412) (lf 131956429406412)) (node (lf 3187075) (lf 8191264187117543702566) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 116559775957036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 1035951066443415624) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 7453250299084138692628) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 8191327250706466537534) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 139651667968076) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 1103490773510832196) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604253569890156580) (lf 7453376400973216923670) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 1026919677798301748) (lf 12416508041) (lf 12416508041)) (node (lf 1477229061188665412) (lf 8191327221019652587528) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 958549) (lf 8191264183819008819232) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 139647037456456) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1035930175722291258) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 104463000387596) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7453376411968333201450) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 125356405981236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 9371981933915436531796) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 8191237155624174780436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 122059079008326) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516209168) (lf 131956428636256) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691389089) (lf 7305541231908302716936) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 7453205266386399789082) (lf 135805726941383) (lf 135805726941383)) (lf 3457393))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 9371900851529957670964) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524098199564) (lf 7305586270103599759372) (lf 182524098199564) (lf 182524098199564)) (node (lf 974903) (lf 96768029491236) (lf 974903) (lf 974903))) (node (node (lf 1187977) (lf 1035951068658057312) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 8043699256020504772672) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070629994644) (lf 82473304375316) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162395) (lf 7453376415266868084784) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 17046683702) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 1103475376589717516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621479582) (lf 7453178242589612261398) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3490121)) (node (node (lf 2885984291) (lf 837755297430192156) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 7305586267904576503816) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 7010528444612839030810) (lf 130857051963562) (lf 130857051963562)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 10469212171) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 981879282806997036) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 90169080578056) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773452463) (lf 118757591285786) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017453136196747268) (lf 1116991671687872523) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 116553870278710) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7453205258689818394636) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 972878685722574886) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 1008922871206674504) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449987481672) (lf 87970862596116) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3260711) (lf 13557497930) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 139650862661696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356244535) (lf 909820591069544490) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 909828289865531414) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 1105992) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1116987273641525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151012419) (lf 7453340364479616499720) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007267) (lf 891813892027105312) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 954865381221548043) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1144040757645852726) (lf 7449485359) (lf 7449485359)) (node (lf 131956429406352) (lf 93467883945996) (lf 131956429406352) (lf 131956429406352)) (node (lf 3293443) (lf 122056931524646) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519248516) (lf 126455380754476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 1080989262411497544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287405265141786) (lf 7453277320681902964756) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 7453376426261984362564) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287689374) (lf 1103500669249847366) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 134155788370084) (lf 111060741341206) (lf 134155788370084) (lf 134155788370084)) (lf 3359079))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 12416589961) (lf 918833285130944564) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 122056528871456) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 981901273039798283) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 9371900854828492554298) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 8191264189316566958122) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115739) (lf 9371972930014716657754) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604059) (lf 8191246162823429537812) (lf 8523604059) (lf 8523604059)) (node (lf 3211583) (lf 130856380121176) (lf 3211583) (lf 3211583))) (node (node (lf 106113677893777) (lf 131956697071716) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 5682263782215928414216) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 6493992588950267789338) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859))) (node (node (node (lf 79174032212100) (lf 1008892084880637963) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 9150593965840568942644) (lf 11745452195) (lf 11745452195)) (node (lf 13758980237) (lf 6125012663782550487052) (lf 13758980237) (lf 13758980237)) (node (lf 139654621749478) (lf 7231979450987862016036) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1204243) (lf 1144037459110920203) (lf 1204243) (lf 1204243)) (node (lf 16174817457) (lf 9150566950839874437184) (lf 16174817457) (lf 16174817457)) (node (lf 6376022039) (lf 6493947549655459119124) (lf 6376022039) (lf 6376022039)) (node (lf 3293467) (lf 111062486171696) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 116560715481146) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 1103489670777962516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 6493974572352735019030) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 11476967587) (lf 954848888547246108) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 82472499068936) (lf 14161600707) (lf 14161600707)) (node (lf 69826438291535) (lf 828759098794573850) (lf 69826438291535) (lf 69826438291535)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 11543863340) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 9371783753541599313964) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878448541828) (lf 8191102041038283653128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723713584) (lf 7969732118148251156512) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112711552835717) (lf 105557411676171) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 126450682888246) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 6493992581253686394892) (lf 16040845519) (lf 16040845519)) (node (lf 140204310257855) (lf 7305793449980110340134) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447603) (lf 1117009263874179144) (lf 103916265447603) (lf 103916265447603)) (node (lf 136354476007636) (lf 6272640663966070390804) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 7453367415764194721854) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 15033172040) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705583) (lf 134703731900490) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 7305766419586253045782) (lf 1892579) (lf 1892579)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 9150539918246993887276) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 107761266884616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 12349341728) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 1116994971498381370) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8412580091001303466042) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 96766418878476) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 909828291207708714) (lf 3482023) (lf 3482023))) (node (node (lf 86871553228934) (lf 12080037940) (lf 86871553228934) (lf 86871553228934)) (node (lf 30239992635415) (lf 1117024657037197384) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 972878684514615316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 118760409858116) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 13556949066) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 6051252716781923729434) (lf 61029808365607) (lf 61029808365607)) (lf 3539303))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 101166211170440) (lf 1026919677798449204) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980291) (lf 7010429357724455305228) (lf 13758980291) (lf 13758980291)) (node (lf 8121147495) (lf 7969741127546529169444) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 918839882200711232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486509076) (lf 130851279847436) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260687) (lf 972878686393663536) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820755) (lf 13690830902) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629402) (lf 1103463281693196296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862875) (lf 118757188632596) (lf 140202833862875) (lf 140202833862875)) (lf 3375425)) (node (node (lf 864779649745649808) (lf 139653412798566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194036617376) (lf 7969660047360073564168) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040878283) (lf 7969732114849716273178) (lf 16040878283) (lf 16040878283)) (lf 3252619))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 954865381221548086) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7010456379322219577356) (lf 1695823) (lf 1695823)) (node (lf 206716307144792) (lf 104464611000356) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5570224147) (lf 1117019160754192486) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 9371981922920320254016) (lf 1466419) (lf 1466419)) (node (lf 12618104422855913029654) (lf 7305604288900155785236) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3490077) (lf 999903583229689918) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305586188) (lf 126456320278586) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559227) (lf 1103492969447112726) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 7453223278585886048278) (lf 193520556818464) (lf 193520556818464)) (lf 3391829)) (node (node (lf 12013854883) (lf 1035913683047874588) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 6272586614173472079880) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 909828290133966874) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p28261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43563f786eea1a701ec06d8287006e0242868c0f90275433e04281bb217d43360828028a1970c0c7b950c9836204f2863c1b101a543160238f88a18719a47b950c180ba08e236fc6df0169428602e90a0a17f03d485ec49101a540de81b8094a1770b9c06950b981d206623e9c7d30ed21d9c1e350b782de077a85ac27f05bd42ce001806aa1630ae480150af81e20782856c3d703bd42ae1a086eca15309b4003814ca14f00b404a4a27a0b21c8250dc4ab01a50d5e1ab8f728db31b6405a4a139436289c1ce8a12a00b401411c47d78fee1f5c31950a5809e3e8a814c059205110f61f6843ca14701640395029806201aa806c0dd05661bb2171c3c105c51bb602c86cf0f3e1c6411b800700064032367c0590d9e1bb481447598f861d62359c0b50d660732850c0fd034a01fc1ac8341029a424439a86f2a13f1e7c392509b8206426a84ec0d1096d426e03181bf027d41960819064a1331e7c37b5037a06e02d284bc6db0169425682d81c6a127416436a509181fa04ea847c4c30a9614c2846c54b16b5422e0dc82c7077141e63259078a1130e641e15087900a1d363fb874ca10b1cd438350838f861c8a840c09120ff1c943cf86d6a0fb020c073829f208d41ee33d87f58d161f8c3fb87f48d831b043c250578ca2415a83cc65d0cf541de40287958fee1e5283ac7350e411f963f387e4a0e71b8405a477f8fee1dfa838c30306313ef638e8fbd05bd41be0f89043a086400a836c303062f194418b506b8cce154c34c462b8c561a2a834c307073a0d7a80fc0e5203d419e24980d2a06b038c81a4fff817603047ff506580c606f409e5063879e03ac0ef50578606415a807c269016a403c38f50618fde1c7282fc1c101a541763ef8714a0b71c1c82cc7df0d95414602e9050a0af0c5c7f3835e8e97200c3a55055819e0ef2812c71f204a0b82829c0431f294146017806a8da71fc4369472f8e5e0b827b9c6330d163dcc3ea414b8db21c7405a814b04d9413e36286989eff192c7bf504d9eda1eaa804c63320121eaa825cfa90b59412607490478096028a822c07f00ba07c4818904384d24106389903f8fe21c7a81ec1db07c140ee02e9030a07306740b980b5012640de36c87ef0da140d6041804101451b7636e80b4a0671c44818c1f1047140be0de902d80c6050a815c18903bd40a603580010275409e04882df0da640963f88730a0470224810c48d01a51cd63ef86e88d731ae439a501f810606247ff501d8fde1b9a357c05b0d5d406e02d803101ba400603580b520021b1a80cc7c30de9405e16883bca02b069409d50138fde1c42808c7f10de1403e3f886da8d6740043814169810a05a2357c0fd016a1b6436d86af0d661c0c37881c90a96053a38bc10302791bae37587c30e2d403609d806b0dce1fbc363500b8e0a1b8e3f886e2a013200c3ea50078d721c62802c719016a1ae4370500383e208da397c0b50e5e40063f786d89fff01240514ffd817602f41de4ffb90121f3e30f86bf8d7e1f3a7b7c6c50d2d05b6042816c876f19747b743b5876e03341da47498c121a92361c6c30e913f9e7f3874a83ff07fc10086489ff33fc42bd4ff78ce21a1632983510d091b0636087ea9eff1b147bf4ff58cbe19e20bcc14702f13dfe32e86988d771aec3fa8f7e8e731fdc39c4ff385ae0f0a7f5c66b086613f2400c68b0afe3fac3fa46c590021b143f9c7f30d153fc67ef87a29fdf194c34247a58afa193c25e87a51fb2136a7f6c7a70d821d941e247818cd21a623afc75f0e87200c3a146bd8f021af43fcc7f90d153fae3fb87a29fd320047f3c8030e6d1cee18c81fb8d1607ec39d4fe5838a3f8e1e28fe18ec23f7e35d87f50d153f7632983510d0d1f663ec86329fb71bf47ecc7e70f013f5e33886a49fab1e643d487528f27200c3c946838ca61a0a3bec4fd0efa1e2640187889fa71f9c39d4fd18c6e3de27e7c2cd04f93f3631e86370a321a0a7e5c6950c3a200440187c89f9315ec25cc7e50fce1e92257c4af017e12e27e3c66907360d1a7e2c64f0a0a12f426c4fc383ee0a6413e4fc187520dda7c8c3f51f213efe081812c9f7b1fbc3974fbb87060dea7dcc49b037e15b27dbc3890d1d3ed605f80cf03c13ece033843c9f6303ac03b4faf87020c241994fad818a032c0144fab8c9a16c47d4c68b0f5e07ee3f387f883f307e40fd86489f4f019c24a843c9f4b19c42b54fa3865e04b27d0c0670d0619cc2224f9f81d63e760d881de9f37127c0694f998212134a7cbc1b50ad93e56075879d80c201da0f4c7ef0f39078e0f480bb03c51a2632986889f27194c33886869f23022424a84669f1f196411385ba9f0f02241f78f869f1b123c2b7c06707da10fa2b5c56f019e15aa7c5c1b50b1212442b84f8980c203bc03b4f8788ea12342334f85891e10f27c1c68b07861fd43fb87609f0308b410e80288c571fe435e873b0fea1aec3f1862a9eff192c3454f7d8c723dee1c8868e9ef30e2c3474f778a5e3dd634587931ee7200c3f941fd83fa09f23d6c7f70f590a2e1458f718d161ca43e887fa9edf19ec34b87e11edb200c4004f6b8222059a33ec64b0cc619f27b4c4cb099a00a2315c67d0c560c5a7b3c2d90c413d96183839706b93d8e0fe82cb04853d862a584c30a5d3d7e2848f5a9ebb0b6414546798c9619e27adc433089d) (ReplayFast.packedGroup 6 0x69c1ac83c11f62348c813c10302813ec60b886cf038d3e5e06f90509f17039404180a303be398478fc38905493b3e07280830a5205bc05181df1d5f0e2434786370bd93a560a180729cc3039404180a31cbb0a8c347471981ee00441ac807f056a020c13685290e3e05bc3f880a30e6242d203bc07300ee37e47498eb900fa069c1ac82bf03e209b4392879f0dee1ba465d823b0dea38c406c81730e320a1473582551db91bd603190c8847701f407b8103029a05d469b407780e60ad411d86f51be601f40a18e2b01c20f043748cb302e6397403b8ebe9cbb00ac0228e61050e409a03bc0631cba040c09e80bb00ed39766598d2f006a38ac6f9817301c201f4813828704aa398237ac2b500fe07c40a186e90dea32146e782831b0b09a438f87f10e621bc237ac1f1056a1bd46618e3901b60a0c0b9871898c703dc0818529172b2e540b9817118c52e5664b81751a251bd60f886f505060a0412a8ca28deb0ad403f835904da1c7c3f887310e421f7c38786f1192e036c38c81750dea010c689471980fe0d6413687250f3e1b5c294800101211bc615a86f08deb05bc64b81751a26040c0968315065e387401b82108de738e40b88d3c8de303841e082de8dd30104071806300ed1b86134871f0e4a1fc43cf87310dae0b7c04883bf216d050e03181b1028514a603f81a706b243a40a6423b9d2237a411d8e23078203841ac82b50a523a52367c07f0e121c143e187f10e461bc4854452980fe095472e81ef05023ef4136423b80c606c409e8011047509ae840826a8477018c7d8407380e608ec79644459cf6095477e442980823e5211dc23b1bf23a4c75c8d8d080301f41ac82bf03e209b439083438fbe1ba40a9423b856a052c11d83431be63624659807d034e03f41a084010852398221ec1a702a642140e3442984aa3afa200c0db00ba01840f68037046e1c643cf86e10d6e02d400583e3086a3e1476743439b6e0d040f8807f00ba0ad41a18c850506410a1a1c34103e201fc02e82b506b243aa11dc2b51d2237a46c28cab00fe069c1ac80fd050609ac392879f0dee05340b981751c46414c69141f380821e720a9c1a700ba0d04848414b80820184071807680e708ec0a98e9b1dc638047618c371b4207cc0d280df03e201f4159805d029601ca11cc68f0712077a0a5c14b1a8a01240d281f100fa0acc02e8ba502de062472082e101d208e2170c1a501be1b2c3ef870703923dd47b0423981be08e4134871f0fe21b6c3828731016a0724170847f0aee186c25b423981be01ac0198f1f010609fc23d80a6829703f406f81f100fa0acc02e802f20a21b1c3f786ad0e22052c005823908fe0f8c21b8f2500ce0cf20f9c1a501be07c403e82b300ba07cc0b780738686411413485bd0e421c7c3ef87f10d961b6c0358073016a00cc21890de8687020c13f8281209239ea19ec05d067a111436385bd0fde40ca19ec06b006610f478f41f381fa069403e805d029e1bcc37887df0fe21b2c38a86db00d601cc11c80b5006610bc2de90de82a708ec2008e931d2230746f48d85056a01fc1ac805901be069c07e86cf06860cf437a8153029a149c0b78f971c460f040f98eaf08521c7c3f887050eae07341d185770d2215aa214c2b501d23e2a0f9c07f172a14a4214826d03e63dca7cbc16f0a4e037c02c807f056a03947c5871f0fe21b6c82080b51d5e11fc2c48f96a0831c7c3f886db21b93e2e03f808304da09ac0f7827f208e3972214c71f0fe21b6c21446f581be01641ac807f056a1bcc37a87df0f861b2c3918f8a8dcf016403546cf834e037c02c8359056a424437387ef0d8e016403f86cf0f3e1c947c5d0b304d9100620083411b6d100615f8401181237e46b780df03561bb2200c2bf00ba01f487681a7057e438475c423b88024104293823b20de3a4c7488c1d1bd232ac15a807f06b2037c0d3802d050609ac38f87250fe21e7c36d87570dae02440b781731c4643747578f8b077e43962c481e29f170ad41d186911f15437606f8059056a10a2837c34121ba35ba11dc40120de100403e81a704763a4c7488c1d1b0a32ac15a835900b20a0c13587210fbe1ba4848423b834e01f402e82bf21ca30ac75c8d8d19760d640f880fd01ae00b413687210e3e1f7c3f886b50e2a1b6c005823b016a3bbe1f184370b7a11fc77790ef80ce1112872c2bf00ba01f487290ed86b207c4875c26d0e421f7c38a9002a1cb0afc0d390e1a1ca3622214c5550169100674d8ee31c023b0c61b8da1199a0174159807d03e2037c0d280fd005a0a0c13490450e421c7c39285bd0fbe1fc43cf86b50d961b6c36b800b00de02d404a84010852437e78f8f8d1e494106870904120df37a46fc8c851be6017415f807b050641ba820d0e100fa069c86f81a700fa0afc8208eb91b1a0d640f880fd02a643a6841826ca1cf161c84cc1b50ae5410615f81a7208203f484c90e5984e037c3765099857e01740d3807d06b24262820c2bf00ba01f46c48c7106b2400c141904104d5438e30186a8a1c343846f483411add438603e81a721ba437e7498e911b0a32ac15a835901fa0a0c0a9826b2107420c37a50dd80fa017415f83411b1a2fc46c48c7101be0d640f8802d04da1c843ef86cb00d51d6e3cf875aa133400c0a990990e31436e31f86a6a1b33a5486bc3411b2d)) (q (ReplayFast.packedGroup 6 0x7ba801c0e503660f3c0ef818d1f9f1a3c32c865306a53ef607d8f97005e1b1c364901320c21ab43718237207609b42ca811b023a19b41ad84c1a0da13047c5c6b70e6d10a616a86a2801701bc00580db0852325c5e880db19860f3c39290531f1510a600580d5085207cc608442988523ef412e45fd8bfa31327decb691f0b3ef43474e9181a20eca6c2cb9f0d1d10a602080d50f39002e75881f100fe01bc1ca8429001605065c58c9705063612005c1f100ba0ac403f814117a20a0c3dd82690b7a427c36b8e910e3e2fc40d280fd20e610e423f8c4121de0f8c1f6800b007230f2748cbd10e523f3c5ee4141a0a60e54748825519860a0c0f8807f1f0a0502748c1f11d220efc8018f8b8366065c1c28f8b0bd5400e1ca872503e23e14748c07f1d2205041418ca29f9f00d40484fc380921e72214c4291ca13e9e158902504d110a603784291f4e30ca7dec04b01ca0a8c0c680a29f632da43474fa7879e3e9a7d7c6a105aa0eea7d3cb6901ca06cc0ef818d0d1d3e8660e86eb0ead3e2e16a83b29f0b0f145ce8fe09ed71e3c3ea452f8f2615342974f6381d211ec05342e181fa067436390d505c2053a771c0491d9f03a40514a279fbe1d120f7c1ef006209a451386e69d8715347bb4e9b806e07bc74ac09120fe09a2748c07f050207bc0a04e238daa37a682c86e69b0b3f8c0a04d5d8ece0f121f9c3f307e21922691c7430e6d32ae0ba87f090071e9c2bd47ff81e612c23fec46d0ff71dec3ee47f7820642920a1c04902851fc607d85288d5f06a43574141856205023f7c07b206d1f9e02e90048fbf036481c47d9833e406a294c2bb0a510b8e15a82e28fa3194c7d047c7833e43423e2c19f20191f0e03d90a68f770ae4822407180b201c2036c05900d916be32685ae829b01f40a6423780ba08da04ac07b0129025e03d809684d301fc134414f80fa053a21dc05f0875024603d809088b3020422c415180fa054209dc05b0275115e0408456812701ec049431b8ca20c6a18cc65106310c76328831c89bf193c26f44dd8c9e137226dc64f09b509b603f826c8cf7192c33d467f8c9619fa26cc64f09b116c632685b08b5719342d545ad8c9a16b23d7c7e70fb11ea63f387ba8f1b1f9c3c647478fce1d1a3bbc7e70f5d1dc63fb87768df71fdc37d46b58fbe1ad2387c7df0e1d1b963ef86e48db31fbc36c46ad8fde1ab23b4c7ef0ee11d9e3b487668eab1da43aa47418ed21d02396c7690e591c063b487008f4f1ea43d347998f521e623c7c7a90f1d1e163d487848ef71ea43bd476f8f521dba37fc7a90dfd1ef63e887bc8ef31f443bc47b18fa21ec235bc8030d6d1ede40187b68ebb1d743e3479f8f3e1f123c8c7c30f211c263e187088d631fc4358470d8fe21c32345c7ff0d151f763fe868a8fb71fec34546338fba18ca3eac7db0c651ade3ea863280171adc00546b58d6a002a358c6b100151ab6356800a80d7037402c806a984f0d640d382bb0741307602e90b08eaf03f402d90148e33067438c47318ca241c2392c1b320c51c760438fce8e23021c7e146f780ce3e12233c08908cd02ae04180aa814f020c05345b78caa16da19bc659066d0ce632c833884870194121427d810e09f20fec08703f913ae32b84ea814b020c05240a38106028a054c083015104fe031813e8b6b19542da45bb8caa16ea2dcc6550b7113be32b84ee89d3195c27444ed8cae13b219ac65906690cee32c833a8667196419946878ca61a1a377c0851ed5059e042816682cb02140b2416b810a05aa220c0670881110e03384428dd319cc34145f58cb23eba135c3f51f4d08ee0328f62828706247c5407385aa419a037c07300de3a6c7718e011d860acc03e81f102863904070823b199a0a0c0b982690e4a1e7c36b8091005a00dc2228c3684773b8c0a18e411c023b0c5d286e9186e01dc36d8d4482833ef4134407781c206740f8807d0566017407d8171005e414436387ef0d5a1bbc388800b0e32053c81890030b2a131c1ad866d1ee501be039807700de05046fc8e931d7232ec03e81a7057e0d640f8826d0e4a1e7c37b823b0dea1c720a0c2b5028605046f48c851be6373c03d828303e236120a0c1a704d605042fa8c2680d742540354141856a018c0f88c63028109ae03e82b51d2230747118cab06b2037c0b9802d050609aa394cbdd02ea2f4238fc1b10e2f018c38b406f80e601bc6fc8e931d7201f40d38359057e07c413687250f3e1bdc09e871d9c621c6436d8d368e3301f407d8171029904f603181b1027a004407b8ece80df01dc039806f1be63a4461381a7028617d671583c10bea1b6c69747158b4a00a236dc1030d97018c0a045f581be05c484a9050887f0a3c1d1c73d016b1f44394406f80ee01cc74a80631a4601bc6048dcf016a409c68040b58782068406f81f100fe0ad404190510d8e1b2c3f787df0e3a1c1c13481c704fe0a040b790491bb901be031806f204e0e8a037c2b500fe07c41ac826d0e3e1fc436d87210fbe1c5436586b5034e017407d852902e2304406f802f016a40c4005806f08fe16f41f1842d087e39221d1c2b500fe07c41ac826d0e3e1fc43ab87310db61c843ef8715034e01740318bdd1a26037c1e080b520620b8c1d1847f0b7a186c2fa86911aba186405e80cd0e3204f2691c2b500c630746f48e2301be) (ReplayFast.packedGroup 6 0xf5474d8e93186e2f4460883592142020c367826d17e20724391903f00c615dc80c909702a211fc293854d189206fc7dc80d318820b242448c4c9d273ac40058edd03e214a485080f70d96095c6cb43d59a023ac415c81f100160f5461b8bd106b214a4850826d01f62fc43918bdd03621d640c48c2703bd0f566808eb103e20f546668529214203dc37a8c7087ab3404758800b04ae3a4c77783d49d27002c12b8d011d623a4c777c1891d7f3bf40f8852901f634f2680c00b1d7e3b5c5b48bd11a023a52774c25719853b7612b8efc9daf095c78b4ed585d640d275fcebf02de3ac415c81f100fe01741ea8c3717a20d640d3808304da1c8481f8735212e054c23f8bf100c6431a1eaceb1057207c403f805d0016018476a8ccd06b2069c1368721207e1cd484b815308fe31c40d88f9f01a620bc1ea83789dab0ae40f8903504fe09a4390873505d63e7c12b8efd02a6365a761c1a7034a368275fc00b059217aa75cc0430f393a6e0d3819d1c813a560b7903501463044024817117b93a4e0058e93019a077a749c2e507ae330c81a8c329cc311a40494e318c460bf2703c0d70e3137e606884b083cb16240f24c27877e0f5c613871f21b136360e083b28007016476186d88003363436386e70002000c2944d8d86b20aec86a90611b1a001c1364d8d86b2069c0a64d898366077a6b7c3a701a534de16381c1217d1b860e086e09a5f05bc81a8d0185421a3a65dc6191733167c2f6406f8c0a034a005c06f00163b72039c1bd00c601ca5cbc1c901261b4c382400b80de002c75f43f387e6108251ec02d02e601aa04bc49f012d1c9624d90ee8dc30b547cd46d78936110a2cac5990bd9130637286d480ef167c2ed400b80de37fc75881f1056601dc141806f001605cc6808595007230cc8628f0480ef01bc6ff806f198601dc00542b1a0b607220a0c49b1f65046e23d8f04812f1a84820406f80de050408d8e931bf23ae465d807d012e38c40ce80d90dae30ac01684c11a6e41941588d8c8daf32ec74982b91bf238c40b980d905c2095473542e1850a3a6a04bceb91bf232ec04b8c2b01ae00b42608d3720ca36340d282e089832e642604595805a035c74a44c182ea03ec01680d703e201f415c805d0dce1b1c364901320c21ab43718c1d207609a4136866d0b2a0a141ad84c0812f0f3c0d98eb903e20ae402e8cbb01d6095439281e71cd60a9c0b78037050a09a4390909f0dae025c862858b20a63bd47748df900fa34dc27780fb09ae1ad42f684030b3228f208dc14100de3ac4370811b1c251c6601686e6823735bc7038cb3005a05cc5cb819d01c20e5403586e70d8e1b2486a86e30d161d5408d8d2f20ca362407e87c51eca053208dc0fb0e32046c715c30306b9381e15981f119b200b46804df3891e411a21cc1f100ba1b9c36390130db21ab481d847f07c610e47304d6f9ade3b626e7c0bd01760eca6b7cdcf1ade00ac7c48bd117e200d48328bdc9b9f07c4159805d1ade00ac7c480fd00fa03845e8828302e640cc1344d6f83e20acc66c8d0181c205cc1418e948dc33ac4159814100de34046f98c851b9e07c414180db036635bc60480f30dc135be12a87251bba05bc74d4d0180de002c71581b31a0240b46c44d01879e06cc07981e70b16162476a84f31dad05060a08ef6970b0c5c39c876107850b8603e82b181fa0ae40f8805d0dce1b1c80986d90d5a3bbc81d414182823b620a1c1b3205905060748eb103e20ac40a5806f072a050c0708141170a30248218d01009241946b787c5033e0cfc837827f014e11ec70380330dce1b1c830906304d90506074814300ef3ac4037814105c201da837c0e101d207c402e82b100fe09a43dd8fa70e4240fc2de861b20b2425c37390a308fe00cc21884b308f6110c79b42e1a0ca0124074906f04fe029c23d8db7009241bc13f80a302de03845df82e11e7541be0ce80e103e20174158807f04d21eec81f85bd212e11fc21c84431e91418e1af90518e961fca170c03305c21b9a824d0250d8d411e1f68fb2a08b009c20f504383e20ac40178f97200a1b1c3648ddd20264184371804b046e40ec134826d0cda09fc82b830701460d7c0b7874f02361d1c07c8348970f194c3474077977e01dc6ad41439d6207c4158814b00de0e540058b871812373c0d983cf03be050c0b78d01205a00bc6b780f9200a3e5c36386c920c21b8c13690570235410616a8618a073008c117503782de04b2819c19d0e4640fc80c8709212e053c0e4847f0a4e15342bb8c49038215b20a0c0e9028110a621483b2a06340bc5f84ee383f60c5a5c5c5ed0b32169c117414183e6312a005ceb103e201fc03783950016037c5c5814101e63b8a813c6e7005a330a812c1f120c2406e136901586aa0eca771cb8b00163ac403781f103661b8466c4e618b7a43bc66946e181be0ac403f8283005a1b825c5ce6100162e2c8028e1d171a3b8c806c18f0d1d400e0a6908304d93b8e72e8ee29717398400590051c3a012c5c58eb103e20174158807f1a2603ec7cb802f0d8e1b2480990610d5a1b8c11b903b04d209b42ca866d04fe0d6c260816f1d9d39860058eb11cc201ba7dec1f9045d130608d84c1023939860d99003201a012c80281f100ba0ac403f8b9d173e050c7308d3d02de3ef2806d0031ce2401606f82b10502))) (q (q (ReplayFast.packedGroup 6 0x3ac400080b10016052436d81008293095c77e81f101620d64294826d01ee1c8482e8c1d0d96435a09cc02b022a3ac400080b101aa002c09c854d02923ba45e8414980163ac400080d5016200ac08a8139029230cc06a8fc28293035474a82a104ae3ec209cc16f1a0204e4619402b9d62002c00080d5016200ac75f8eb103e2002c00080d5016200ac12b8c370fe22f7209cc1a704ae04060f88c3717e20d640a9907504d900ae08086f3020230cc0b7872900563e7c76a86ed199900ae0f8802b198640d413f82690e423bf41a18d968203040412b811b97ba05c4608410182de069c12b802b986e10045f8400382de028c13f821104260c642c98f8a80033b64758800b02020004001802b190a00b415c81f10dce1b1c830833c8057000c6ff80e7058e0ae41e682511bba40a401586c703364092015c2c7057201fc02e81ef205209fc36382fd0db2409412981c11c21000e00181a9033a066c16382b903e201fc02e81390056325c727802d0dce1b1c8099061207609b42de835502920ef435686a107c6394c2e187251c9100ae09c802b0006066c16382b907a2046a09cc02b000606940d48083027206240e380631a6e3a245de8f84838f39c45bf8f848313020c0d4819d0d9e393c0318d36827306740cd82c7057240a4363902507a238e2015c00303360b1c15c83cd204a1b1c23f4003800604e4015839505ae330c71c8a3d173a3e0a09cc00300560b1c15c83d10366046e81286c7204d00ae0f882b9027209b41aa82c7079a1d64015825103e20ae409c8269038e01fc02e81890d8e1b3436c90250e12070470e81f302363a220e3c2b900fe00c41428c7101fa10e20c4d0290dce00b4651402b879a0b1c0d983b28007062415c805d00fe00ac36386d903e24184134827f04da0d543668709086e38e40e38d3d173a000a0e3c2c701ce0124051816f038e0efc1d981c1053d10de01586c7057207c4830826904fe09b41aa86cd0e12017403f86d9058e0f341d981c1053e356c7288bbf00050a7e7ff818f02de1a3c5c68bbd023715440e4402ba0521b9c0158033086e039c738829f0236029a0c4c2c705720f440d9904920521b9c23f802f1ce23e1483e818916f111fe814843784a23a2a21ac58903cd00060008e12867b09a41428ddd04a237fa170c3d30d1d00060808eb10016000407380f1067a3334720817305720b8473d82511df90cf674d82b903e20d6409c826c83e7328c0b98e1c834f06c485640018002069c79640019d62040415c81f1000204e413683591e5904e615c807f00ba1c8481f905920ba425c37390a3207611fc019802d086216f4668856f19a500060058eb1020210d40008efd00020ae40f9833d1c822e9409c82d70006351402480a302de10dc5b482b903e240a4363901320c2307481d826d0cda0d6c1a4875f078510de0358251006239ea001c2b903e201fc02e80fb005e05c437386c70d9a43543568709029e07242638002867b018c15c81f100fe017480f8d4501f600bc37386c720261b64356903b08fe0f8c21b833d1e49000615c81f100fe01741ac800104da05bc390903f20fa416482e909720521b9c851903b08fe00cc21885bd1d0215bc74146ed83e2330c38f8cab1a7910d615c81f1086a36841ac800104da05bc390905920521b9c6bf802d0ead10d615c8ec30dda0d0477e80fd086a2da61288e7a886b0ae4376834103e201fc02e803120521b1c80986d90d5a40ec23f83e3086a16f48778f248eaf41f463841f384fe0a7c0f78e7a82033ac4005810103e6054237ac6110d45094e24586231c2907ce15c81f103e602ec07680e701e22f446088173033a094c5f88c3320ca1d645ee835501f6400a129c19d058e0ae40f880fd20060d541d983cd186507ce0f9903118660ae41298bd10d5e30440b982e104a23052357c3cd03660fa685b844484a70f3407e81a5058e0ae40f8807f00ba094c60883e920060d54819826904fe0bf41d981c118921abc245862318990fa61e68253182203f45b382b903e201fc02e816f1d2a05c483e827f17ba305413480490e42029439a8757068a0cfc23d8c3d007e1ad426283e91ee5094e0d282c7036611140b7852f0366020c5b482c708fe034c006868f0542028a0f9c1f30dea0ae412b8b9504a530262cc85b4972b05cc71c46f585720f4412b86f51f3e05bc129c2e104a639c237ac1b307a20ae485b82e1088a1bd23acc1bd058e0f341d947238c0617aa0f9c1f31dd11b3e0ce81a51af514be15c81f100fe0174839909f203511160d983d1058e0ae40f881a501fa0f5680a90028203002c07a800b0202054660482571bfd040675882b903e201fc02e800b07aa111474d854d0eb22d9c61b8c1106b214a4367826d02020724391903f2032425c3f9852f02a11d6615c82e104a6095c73846f584a635fa2a6c08b057207c40b78173172a3044720804306b209b439087350e1e054c6bd8c6304a604b470e8315006e0a14108444583e21ca42228c37195642845ee871f17e1111615c82e1088a0ae40f883590a5209b407b872120ba1bd42a6472981160ae40f8816f02ea340461b872906b209b439087230e6a1d640a98c271f3a2fc2680cedd057207c41ac826d0e421c8c82e87590a9a3e7c1eb8c271a79153612b90d918390f5675882b903e201fc02e800b1a02) (ReplayFast.packedGroup 6 0x35960418087010a31d46ea82831bad33ce2ca822e98ef13242a34c6998ee0d046708d6502ee31a263bc083010a3704679817718ed2e063ed86bf0c390d8e043808506c62e048284e8b8112021c7574dc38fb61ec42d54cf58106021c0428c791b8605dc67a47cf8f9e1f6a6e4c089010e1c8a686c083010a31fe63f8c919d1634340ba8c9098ff31fc6e44edd897e3b667ba853099f71d0467d4ed78cb21d5a76ac3030e753b0e2a785309d7f198c18383191a460d22758c549073a3dfa74dc01d018204fa360c6c109b5361632785111b0931c61c48c709d2b1af426c4e938c9609b267dc7ed0cf531fe67d817718fd3a2e0b8817318bd32660ba8c989d1301340534e838ca23f7a740c7f30e960d7273dc203040a1922738c7950f4615f2730cba707220292356c05d03da1ab2729c08109061b62727c0db01c22f32724c1b906e60592720c6650d2d38e60d980d281e303c40da80d29c3b12742214e1585860a4c708c1f704f937fe66380351a813776022879c9b6f12fc2984daf80a60fca6d0cd4501a602141bd4d978c9636163fa867c9aff0b647c14d7ba0ee14c20d2c04f026505360d280fd0299063606b802d031a1624258816f1cc1351604382cd01a534f6087816c836f0bc41c4809d0551042e0db810b027d0fd624a83f49a5f06e41b982cd0765344e1b9871c9a030e5413283748ec73f4c3b14ceb81420662669cd3707c133462c885ac998712f428184da99571edc3d54ca38b221ada64bc7a7101531c617583e098c70d443444c4d843e0cca09bc10502c904c609b80110261312632887f2987b190c2da4c37873230ce345875506c1309e26484e8983b0b3c3884c158a322dfa25ac0e909690fd61fa90ee98231c040be4bdd8c9e2f4635e84da977f193c35e8fc4884b0f9c0f9441b883600542124bbd8fb61afc3104ba781d2029a5cfc3ef08392e76341863d0b6d2e561808b8d8e820c5a5bfc4c909d51aee3fd84708cbb1aec3f1865c96f30c241bd45378aae14da5b4c4bd0efe13625b3c4c909d91fc61cc83608f8305740cb475f85ee18923adc30107360d223acc6430b6e16d402983f108391d5e1c3868e8e53104c2dc47218e9e3f4c398471f84ea3eea38ac5990bcd1bce31d868e8ddf076c1ed46ed82ba150a375c4bf0f2e3f6426d465d8cba19e2367c2f707c118a63f284db0c5219e2357c59d0b3600a22fec7fb08dd173e26485408b9718fc2a0456f87061a3a2a8c6030d4515360ec81d301a514a60948338851b0b6414644c7823205f223fc50704d9111623085408873130c29a4437872a0f12216c6370bcd10063a586f887d309d42f443e78e021a2a1f1c5990b6d0f5632887f306061d2c1b143a18cc209b21a2c27506e90d0e1818362867f19343f9433d810201ec237429f8cb609b63fa867884d30bac1ec42538d3e0dda0f9c07d00f605ee0e2817a83df124425680d283cb12fc29a41c78102121436c41a7809a02920c6c0f303c906260da80f32179054e2cf85e682a30ad41e090730eb60e820a4c44908963baa0a1c041014904f629d86ee82730f040d0806a823706ac1a0813a820305940b481110a81035606884b28167195c34740b18c6a1a3a057c1b303cd02b62d3871480e3149c2b6403f892215ca01dc5cb0b9e1922015c3f907ee1922005c38f0665000676c80011c25000e1a080f9183a1bac09d40018002000c06b8cd90002000c06e80d5001600ec01f802b1ca100fe01d80010006037475881f101620354005803f1c822e341ac826d0e421cd438781531af6040c806804920fa028c0968e1d04fe0c540188210807f07c480f827f054209a4390905d183a1c7c01f90d91df900fe1eb8fce807700040018eb1001600ec06e8e51015e02c406a83d10366050c01f90b7058e06cc07d83d103e20f5201fc1b307a20fa4675403b8002000c06e8eb103e202b4058805d00763904689835901f600bc136872120b2417435a83e300e240ec21685bd0882392201dc001000602b40588eb1001600ec69e80fb005e3bf40f8805d06b209b4390905920ba1ad4038903b07c610b42de84411e1900ee06a80b10076069c0c6803f174e1a3a01fc1f1027900ee05880ad007603ec0178f2d03e201741ac826d0e42416439a905d0d6a01c40a9903b07c610b42de84411b5d00ee6a2840119d5000e005800302a100ae1e881388007000406a8eb1001600ac01d8003007e2f4406c8c11186641943578bf0807f095c08080d507a206cc0ef816f088a1c5c6db40038076046c6198049022a03541e6906517e204e407e82c7079a094460a81f1015a02bc05880d500ba3e841a2833f0006400c1aa83b3076a033c0e08691189202cc82e903b09f216f42218c4080072d9c0b78e95014a09fc23d8269187a1c8401f870f0d6a0f9c0014139836640aa08dd065016202bc08d8257027201840418d37058e07c46cb8f1501fa400c1aa83b3019e0524390826904fe40d40c78d848293417481d84f90b7a110c78641398796361208dc257173e34ba080ccc301b238e201dc0d51dae2f74080811b186602c405780ad01f607c48018355058e01741e6902f04a22fc460a803b07660ed406781c10d22312405986b507c613e47d98c40816702cc05880d50e421f04134827f05fa186c31185fc820306cc1e8814307d22fc2015c1390056)) (q (ReplayFast.packedGroup 6 0xd3c782884a99d70e446754f05904219447fc4efd84120b5c12e4ef78682390a77ac4331c993bbe03380650c1217726f2cde508413ac61c0868e9ccf0e3c3474df7875237be1bf83dc9bdb3abc3984deb90aa10cc41b4de580ce01942cb85da9bc719ac7b58fea8f4312f47f5857b0f121e826ecc2b30fcd37561c183769b8b07b46c2c2c12181359e27481329acb12748774d33819e02fc0f34d2b8c1e167c2ea447988f2349e1f784668eeb14ec0b645fb88b217ec3cf87749a3f028c68cc3850d1d338e05c80b707de0144014475d821a04fa38dc183026d0b6e2e1808103e21f9c86087bb0e360b6c3ae85fa9993106402785b89943061409b45318a621d4a60ec14506bd2e7e4a78919023226d241fc815107e04644104b99924a023c4844b8d8fc61eb42d545318f3214c251ec6710d05240e1bf868e91f31824476c6750d4523ae317831a91d306cc6a248e58b32165460e85e691c7118423e48df8b2e16d246cc5910b5611b446ac77b0f6523462db85b500a62e7a452c08f08e71f6c3bc847291430c340918338912b0e4405082a890cf0e6c1e248498112021c5cc483d87b20b5c30f48298ca23bd240cc7770f991d5e5c687b48b0f087c19d457f8112021c2ca434b8cea183435242458a9215fa00ec82f10521d5c122881f079a20641a5801d028e161c21186868b0f02140418c7d011e1464646883c803b0d2c43383cd08461a1c28c801c88470224043863d0bd9007600e800f025e212474d80c3018202240428cf50a8a0ef42c38c68848b1d5c1e68829048a0d2c444887f084622544748ce5191922561e6887f028e2224044800f010e007c0428595191a23f432b868f070e2264117820f1bc1108e0448083010e021446a808f0b2a108c45288e8884723f446a80c30182020c010800f19ca33d446f8423077a240c205839d19911d5e122875711422252452c14718f9228667288e91112031405b8089001e021c00f85950bd623f405984b707160e1c311887f113208bc0a3820f1ac92256122875710520c1c46f864f112a022404385ed0b1e167c7b9866d11fd1d2633a8748912b022404284bb097e151c474487b870e0cca411c5910c9a3dca3abc34b10461524439886d0ead21ce04480850a89208e1a58829104621b63388fee90d7067451e48238696031406180c1077a15cc41148678186007c121884f8ce63fba411ceff073a219a3abc75711ca154c47547578a96155c47c43639fe215f2122c34b0c96207c411884f048a21b41b188a108ff198423f43638cae339445281470112020c0078087010a37b463e82851bb21d5c5c54245903e208c74d834b109e21cc43583070c96020c042887b028e1a2c1b18c7d1ad21d54141828506be37dc6ec8341048a379243dcce310e521ae32b868f070e21ac18386630c961a2c7ef87410fc641b418c8d190cf2082408a887b0a0213ac32185b690e7207c411864b0112021c439859511da1a2c3a08d191dae2252439c81f10460d2c42788730112020c0428ca1191a23440478c7d028e236467a85451d62238a67bcf6d0d2d323604480870b2a020c010800f191921ce650887299e7102c2d547d58faa1e1426c484f879a213a411ccf3104633da68cc20f20d9208e40c864b010602141c58197022a04a434587410e62208a67bc8291b0a210a679c64b19e633dc45087f319ca1e4c4528d0d828e423a67cc56d0d5133de331864b1fbe1f8c285867899e71444678c64b074132e63008624995f19e474187e298bb342c67c817318b90d2e1a58e8b103d32863318c918c9611fa646c42108f91fb63a087ed0cf131a66468d0d06b231a263dc5ad18bf1ec439e4c5b8712020c04382f305513166180831890a7020c042819686970d2c41743cd8716020c0428eee86970f341a5838b1b820f5c1e788530106021c62c8cb7050e3af262cc34b071637041eb83cf10a6021c7328089010e09fc007801f19e5214e13f80890106003c043801f18b20d6465c8cf319410f361a5827f1d3602240078087003e0f341eb83cf1032316c429801d001e04b4041814706b233c462f82831a65316e1e783d710520074007812d0106021c0428c7b028e32bc6788c5b050e3242678cce119c733944244c9199c634ac68c8341048e347a63dcc791ace37ac6f78341050e378c1238dd498b309fc044800f010e007c429cc7b19e635921e6c34b06a221843258089010e0f34435859510f6083c77a43cd803a003c1a5812d04fe02240418087003e021464683cd18b233c44118595045e214c63ac20f18e90f361a5801d001e04b464680c30182020c1ac8c91077a0f341e48cf719ea399a67bc147109133c6141828502ee37141288dbe98b3020c0428c5905060a1467b825119e13046608868a98d3020c0428c691a1932be0418087195e05d46934cb9850a0a0465c4ef583f641b2733c0c50182022404380850a8e151432185730bde1a841ee4d098fc61ce48364c7b81060214142828118f5328665082831ccd33d604480850abe1512646c08719ea32340b981751a11323667a8083010e316c0b88c8c9ddf076c0ca46298c9614443ee87f90f0a18a2775c4bf09b53396044808518ed338e6728c57079e339a670c819104604644214c5799c2315c0b98ce299cb33941ac8ce09dd30c64757c7410f0d370604180850329) (ReplayFast.packedGroup 6 0x3dd4297c061186a00c43f38db900ce018c030852f18851f9e01880610fce2dac2a48fa10317062c34747e7806215247d0818b16ca358c347418b831616321dbc061076e2f8c1db8f850bf7112c6af43b780620edc03387e71ed6152406580b900c609440c5858d096e12c431185fb089613e46dd45fb80ce122423a806700ca018c7a88e871d5636d47268f4909160b042fd47e780ce018c03087e7188613cc5f747e780c60184278852f89f22fca244cf39089a3d321dbc0670d1e358c5b18149176e11345d741498892112c79f4031876e204446d8bb31e9614bc0a4844908963e24033868f1e3200c47b542db802e00341c68f048063032406380b900ca018c1e982511d1a395475a8dbb006203740cf86e70d8e1b34809870903920b6c17e86231eae170c6e242db87060a846508cdb02e6385a0a4c81111b62ecc7a5852f1f62112c22480c9018e01940318f190b1a0b6c7228f071b563a840a480dd033e0acc8558f2117960f241d986a106d20d9c7a08e091d9612242e1807d03e21f9a16dc81111b62ecc7a5852f08963ec478c858d0192031c033806500c63dac72a8eb51b763be406e819f056642ac7988bcb07920ecc2af86a106ce3e1c7ab8edb1ea6122416d4f198b12062c78c45b198be16c27d8c44908961a3c7c4cd63176114be5d980671e9a2ecc7a580671ed63d2c22688db1f12162403380631c9a36d479c8bbb01ba067c3478fb11e562f2c297855f1f0e3d227d8c06300ce36d40cf80dd00ca1774755452f80ca019c75580c9018e0f241d98faf06ce3d4476884850a5d3e260338f4e8317005c006832d031604b27a5cbb31e953d661c181649ddb01947764f4b9f3e019c0308c4700c6018427a8bf6987f30fc6234f259cc21a3a218c2b303da0a1c21847ef817200347ac44318fde025421886d520ba43025b2c06700c2311c0308c3e96c7019c0308b6b16ca111c5b14c3f888e30fa782c39102593bbe0cf81cc98470a146114d638036003432b865508412ece46d8061176616146294d25802e003432c865702652ece46d8bb30892019c2c28f4e9767236c408858517651fb63f687309a2f139c5fc4bb397f2139c7a148db9e0a236a479c32d0d1d236e46d83b711e623be2198bb311dd23ce0308d1718a1236e1db858111e6019c69288db0a263bbc7a64d259e0a349406580c700ce345c7a58f2509d134961db858111e6349446d85130a36019c7a64d259022019c2738f4d1a2f0edc2c0850d11e52f7e06580b9096120464088f8496ef019c67f8d1103223ec46304811876e032c05c806500c62f7c224844b16ee357c6a88d2519de35842c28811096e12c423a847b1ab6319c2408f89005a035c47785c31a2e358a6e6c1731b993ec60b9881497bf01845f08fb10b0236e42918bde9f6301840318bd509ea16145ef4fa180c22f8a1dbc5770a120edc2c085231f3f01846284f9d8cfe21727c5c5970b6d3bb6030825c97f3005c0068133025e215632c8e668bf702043ec45dd857e42aa1dbc5fb10aa0edc5d985090bb92ece06580b908963d547c484b6876f019403385d90be2160406580b900c614045fc85250cae3e742248f8b1d462ecc25b862317b23e6c77683b71c8d3e762c085250cae019403385d90be2032c05c806317723aac6da84b70c462f647cd8ef31c9a0ede06f82b3033e42ac42e83b710c5177606580c70172019c7a585dd096d2156284858110aa21747e48ff49f3720c43474f8b9b762fe46d645fb819602e40328f8508922ddc6928d51096e12c423a847b0c3611a46ad8c67010212041f5802d01ae3e2c6b182c10b8617ea7c5c06319de01946928d178c4634e434782b31f1620c468b4f8b80ae067c8004f898196031c2ee4f8580ce35622eecbd90ae517662ee863d0bb13dfe06380b903cd2dde00d800d0cae19542108b769eeb019c7b5cf1b08963c42785cf0b08923c427acc18f014537360168e23012513060bb84c09907320c6e681751929320e0bb817119053cb623085e69e4b13242b64f058b02148a6ecc1ed1bb13bbe2c0851a97f3139c2924bd98cea3bba22bc3eb08ad2f36063801702ce34640b64bcb8192031c1e483ba978f2f2c5ec8bc702e62f5a5e5cbcb179a05d45fc4bcb82ee05c45e54eb3841e16c2260c09309820472754c5910b55313e25e8fea970b0e2417983e089b312f426c482586022e123abc75719a116064128c4f0b021a0a6dcc84b0a1220da627c0cb018e3c12412cf2506a216040328c4f1d66018c6dc80c9018e20941a08f2d1e5d313e2c08ea9189e018c0338db3089620da754cf2506a213d42c08067018e019475480c9104a0d047948f2d947a0eea627c06700c601846278bf509ea3112792c5811e4a018c0338f191e1e13d46cd4f258196031c3438f058ce215ca75bc017001a04bc1c781329063031c05c81e707160782410ceb71e9e170c7ac479590061a622c0cf050a02032c063884b10c6208441288311fde19042b98581072a3c922c0c84b018e02e477f839d10560dfc1bb83db028a070c0f0858102ba1e8c4228795211d20c6412884b1e0a218c280883107363c963c088039006202a410cf0510c61a044104f1587361e04786c3c31dfb1d9c406482180ca01841a78685104220c44128301073619a434c8805101a1ce43b383171dfa0f0a782c50110da)))) (q (q (q (ReplayFast.packedGroup 6 0x162c258846908ea3c5c24083eb08b10066363901d0d9200c4017800308960454032806300ae203c00c8e3b1b323a5c20e87c7033e03e4789848107d6032435840198062018c6b186c90da6000c017844b019602e400c84b1109611a423d81ad031a15242c08fc91f3906b66bc881118d9006636687090062018c2bb85850d1e06346bc8d9b034607240bb817118da00646b4418d901e000c0c684f91c79063601880f90d8e4074364802f0006019402b87c7033e10ac27c842f0d623a64064c2330db1000e033855500063c2c260855500ce3dac001c0030aaa00c403380c91de617741608d63000600c42aa818d00ce02e400683b91e49063637180f901be045406580c70172019c032805719ae10747558f4905663e5c36386c9203a1b4c08d8f2b079e06340d68f4e883b006c00684751f0e2dfc20e41ad835a394a371c06700c636d22eec2c10983358c1eb8002890b0a1c04842c18006155403382c107ae12221f2c2d9078d0f5e2c58f9a81930b0403381150036003406483e50912107420f84eb0c8609442db40c987ae031c05c868f03be0e441eb80c901720bf434784a710610f961eb858b1efd0ee623d84888583019c5dd41ab83561772001c00311b501ae0cf806a838f067c06e82b08033031c05c8017001a061c7ac80a280070324063806700c6005c00c8003033e06740d081a31b2a35b46cf8db3038e0edc1e483690a7a0ee40b286a1072209f42f541c78006067c031806716fa1a3a001c5550062037401780cb0172000c2588469038e0b04347811500ce018c32a8d6316fa2ebc5b8819901f205dc260840910f10b0606580b90962019c23d868f0cae194c5d7844d0a362eda151ce231021071e0e380cb0172000c25884690aaa00c406e802f00ce1b9c36486d31022335a0e3c68d019602e400184b70962155401880dd005e019c064806500c6015c006801908f611dc1f286e70d8e1b2486a90130dc6071c15180a31a3e0e3c0c3827d045e3c2c24485b504a214042c782c11b523a7c5d68e051dce3cdc76480f9056605341ad8e532076047425e8de2858300bc033806500c6015c7558db51e923b4407c8b5e838f1a3406e8067019202e402b800d00323bb417786231a3e09f424282c11ea2071c7a442c185820ae4769448580ce01940318d831d4a3a3c72d8ead01020af424287d88007155401880dd005e000c41dcde90e0d000e2bb855500620374063806700ca018c00b81c902de05dc41d8ca9190631bc0b28b6506d20dbc665800319612d960188555107605dc0338b710d1d20ee0b8816f00ce031c05c8017001a029423d847707ca20ec0b38b65175e1a3a5b2c0b9001a029423b8067089a1a3c31c8bb70b0a150241dc06717061a3a1f2c0b902de0034051817101ba00bc063806700ca018c02b8017053a0a8c1c181651c1a376c6f88e051bce35b41f2902901f220ec3644b5f87ca20ea408c177102120ee03f81f10d61204606c80928fdf00d40ba811c8fbf05dc5cb455580c2019c62342db8c7e13aa0c5c03501b213020a8c64309d900e62098c3d09d900c606580c90172019c032806300c2015c00b800d003200c40a88811031612c4234883b16be2d9461d8bef18362f6c0d68f9b181e1a3c19687ef05b604b45e7816f070a061403d80d90072024c13e8c070da2309407e90d50572053c2aa87de907720440308c34831720440308c351022062c033806116be2dac41d8bda8fdf0b6c3f7483b90761a3a5afc061002e003432c865702662d7a5b5c03110222d9627c884580c601845fb483b865a2ddc75b838b0a320d4a408c83b006620440c58031018e019c42285770b16236c06e81a316ca34ec5cd868f16d62ddc19885f5071a32843f782b11bfa05cc6604b77802e00340964b6b81ba2d8a5b2c0dd0aee019c00b800d17763564347832d025a2d8e0b782b091b7019c7264845902205440c5803100ce3c2c0338d590a92005c0068d2510962fe4271868f065a152c0968845030a150a3e2c3410f890ac615886e6812b0a1c04a483b82a220440338f389037018c6d64811889200c40a8806309f236b20a8c18b1a2e0544018806309f233ba3f3c1ed046d1e1e2f985c48a5f17cc1cd8e4082a314bc0c580310f0e345c0338d630d1e162c06380b90036005c0068d1102a2398420e8c610a322ddc41d87e7102a0594047838310351f9e1c5838f06a50ede063801702da0e140b3415180c2019c5ed806319d203740d685770a92031c234847508f6129c6a98c610102120c01683b719fe0544080816f172d0546030806717b603740318ce900ca348406480b900ae0d541bf838306d20bf46a18d35068205423c3c18b0062152406580b90962345c23a851d1ac613842a0847b0d1e2f344188b768e5f1e1c3a0831c8a5f062c68b8d40876f03746e6418b80620edc29787e70e5e2044224844b1f1215240c58d5e9023019c0318db50a5e00c41db87e70e5e152427980671aaa2edc0c5472f9b72032c05c84b108d20194031806100ae005c006872f0292357c77c8eb51b7611d423d80df056606b47a98cdb1ca600b412e86d101260cbc81b472f9b72032c05c84b108d212dc30d806700ca018c02b8017001a35547788db11d4e122406f81ad056611d423d8f4719aa02042418e53005a1cbc3688093050e05bc7d18e848fcf) (ReplayFast.packedGroup 6 0x197c6574e99897e388a315c20f0c553a5e2058bb69d2b1a4c7c14e8f8caa240a746c3010ca23b8a742c3a90aa93a0677484de9ad3193c6b44d558232193c6aa4e718aa61a52730c1610762436c2a14e5b8a0228f2729c3010cda1ada727c3951fe5391617b83d89c8319a41cd8553209d38f62a9857a9c7708244224e238c9e3a52706c385170d36ce1c2815d1b653826107885c9c0b070c1e34df18ca6240a6f5c2f92175379e0e2894c9bcb19c43514de38cda376e326907a91ab11c446a85ae9ba3012c0554dcd8602430a6e2c20f1b7b0c0418b4db9811e11c26d9c5431b6318e43474dab811e0a3a6d4cb950d15366e31f85428dc7023c37146bb811e1aea6ccc5f105ae18926c2c1c507363f8a6c1cc5f063535e616b82a49ad31f740fd83190f0a137631884dc8197098c06582ac9ac713440b185429abb190416547a58aa61e926aac4bd176d350e32884bd17a134d620584d89a4b141c25e840b1d2934866ae880c9a3f088c15245b987de16e22aac5550d4d345e7dd83750372059a200c4c70802171a661c11902fa3f6c6614cd5838a272a5b1c38916c532c60448f6909d213ac1f78121005132a606783ba9947022427484eb07de433264cc1c51ce1321e1c48b8698e704140964a798c96193453c443181b610c2637c6570add233e00188ce9187000c4614c6d828e0d0a621c66b1ee530ee0a28342984b0bbc1564c1b8cd20e6c34b467b8cc619ea608c025002a04ca405c80b0d29303e08c8bf297f33f9c7154bf38ca23b525f8c7850f652f3e1fe8bce91df08144774bed87fe237a5f3c0f3096d2f3e1f785b490370ea440d4bcd8b2e2e6a5e5c1c502fd2f261f3817e977716446e14bb78d7a13725d9c6650be61a525d7c6530add2eb628e868885270984149825e973719cc2ea4b8d823224825c1cf990c912df608c890c96f731643b183c696ef0bc4156467f819a079a25cc583097219fa5b8c3431fce41b25b5c66b0d6d2d962048fc496c70bac1564629823218a25b0c66b19452d7e1818e8091df07dc2db48db8ca204645e848d98c96193c53648918be6390243cc1af01a5218e7ef87e320f121763278119108916e611185b890b30e6482b484b80062242422c1fb063920fe11185ba9063143c2888b389057088c2db472f82321cbc26f481b8bc61aa240ac119038a3452408c6710d4d203e17682ac8fdf0e7483487eba10e1a5a3f4c4db0c620c623f0c64f023230423efc51112a91f1e0e283b880cb038403247878cca1e1a244c40711b103ee07d87ee812b00dc04a41498292122229bc4c30a6d0b8e07082e2846706ec11940df81be393a3e1c39b0f011ea60e08fae8eeb03a4730476981ae1f0a165c37f1f8104460dd8110831b0b340c6413d837604f20fec2cb03f91b8e7b8828e8da3012c11746c982ba15122eec5430c8e0dea2e3c07d00fe0d0a2d1c49f059e034a2aac64106e913ee107828e89833fbc2eb85d50936411c12385b8890b1cb422cc6510d1511363398684885713a420ec63f0d050f5e226844b1d463e347554139805e04e2160c30907020dda158c0e901510a8e1608c991ba1050e52f8b19023227f2088c1110ee9032e0718142819313242a140c7837604da05cc5a30051019e2d2845f0bcd018e0de83ba80c307d4121403184ea0a9200dc5f30d2e201c3a387a9068e18bc2e340178cbe164400b401986023dca00bcb8d0cf500362e18d848007018c001800d002e21142258dba802f005c00680030032112400d868e8033003400b806100c62d843474017801a000c0318061002e11245fb4017802e20c40318061001a000c01880cb017200645f38bed0962031c234847517922fc401a848107d62044368876908b101960bb848480331a3403183d7103635f403180c7019602e42588469005e03741518c72802f003400180310032005a00dc0631ac62dea00cc5850b16018c00c801b034636f200dc0631af900662c580631afa112403180191b5a018c0638c7280330374017857702ee0ac200bc06300c22fdc006c003002e006400d80030892003400b85850191006e00b80030036006600c85228037005c00180610b0a13e4629400d802e00342bb8523001a15dc001801989f21602006c0170032000c00d800d1096019434085191bca37aa032c85d002e1404001806700ca37ac27c84fb0bb217c433c87e90fc21afc7b6869510c62f6430e8858879f00d43ef43b99fe2160a1dbc6010bb108ce29e8166831b0d9c38840c989f23d0a063cd630191015e0cf80dd005e0ac200bc233000611242258f3f0006015c0188233031a112c2248f8901921a3c72a81150aee00bc1dc83b716fe005c4158385070220fa00bc19f01ba031c00b835516c605921dcc11503222054160c17702e2321a0c6c057000608cc2c484f90006112c7aa4057800613e402b858110b9015e001805709f223bc1194057819602e42588469000608cc22584491f1200c408a806500ae19fc3f587a702923ad420e80c91ea6336c24083eb031a160a119cf9f09ea000a0d6c3c70b061e9c3b2401980c2006461a418d806a01ec07c819f1022036436a86d10e6a1ad436c82330275032605c800d08f63c9200cc0cb0172019c00c80d701ba3c2c7b58cc71c7e11ec2c584b0803300c401786e70006032c05c80670d8e1da47858f6b0032)) (q (ReplayFast.packedGroup 6 0x44a62a4858ca24f0e644ac4f9d9f423e72892c0ef04c1228620c88a09f3b3e74014467f817a19fa891c1af02d944560cc8195020a0692887c05102652ae655c8b02a21b06cc0c84159805205647dc4add845a2b72805d00b02393b4614083c297f3104426584ec90b318042f4469b87322fe442c906d04ca051439b85e90a863db42f885490d353aee882910d221607dc8874e6383fa3b4265ec089222932d60e08376994b329475d8cbd050a39b2652cca505020a1c65a4ca5994a0a0c7314a1187360e6450845dd82b61772890c5730a89447e16182c90bd144662cc8f8b0c0238542f4503fa2320f8a76fc2c304f939ce05d903e998b39cc66282871dbd447602985b4a2370c2419a51198b3223448825117837205b288ac3ef0051444e1f79111891a119a887c0d104f944362cc85e90bda1814885cbcf08cd442617982ac87f70fec23348d98ca223627f3c4a7174d2b761c78fe68eb719a43ad4ab995ba0e5c55c510787320f12882c5990e2a17b40fb8f629a4736f4691875aa1ff055c2a14f9d824205647ce50dda20a18927f3cf81148e3f9a542ca8521fd3f9e08f83349f5f0e6453e450b8a163eba7edc15b1fcd3d8e2f6860704f9291e185830d005122861c78411114128fe0268f628a1f28dc523850f147d292686e8fda948b29242a58a44a20b124c2585103892212c2880cbf709f2311a450c129114143fe562839d152143f61cc8699210e0d82450c8a106720c2c01450fb9ed200a409084ea8fd70e643f58360a1f3155c4a550f7872e261287ac5530aae26fa821c50320852af62a589c895132af41ce8a88950b0e6c1cc8a84a1e70e641ae90870d3543c63a38806a1db041c084864897f341b41cc8bf883cf079c0c850eb8b3220aa6b7c3991121177626885428b730e442cc82750bd235bc2dc815d0bba1ea41bc45b98b7209d41c880a104460aaa6b7c6551f6d16e613a85990bda17a424c85b908cd0e961d28d6ea1d30e4404c82f1055143864de85051351437e4c48505130d4376283850d14554366283850d1335435e4dd8505134d43560ae8546877702f405d83baa1a309846ee825aa19b0b1c1dd46b789861ada864cefd0d2d34861cd8d2118351b161cd86c51121431e1c283b102aa0dda860c40b2181430e1d7860b0d4943062048b069f2f0ebc7cb8374a17b12a425080d2a17704547d14d019a020f0a85bc64d06c542d632185a18996127205cc5a1017142ce20684eca15b0454856462b8c9a18aa858c64d041e41fc3fc50018a92400283fc7771fa60c7418b81150c5e41fc27650ad87fe13ba21fc301087d42ae10b8225005142a62a789c6a14f19346d450a38a22403632683a08c13182447c8d370c493d660a2900c99ef3d640694b098816102458447c999ee1f22850c58f0b5d427e3da87ad0ece1f2c1e190330c3d35ee33384c30aae35ec34c50978c9a35fa84ac81120e215b2848c76f0f6542162818d34a1073a0c3b050819fbe1d841f2507f87fe16ba83ec7c31fd236f221fc20f087d41e608a873aa0ef19347ef50039fbe1e8c3e5861d0be2379428490028fa73f7c1b18761086d18863e98620a0eb1d8c18c50719fae127c408506f8ace116c2a25063892e15b2830c02709a531de0ae8c76886f152421b8810a0af05747ce5049869e21b2823c193032a012409950438a12266a820c505133d38163b38e04a07f033c25844c18b2e130281dc5f10a92379223fc64b08fd043608686caa06f0b6481b434d869a21b281bc7cf1f0640ce2f883951fad40c62a98ff89c7b1e8c71e48638c96218a3e7c2d90f9d40ae0098023026540a62a483951021409e7f39025809a065a80fc51d147940762028e22a0370824746501985b2187a771c2091dc5405605f8572a0273f7c402869aa01b04540c950038a9215ea800c5f10d453ffe2a486a29fe710147e24ff18a9223e27f3c193032e03940534fe1808e0972761c4bf1d8529de11485ba887f10fc18b4a6d8cd21a5a00dc669003529a65348a6514ee143c5364a6994d21f7c28a8a5894d329742898a689fb727444d3850f13753f3e05b80c5096d20de00188369f933e841ba4b499692140c28589ba96932d242838fc896932d242868b169f9314145984fc3892e12646f24fc18a1225127cec3851f3a0ddc0d981929f730ddc1bc80871f413ec6042808706f1370605b80c103ce37027d7c50d133d3e8e180873a9f430c3c18880289abb35747bf4f9f87520f6a7cec193032e03940f34f9b88fa03a425b4f97859e1a927c4c0d10ad93e162f086489eff0ea43534f75848e3fba7b9c6c50d293dae32a868e9eb3075c1ee4f5785fe0c5a7a8c63f09c21a0a786cf0d0d2d12762ed85d7093a3eca7a5cc1b07363c327a3c1450a6932be3318cae9e83195468c47a58a061e9279bcfe1078d3c9621987869d0b083c7d5481b86fe206c7424f2185b2083c4124f198092028a78bc20f1b513c4e32883e69e17148c2744f07882616d239dc6510e7523ae7e988ea9e0b083c7464ef18f3a098a776c65712053ba632283749dcf13242748b7f1db70fbc028841e9dab045462c417b811e05ea769c59d043216da768c26b0bb13b2e08a8b7e9d93132475bc0531d6b013c2764ead87363e0a753c39b10493a9632f907a8f3f193c7ef476b8f3e1daa751c13303313a8602984209d3f) (ReplayFast.packedGroup 6 0x35cc0cf81cd0e0e41646f987190902301a15dc3cb0d1d040e03690c50386040c1ed837f0576139c2c6816f018e139c0b98df3090237f215dc1c302ee05cc06c90c501160efc2bb82bb17ae31fc01681a10d710aee0b781c305760b0e2c6813d09d50aee0e1810b00da37cc0bb810307b60dfc1c483df02de0efc270858505860b8415d816502d6150423a86b28577036403d85770022009420f84750202066c0e687031a76017c378842f0db20aec69446f19a8e13e467342e182de070c08183df07b60e241bf84e10b0a0b0c20982e102021ace17b918285c303d424684b30b32188c2f442c38586385413e80130046009c0b5854108c20f8c20f41038cae0b840e181030b1a15dc06c90c509ce37cc0bb83bf1a9206843598bdb005a1ae236fc4f917c11ace02f81a101b201ec6b08d39090e0ad435946b990760732081c06d02ee05cc0b790c50b0a040c2758df3027a33fc5eb844b1a05040e0e1865702de0b841ee837f018e43140b7817300da161432b82e103860f741c381030d72120420880511f7e1b7c016841102e6036486283bf0aee1b7c6f48707039a3bbc0d08d6a8dbf1bdc60346b980a2145e20f80250259040e02881c30cae01b4862816f02e60b841ee8387077e1034081812c8903385c2258c0c820716142bb81030dee036403d808d00b6067c0e687070e12416424084f5085e380c6fd82b50dbd120638c8c06811b2f946b8844b1ad901b604680d90cae240c76b8177077e15dc240806d0d9a1c240e681a1033e25cc4a28ebf12b9120606c90c502e6070c3f684e70b1a05bc32b8903018e3edc34783bf0aee145c1ca81a1039a1c2c35c86f109020f7c6008283050e2ffc5fd81fd0fee2ff45f2834112b9120632b879088770fac240843a8de31bc43c8c2e118051bc63788c008a2f30141e48c02811b43140e187ed09ce16340b786571206031c76b8fb7077e15dc046406d805a01b2046c4e700a205cc0b780d9025a008c0818a0b09aa460449589450a2e104c046879122be2684366820f00da2fea505c0d9181635c4016819f20b607323f6c65722fe13ac280851912063edc76b87ed082633c451b8a6521622ce23f6c17722fa282c56387ed14ad282e0478a1d0fda282a8c1c0bb019e12ca8c0c999011e24aa8bfc1c301b243140bb817302de022c1df857709c213342c6813d17ae00b403686cd0e123bbc0e68c57033604fa8beca37011e2c428bdc08f12752c4e51c808f162545e60b29173802245ca8bbc30706bd45d60dd8164a01706fc81642e38d720b8a63cc07f00fa31e207cc0f9201545ce012841ea017067c0bb8035201607328b8c2050bd545be023879ca2db0e445c3516b929a154c4ab5169808604ca8b3d02d0d9602ec008879c88b31d0422c5165932e274c0e28920a2c7052c12c44c5898a1ad28b0c55f0a8515762ae848d0a81457e029822ea2bb0e0419c515b892e119a41ec5f319a222443d683950f9620f240cc61d103216aa81fc5b51ec611d481f51599ed213a28abc4b708ba11f28aac48d0c0a179a82fc4ab20bd454e1758030a2a30dfc1bc83dd035e3f6a448c891209a3342810c44d06a208ec12d4e3380a632f225ac47709691f4e51e85010fa5348e3348d229c5f06bc04280f32041081613e82050bcd35de7198e2f09f235da8a7c5990bd145363018624a27f44fc3b0514b8c0617a28a4c77f0ed91fb633087eca28f04545b351458b3e0fa2376c15d0c8e0dda129c6410c7e0574376838504a5450e1cb913a983b150c1838c1ca28311442f3513f8e9a44ea89ec11918b144ee181835ea0b7416c036513982321cea26fc11909bd44de8788fc68d831b0433c5135860e0e5c1a351338c061c52898c2f30c490d161c18344a25f0fa413a8ee880cb00d4032511b814211f2018c3830061025606d8094a2170e0488d4a798ca229e200cc651003110c602f8430898319cc26042e585e20b9406950fb8ce21a8c16a8810a13f088c7c54c4d871a313230bc6750c2e1a9283ac1190e613f9e1c6868e9fb703cc8334f9f85b2427c7594ef183ba3a2275dc64b0fea3fd2078c2c901e13a261d683ab01a532c61bf8f9e984b41d48834b778a9e1e02425c09916ed000e32a8e670006212c1c880a1044630925efc083011211f2425c84b181129de04280890a8d230e0a48c50830f061c347484b80061a6c4598ed31186165c2d98353109602f41738ef090970d4c121884b05f2096a467c4610a8d115e241852b08ad230e0018f410b6e11d488241e7810a020c05b80c103cd22ce20b8a768d3719547bc40038caa3dec00140e381c6029a252c59b082216d20adc0b721b9000e604815b0d361294312912f1e823b4c2cc8f63000613248854003a25e1044461815b0d363f9c25684a50c4a19547bc8f411da616647b186070b6e442c89882090005056e89788c30d363d0476988b30c4a43742cc8f630eea2f7c07985b51f0e32c465e84e702b60642459cf410caa44bc7bc8dc11165230e20c8a76916716642da85b70822106410482191d76132400190fb0052139c7ed484b86a61e7412f469b85ce0be417b912f1e8216642da85b708221064744820904323aec88284c908c644c4001c84b1186000c467869b116544c667290fb197a034c27385dd02b606d40c8512f9e8240fa896c5d10c9144ae1c581db0331))) (q (q (ReplayFast.packedGroup 6 0x32d64d489871e2a2572652ced7071604c2649c0ed22dd323e28c857291fb234420d4581947a372430188fd1bca15242c2858089bb046426e873a9917090c12e4c8182523202641c64b1f0532061c7885298fb023c08c817e85470224043808506fa191c2a3416b854605aa632c41317bd0f9e007801f18c905e61f38178855f0abc3e14c6585de08ba630c0c501820224042912098570bbc31245359faa14d2614c083010e0aa2612c38906fe0072611c303184905d66458dbf02ea341a60cc1c51e6d053e641814e9817165c33985db1eea3e2a603c4f91df5301606180c1003a0eca601c00f016e1e72600c089010a18fc2a34bff8112021c2f64bfd810e02145fdc37f06f12de6043808507022de23f6c6750b3e1fb25fac027004a0c4a5f7c0130f39054620981510e512fae2a391750a810a5e1c18297058e0dec0dc80d295830e445604be98052058c7dc4be58b32009413a831107d216547dd849902c6119a052c275070600c415580e701492f861cc90c9220d1da6849876897b724fc4b0811912112f5e22e85e697ab316c00e4b8b8cc633ec6de4aff8c5e0c5a560c2e519ed19ee33d89cc957b11dc074848d09652a3e0ed858c88f740242d541a788f6069a50ec1191405282e4aa820f13b1282687a8abd13a523f630180e30c4922660da81af1ab909a61a882689113167c30685e890cf0e5c7b283c304ca35e233dc67b0ca61a3c36fc44d0cea167c30687050dbe17a4352824106ce363242cc3971f0520ee32b8f7a8adb14e42b647f78c1a167c3fb481385ae096a3fbc6750bad031e2a380c70a811fd62f88b808cf719ec4e847ed8c1a17523c8c01320891df602480aa8cf7192c3fa867a8e33141c74c467b8cf62592260c4c11bc91c1e20984e881e3127c07847058c1a3792381c4610d911bc624f849702a51b960dd8cb48dbf19d430685d680bf016402d805f17dd1ae626488ce81c7379469b8fd68083010407145b180962e9a2c9c05109d1100e26c84bd0ef908ce1ce830706b9084e13a837906ea1914087813f846617b204ac64f0ca22522048c59f10b100262d88091027d00161438009000a1c4c369870d012a084c2c984031b851ad623b8049174d1ab608281090a85197630081528bf7021c1678fda8b6305dc09f455b92c2242426b819c88ab01fc03e8df487d72bfc560839d151d0f3e2478442873f3a2435342c3880e16aa157cefd10cd099e1a883de83d303cc2c641cf8a321a0a0e5ccdb08d63cfa0cec19d02ea05c4649419d990205dc6e5414f829e31820b5cc651a0605cc68a414f9a2205cc67f413f991e05c463e4093888e135c4fb409182ea371a046c8fd1112083c44c406d81b2346c6eb819d079d00b60e180d9218a01b4016813f077e15dc0e787070e0a1b4c046814f1be6068432b84e70b1a124438190591206031c048809300a23b5c7db816b120a2e2c0e5416b8cae3edc76b81c301b24314036802d027e0efc2bb81cf0e0e1c14369808d029e37cc0d084e70b1a124438190591206031c048805107fe04b44858907004641b413e873d059e1c542f387b12142246207ec0230259024e27380f50cae240c2c68491022a0ffc17b84b308263b5c485890712320c0c2d8831a8123240c01b809308d2024407a82f70965024601b809104fe434c03d826703d205ac6008c2b185207f407e83eb0d5a3062133cd8f17d2112c6c541cb8116329460b844b1d0d068632b8f78829f01b432b8f79121d04ee2cc81ca811b070c01684e70b1a3e1c036808b0a7a04742af89210cce149c1df857701b2073c38290110e0e1cd409f854900a204548628657121e37cc4818ed7121604b448380f70e621cdc7b6869903420e740a7813b011907ae876812c83d300dc373413f838600b4273813e8397447c85f416b806e434c6118090827f426c2c6411d8716065207dce7b04f903e60dc8373020100b606c90c500da022c895802d006a13542bb83bf01f2072c0e18657039e1c1c372811d01f603dc09f85851be61b2c1df80d9039e1c0c0f4881300f62fd45f28bef0346121c36c816b0a4e156c481890b02ca0e7c0dc8bea82d7240c0b5413f8b1a0b0c09f8be4839715dc1df80d9005a00d4036883b039d053624b8d26805b01b4045912b121e070c045912b005a0b0c2c2810b1be6040e3788cee805b37cc0e180d9218a022c895806d00f60efc2bb8d05033a072c38387050e06404436981e90bf62f6c0168093012205342c680c91aae140428c8f871aa6120c081414d84fe11a402c819d0b0a124409f84eb16fe33a41fd814d01fa354c48a835508aa114c35a86d903d6099c157827d1a5917ee1df80d900da15dc8628d05033a072c38290110d7233bc07e814f0a4e3e1c32e85850bf62f8a35cc3bf01b201b42bb8d05033a072c3829011027e03247c3865d029e03dc365465d9ac214ac6ad413f8b0a06fc27584cd027d040e2958a090cba156a036c1c302de05cc0bb806d020637cc36f86b90586340c2258cfe8d731b7c081817302ee15dc2c28d0502ee042c35c81a3033e33b2378cd6109f2356235cc3bf005a036435c46df820637cc0e190c502de05cc0bb8bdb17ae042c5ea82c30b0a1b7a359c52702cd040e32b8903020512062258db485c339ec38e41038386139c2c6816f018e01b406c90c502e6040c1df857720ca) (ReplayFast.packedGroup 6 0x1f226c7c49307cd362e28c8c629a3f193462fc5911f520b0a405cbf10b5513f633384bd09fa1e3c4054af38b221712389c55f1bc91c361c482eb1a3d1b4e1c48af28d7307a425946b1841e1d5a182c5ad18be1a1a08bc4930d7100160f6805d050e00dc03d8713000a1b4c38686b121a6084418281170e7536062b485450a8206e431f86aa9afb034c2b386110a8a1504080863f0c863dfc3558d2f0bdd35e66bc80d30ad20e7a6bcc5670de935ce0478f71052135c630681529adb19343278b189ad717b42f382cf0c311f263e4861c874717cc1d14d67a08641044d94d5d80fe403a409c2311025356e1188fc6840f09ec103468786060c6a168c2d104850cce19986410d0d347668e86a69aaf198c6a9c64b20f5351e1d48d1d1efd2bfe32887db0d161ec43a08afe8f5b083c3d6873915ff2bfc2d64d3b950a190c4674d39873241aa696c44d1a0e1762319c5910cd618ca14dc599150a16ec471804b05363b3a68ec3db07b203c43524d1b871e2e1a68bc02b1f6534560098023025d341e1688d8c9a0b297c52b840b14b1340e092811f017133fe02883f2936f246c4db811912a1039607280a8885310a43534aed872e0e745764193832a01240c94cfb809e012c0cb4cf7870609d45f285b91a2d33a61c480b299cf04140b34ccb8056110223cc5ed0556126423c4cb58ac243fa64fc02704fa0b3c0334c8f88c21c8a63fc27507060aaa63ec3e300a6302262ec6030d49315e6de8fe918352fbe300914480df181c0374bc9871a291c19c4b8d882a13b25b6c025002a04b2142c285197e329c1408cb6962706ec83146ef87161bba579c2f307b12b6e1c5837f02c920665b68bc88747164440c428985120e8c18b4ad98cb23f9a294c38f0a512b5e1808ee307c52afe1a484f30f012ae60e08572956f09d42f64ab38052169c13d8a84951b04ac7648996950b11842f64a83870a02ca540c64f1db90f9e16a8e38856f038415b41cd839a0f9c1cd839d12e1287e1c583dc850b287c75e82851cdd287e14382831cc928660dc910c94270b247184a11969234fa4d7c45d02a5265e184915c922311d425942b7856e1b723ddc3f709d91c2e07a870a87930f2434742c5858a090a2e6c5cd22591dfe34e8f848e231a8c31e85e68e170b2483346fb802a1e7235cc623096d08de23a8e72800f001c11b469585021eea2b8c3850331156e390913a89af0d9c1c8871c85f30be407782628013002462e43eb87d62b6c1cb8ab689132acc57d839715b1111e2238a8d073a2afa223c39b07322a0221ec3eb07360e6454144239426284450c8397143d0f9e0e690f7132d0f4e0308262839b07344b743c1950a2ae214ac3830529072e0e589bc85c724bc4828119124504d6024813485830f9c155429982c20b0214acfbb03720dd2133c3fb08ce2fd432441cda24e256a036c65300da1a3a0e5cb8d12ad06fe6be8ef71c4d05d61048030829b15c463080d280db01b434185850d72147206fc10f02c9024e0778eb880db1ae424888370b0218fc320863d0ce6108c6748cef0dae12b425385890b0a07bc34481c10376158403685ed06fa05342338025002a1dd4049832d1acd024e0c8879d01be053c0b5879d21c205d4673814917c501b62c08ce90b0a1a2421188370c7a33bc0f78561037607042c484a70ce61b5c31f86b909221524049806d05ae188c1e982950bce0534233834f04ae009c01280151dbe359c1c280df02d631fc87090df073632d4282896081bf0734461890e80db18f4677858119d2129c0498673084620dc0f781bb037e16142c486d70d7226bc0c8806d04120f8c20d80df039a246448789111236072c24441cd921e141448940df883605ac0a780df02eb067426b84471335037e27a8c5680db108c41b858119d218f467781ef037626bc2c484a70126064431285e30be219cc11d8265038206fc0cd85850d1215dc36b865b0d721524329861b00da0cac38882991206037c0b5890d1242242483e890681bf02540c890e121be1a5440286fb0efe05d463f839b01be258449f895f18fa24920bac90f12223fcc48940df87360f04145892480db0f8c20d826700d9024e3ba829d002609f41c282b080db10f4579809300da2b5c06f81cd05c61c2a049c1911c32386c68381750125099e0a58191087a099c87090df15e60e6c56b855b1a0d2bce0c88c7f1a3a39dc0498e7895af0f04036ce6b1cd2327c235806c887b36040b58e6d1c3e39f472f8ddf01c20f0421e4a3987363eba502caa915ae0e5c57949af8b0233a42c286890d720cb44d78391026126be35c858119d2161434486250ce608ec31e8cef095a194c19685e3026234643888f6317de097235cc5810d7226bc5c346b989221a0c0e78c8f0ad639cc0dd86b8935f160467485190b0233a421188370c7a33bc0f785610382129c33986d70cb618fc2a484e91f0e179c2f685f10c46318c27484eb00a21a2419689af10760a641f18516935f08ec13284e909d601443ba832d022a431412e82090e220e144d78945063a1cf439b80b51eda1a545028a3916260a3a4d7cccb135e0c7449f4ccb99ee255c4a3892312862544483839b0866023c6654cf7863a26be39e8737016a3db434a893d135e36ac4904cefa23e33b6303862499d318fc2488fa50ae639cc0dd88ce99cf31fc4b9839d12b9)) (q (ReplayFast.packedGroup 6 0x2c1458589f5161a12fc1c8865f0b221a3c5c4835717552f165918b15164a430482142739ae22f1420d8bb504e52f16767839113ee3aec4ff4bb59ae22ed45e0cb1f1b6e2c6a5dac40b0eff2ed434742739ada2cdc4fe83910d1e18d43fa86a4840709941ca82730406194c33882e115b235c43bf8b07158e21e452b477f9ada2f04591877f16292f066b6846b0efe2dce564887914b11dfe20587f320861d2c5678e2b14c111ae566887914bd080e139839504ca35b45b9846b1ae230cc166827d0b4e080c2f386a10efe2e245e0852b178911ae6b6839516e611ac1c68d710d8230ce5918b15164a27be20590428d8335b44f786c110f22b22360c4bf02323a5c59c8b350cbe1b025b9cb07158e051c619446b88361a3c31b85e70c222f045da846b16e603a42594b5f9e863cec2958e0a8d832ce428386c093df299452c8a611a0a202c52f44d79b763d52139c2cd083609cc13e820504061a84894877e84e70e541328d6d04e6448c329868f15b2135c4f78b5f13d1448e20d91230c6e179c350912997822e245e28bb50a562c8c8608b14a24709cc891512788162eea891c68f09ae3b3c23f89f6829b20dc2cc84610bda09ec0a688b31cb11bce1c186f2829b20dc4678161088a118425384ab029a01bc13c85ea86e720dc467844508c20dcc2f584ab0dc13ba613a8ee9156d332620c8cc909d91bb61c286ed21a9025e04b8373119d025e2308a850bd6167c04b4703888a1c0c32180f8853720dc68c857f0b321a3c891829a81f3118454280f90a89448e542841704f60dac7f451218abe190c31e85410bbe44023e0c3850f812ace4a2820f134128be41b841f119e058c559462b8c5628ba88fc6710a324422886c1c5133d02b641b80aca21320dc2af8cf51faa440250eca1d163d441e3069144a203157c35150ff8e6a179a87bd01920ee1f2a87ac5a522b5206e7bf863f10361502870c6030ebd437e2af858ca1b3141c5644fed8a462dfa2c1cfed0b0523b630688eca1af448c0cc50d3835e06040ef440d881a13a281ec38b207943268458338a12304a4848452982524284294475d881216443ae50a18c8e13aa16dc1cf0a320b6a84dc20907c5424e2808bdca12314a4845c64709d941ee32887f8a0cf089c1f14f2787fe2eea768c3971da23d926d2cf271b4941961c880a10559418e1ff8c08a0bb08244cb4d538cc2354a19ac129071e13b43238334a0b7164421985ab19561e1a82ccf2d0c8611126ddcdbb09f23d326d1cf271b4541463238e59208b09ec1bd502580a24092379c6f30e3d410e3268bba9a8f0dfc1d48fb11a8d41067448d1c859f179c2f682cf01f5053625184ab029940ce81983c2898318342605011a01640bc408500f84d61c52804c5f118ad331e78e8f1109f2367243cc14707a9144e04288788a1f331c0bb8e3e89bf144c28743bd8d460ef2244c4df02321222642c07b0102321229cc539092e0fea6bdc1471af540061c18374969b19343278b4c9e5f3da42764f29881611ca561c39d15853c9e79484f909e63c9a794cf2909ea3cba7f4c6491cb3134426780288aeb1a942ba4e279cb239342e18e269fab1a9c6c7858c9d77141c75d43e9956e12641f44fbf8866053a7ddc5231dcd3ee68808c529f5f16142574fa987063e9613a82a88b0f0e342c34f8582c6134408945a3810e168a06fc1b906e2037a7bac0bb019e12da5adc55716b5342668486788a27144c2888a2e9ee3083c4144f5f923a04644a940f18d4a03c43534f3f805e03743734f3781ea12da78fc50b134d367e32384cb099a42ac29444f189e213cc6cf4efd8c9a1a2a77bc5051f8a45242274eef9dc616448044ee38b220b0a76ec1451d0d3b6633588229d9f0e4448f4ebf841220a2757ceaf1dd53af60a38e6a82f312fc0a38a8117a215e40bc4db78c963a92569ca3915a5326664c8db69d0f44fc1e24e7d9f0e179a736c1471cd939e604182a684730e4434680eb047107a62c681b103d114c60a384bf044314c48bb4215842a08840144e77936204644a541e983d2077c2c64e71838644a26f6cded1dd539be4dd891f02322552736d05120d139ae1cb9176939f273c4c981c5123939a611d824305a6453a732c171220d1226757831a888f111c2444e61873244ea72fc39d20d538661ce87808edb1dc43b64d8f81e6363a21ac6671ce1084e1c1821284d30e2413441b5836a10d2425c38b10951826304874887970f2c70c4ccb8c6e332a08bc0f5022d284e07a8a129c730bcc78f44b5891a12d263cc07b18f1069e07481a68fab193c3ea4159870a05625ecc6730bad18265ec86089c630e248844e1fa1b2435a3ddc5691cc10fb61f687ba96572cac2a98b2096270f4c1304a758c96194453a47358a7a2c4a08dc12d0262014461340078e6a4174003811a9c370e141c88ede834b013c01481a5045e10448ac4911891a2442665c63d0c8a332a405c5910a0e202a70cc369211506b60e281ac99e742447af4bf18b2242145f88cf29c070ed478047958aa61e526fec64d177937ee3a383469beb154c6e34de99fbe1e8c5c090010af514ee323863f1efe14ec1654ddf8be62e026ebc38b05ea372e0eb83e09017202c26c4dc7838a0aba3aec80b16c91c5e3ae871709d5334e1c58cd30ddd36fe0a38ed89b5719cc2cb8f8b1eea12723e4c5f30cca) (ReplayFast.packedGroup 6 0x25cc139835b06c22c8c5938ae314b60d5c516443b872e20921abc20f0f9e1f6c2f8835686c30d8459b8a3508d6298a1b0c4bf06c210ec5108a5308d7083c57f443ba06e24aa1b0cae51462297c2e087cf0fe611442f8874b1fae0e5432f8e2a86b735b413986531ef60d6c52d8c0f13f10d6e4d286531ada3dec25f835b121e051c3f98dbf0e9610ea1adcd6d06b612fc6df85490fea37921adc65306b509ce2968273164e2b8c5168a99072e35fa139c4bf0c620d845748aa1060e0e5c42a8a01028e14c473585490e9e1c1459d859104e50d861b084bf0fe61d2c2358361097e21543f9874b13ce27c43e785c11eca17c4228865f84ca17aa1b0c4bf0fb61fcc3d886bf0e96197c0a38dbf0a92379440885f1072a187c1af83610c5e16b41408a148cbf21544f64631966e2b9481b8a308a5b194c7f3446b828e36fc21dd02922ed0e1e4d3835d9ada387c1d04359945a296c1ac89f886b73dec4f643598cb23dea1abc0b50f623d742d682650b1e17a2155c0a105550cce32c868e83df20dc0f74267859a08141ad82e08003099c2c0800085631c8c87a914a84cf099c58283fd05622c42133c00121c2099a139c66d0f5d099e6b6826716460ccc58a426784ce00046b68273163e1a2c3aa8ea5163623e432e874901221524228839504ca3ddc318835c84e709cc20580011ada0c1422887fc860b20dc301914d1b921c442f38d370c7a3172139c267000235b41398ae4857b0bbc8a64273a29a0b5c42c8a9c84cf2b345688acb1592102c86c8e98840720dc68e83ad20820b946e540019ada0004101865304e60af41338b0f160a2c2c586859106ae2b7c1828c8714510d5e41b8b07028a02143ed87f315021ec435f874b0a9233446f28811041217c41ca9117203244ec0088025020a28a45e48a5684cf080c338826706ae1a14570435784ce000415e81451ada1fcc3a5835884cf000410182731342102c13389a108161c9410142bd8002080c13982bd158d09ce33886530e0a167c08881bb1a7a1922101c00104e6080a199cd25165109ce306859f0cea1a8c3529117004a456c2f342038cbe2f04139840b20862c9438c8b3c8003080c1ad8d7104060d5c1ad8643097600045838b0d160a2b1c6b6833315be321c51e838714510cce58783330fe61d2c2f385ed0be209943e78a2915b20e4452b8c6d13e900061ab82bd04060d6c31c8d6d00021b0458a8b1d16322c6c2c8843b145640dc570846b1456184c708827d0d1e3b5c009838b14b202ac29689f68d830d5c4d0840b0ed6099a235cfd70e3a114e0119060857b2b3415e8ac886af0d5c1fec7ed1f2235c21abc6c106ae2f021adc63f07f614e437a4357840612ec1ab840b2086388c2838b3c86672c2c58685910fb61ec4668820906660d6c52b4333869e0cec199811521250d667358a96857b102c2294267a0862c92101cd6d040611447c882bd0ca619c47e1846707fa192417f846b06b22c1c5638b0f160a2c2c58684bf0b22099c51485c115be0c163478ed70716295c4fa820f02320c122e0c7cf20763dda133c46707fa194c56c826688d71c143068d2d1fad0d667e1846707fa0054013865306b211ac58a8ac9163a2c6458d8591087628ac58c8d6d0bd21a3c2f887cf15c20e2c76b89f701562964117852d811e051c63a443b8ca62b643478391087511ae6b6846b16462c948608bba88d71dac4d043599f86119c013865304ca178c7eb8de50d1e1c742a48391071a11aa15ec2bd16222c14648866315290af61018f910fda080c5e084511ada0d5c20587fc8407080c1ac82bd0b8200045838b0f160a28a458684bf0a5a2b7c51e83878a022c2c5828d6d0fb62f443d8811519a20824107835114ae0e1c19d452d9ada3f7c3e590190be217aa000c3590b822f141ac8d6d13421dac5648b1d145640dc57088371636232c33887f30fb61d2c3d88cd10412083c1a88a5910f60e1c17f830b1a3a2a5c1ca82d10cda0d7c000852d10451dae20587259cb63a622ffc6111bc917063298ad90bda1a3c2c7839108762c1c5638b0516162c3452b84bf06063b6221dcd6d08762c8c58a90c1097a170221dcd6d087617fc5648b1b14b21fcc18184c316d517fe25f840b0b83410c53089ff02322eda229d043159d10ee6b68acd16322cd452f84bf06b70c0c62142bd84060d64360835908360af45e243598b3e18342f742bd9ada0d5c5e08691097e102c7668b5f1c163cec229876b06b20d6c79186a10bde3d142c785a5057a11ec3928f390b8217fc21d476b88162b444058ace8d832c446db8b0c84e72ce46db8b3484070994101834b04e6194c3388fd7102239ec30985e10a9209f4347864915b20e4417f846b88d62c1c5638a5710f227d2235cbc51ada11ac3608b73097e102c8218dbf159d1b064fb89ff0fe612f45b0446b88d627f2139c203069609cc32fcb11160a0ac675d8b0c84e7080c139834b178a0d2c20d8d6d0d820d5c0b7865f159228ac0a3808f0562322232fc40b1c16051c32f46c188360d5c5e0840b0d821dfa2ffc76b0bfd1b068218fab146627fc107838f14c1197e5dd8ace86af2c6459c8ebb166909ce132827306ae2c1c563814707aa2e247f38a5686af09cc6b88bc51ae2099420d8357176a0e343604357959a051c1ea8b891fce297a139cd711ada09cc5838b11158e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29863f9839d1eda1d2c3c0854922ee05140644a5f8c9639b24fac9f509d5287e0ed8a1e94af218c0008d57154927b60ed83cd13da2a3a51cca39150e28e45768aba892b183c695849502a528e6569839714722a9240cc1c5011e20621c3c64d1b85099e301826718b90dde0dc80c8800300042c08a5c856319c43018c5d1bca07042538dc918ba0ac416681ee869b180c62e90e30c8218f487f837684cf099c158400192ba000452b8a5d0ce20d345308387134219344a2899f06021fcc3c9835113f225cc686899d0992251439d8115089a13b452f89a294c70d444fc4a618002285452e434d94ae0d3452e4a5f87fe410a52bca57147a29766a989a694b7050c27549f793ee1a8a52cc6ad0235295e4c380011342295c28c8501070e267c0e2864d216e40a47f14a578a02295a1c3c387121d044e0898b8d0051035605e80d494af295c80689a694af33c459c4a53a2de0972523c15505c9286e30886a481e30f440784387870e0e2c50d4a37980a21e251ad0d7032d28ce0b6811c94433b9c63b4a158ce2073a379c15d0de50e1e1c38a8300010e1e50a89a1070e294c5198a21041e20a455d4387934a28544b98a33070e2512519c83b000128c633889f71bc928b62308d7085570e441554a2b8852286435340ed84be03b412d4a2984be324c12d40ed81da1e7250ecbf51a2d286e05980008a9b153485c80d2942b000432b8e668c5718ac487481b8abe206a501c0e7015120de41b9050940320dc79745a3906e168a289c8370a2527fe41b904093fb20dc7f449fb906e39624fcc8371a8d27de41b8fd493eb20dc6cf40f1906e03c210ac837042927c641b8d8e93db20dc66949e9906e35e20d2c8370349279e41b8dea817320dc05c4999906e340a037c83700dd23a641b9022919b20dc719470b906e1c2a1f3c83707cd0a5e41b8296919720dc56048a1906e2fa2357c8370d5d0e7e41b839e81c720dc071413b906e04ea2fdc8370bf521ee41b8fc885cb20dc1724879906e3a2242cc8371de120c641b8fda904b20dc717480b906e45420acc83702b11ff641b8f9c8fcb20dc65e47cb906e2b721d2c83707491dfe41b8a468ed720dc450474f906e42f23a4c83721551c9641b8fa08e3320dc6514713906e23a237ac8371a891b8641b8da08a9b20dc2a64189906e0622360c8370dc11a1e41b8d368cdf20dc867465f906e42fa318c8371f01034e41b80d2805320dc0144143906e3da2000c99b000235b40a187f91fa6243c4a2811918b22572315c1191289050e82481428003050c70680008c53102c4cc41438286269a2e5c55f0889050e28386611ada09b2000c0010b02050a2e0c8370c0637242308c8f040a360413884ab1af908163018461191e3cb4102863d0a5b0b3462e45118c06438c351863f0c7a150c697914a89bf172c88044bf8c06157c880912121c618fc8a58d2f22c111fe16c8c188003000480f814286c711842a24001934a050c0008d6d06c50e1e49582d9156610ec4ae43638fea1c4a080c1010a890d763fc8fd92109050e4b980011ada050c1ae83630a92157c5988b491ff10d8e5518307163e12f4337882311da2cf21adce6b1eca05141328d3a84e70f0c13282d7112905e631f855c828711fc58c4001800216041394001800209cc6b6836302862c545648b191456129c58b87dd0f3205e468689f682f321547b88a588287387c6b6814316521fe43f2867d1531050e26f817906c60e1c76b835b1ada09cc0bc8363070e137c76b84bf028614b46cb85108a5b279c7b889e88a2341dc6df87e30a923fd4315435b967228dc5328a1d041e0d6a0a1ca5f028637b226fc00104e60d8c6b6838710aa137c3438b3889bf129c3ee87f90f4e1f947fa8629195e2a6c2bd85490c550e1e1c38ad086c705e4139800106b317047db417982f2387c6788b1e82f309cc296863106b22d246b6817916522b8c590836313f105e66b684df0a222cc45018179143a1b045324511897e1fe43f28ff521461442315c8f9153d14464fd8b2f1fe236fa26fcae50cbe2cb21acc27310aa14b41ac86311ada144453484df1ee220c459645118a222154315868794ca3dc451b462b8ff21f743f287a71fea18a4851862a8c53215452e868714c1144642a8b3914be233474f860916690d66318852d04e600041ac85310a222ca452d8b210c5227e2288cb491ada14422e0c8371b92180c31a863718ba1a8c8a5915503820b3450d4531906e0e447bd82ef1852225431b86350c0631748aa827120be1a8a288c4bf1d321fcc5e883ff0f2604542888531060644e42e045118722028488d819708a23d1a1acc27f1ada0c5437a8b2915c62c841ac851106c707143fc83630fca15247fa88f916491bd66b68b490d8321543608aeb14061f1c59846c190aa1b044f8814715021fe42a487e511f23fd457346c1897e21543fc87dd0fca1e9c7fa86c11b7e1f1c2a488f9165d1b064fd89ff0d0f3fc42bd465f93fa051c2a58c988c6309cc253800088ff11fc59c45c199e2280a298c4bf14ca27a43cf8dbf0fc615247fa88f914c114b65688507070f365c53e436187162e1a1adceaf0d0d09ce1c38ff704e50d5e13285e884e70e1c3298d6d04e62c545648b1d16322b848248a5906ae27dc7bd8a2b05b2083c21d8a9686af051c3f9874b22862a5a139c3871ada) (ReplayFast.packedGroup 6 0x5c191c6590645005e1ff832b132e0ed40e68d491f1a2dac0d3858b199e390c0bb891b123e005c48c432b912241744fa431f97560d3c52e803b1dae196475883b5079e0734583415397560156196833280772eac01d824f04aa0d3c76b8093132e43142cf80550b4213b202ac3b50bdd00ee32c8fe71756196401d831f0d1d00ee02a83fb17562d4401d8df30cb20ce4270815306470cac34741539dae196424e81528077167c76b8659065e0c8c095812309ca00ec2e88648893b167c0fe85cd0bd101561fd8bab0cb22d44479805487f73b5c5a883b517560d3c2f743399be6167c2758b7f178e18fc7c38247048217546958339071a07f465d40558b3e2d9c276863f0996127411f8247048243241c68849092a07f450085e91976015423b83fa8bdf07342908e1f1e6117462e8815382a609722e8c59f047e07f42e887e50bdd054e50985d8807709ac01d815297a327846bf89949793276420489ba95d72bac48f4bc789d618fc85a4b898a464282285cbab069e148c76b8bab069e2d442858b8896a319647584a7f87ea2d440138a7e978b12b46ee4629933618a44d04bc19da60be43ce82c48e2f3ae416241b183621c5a5ddc0ef1bb92ede8458336976b2a6c2764b5b96b6098a569cad307812eae19983811dae07347014b998a0a2c925adc0f505f9029e0538a3486770c2c19d40a7814e02ec0b6433b858a03b45ad833a97130ed40e68f30970b057426784650a8d17160688ca88b5b16442e28cab0b592df669990e6967f169464f845e951302f405f861894ff169459f4a578cd21a5c6fd88069123295c4484a05940a2a241cc839b14fd0b1613182c504bd2c166728b0916092dce3218bff02852d066f189de95d727440e289949547033459e8b1294af295c5758aa307362d025b5cc391e56112c7984b69a12e24ea5b0c6730a452d7e886898696b702f41214b578c9a412a5a8d0ef1aca0fd406891708123024432e86011cc52cfe7b185e6961300945844b3d819a02ec17e4ac19582264259cc9d1137627644ee8bf113592a762328a9c962f42345ab4b0988ca2faa22fc45f0bd9230e66889d8867737743ce80430675224652b8b3f167a2d044488b38833b2c2458b41738a56312a0a4c1491185053e0a78bc7089206746338b5102e633f25a8cd0f089234425a6c02508411b4e3698b8496633c6c285cf1f0a162cc259dc5e90bd6022405645d38ba63872369cc5b0da52cde0128015025d2cce05e80cd03c127f632c8b79061227f2595c02b1f5a345a53eca7d1656152c5994149829230fa59ac4910b192cc628489d0965f1b5c70e8de49653034482a4b279f6a2f9a592c64f0fb61ec420485ab0c5a388a591c4051ded19ee33d89d2964339847328730851f08241474b1f85a61a92160c08701060b041544b1d8cea2c6e06f8648866b0994119400b866a3204208800a8d5f2df44c44121824e04843574b199ebe26e258acde7120d1ca610482a5055a08ec8b1459d8e5231942ce81509623246466a898e961f11041fb84e8946f0ea451b476b8ed6087206fc64101bd0876640821c8a5332042944b0d87063ba20dac0f303692b3e2cd8ace957f01f464248a18c962d32405c4cb216513163338abe81ff03fc262447988f217a2218cbfd10150a5e0418296806f00dc21846338c9a18ca151c2a3114121ee3288e52827715fc09d47cb9f6221ea005c7cb00151dae640876a901f02744074b0b9e863d3c2248c52960f3cac61c84491e45037e32380df22c126ae20484071355168631f85a0817319d405c4a9b8c8e13342658749066d02e605c8a9a95d319d4574855f0a420c245bc8a8d152e358c05c477f8c8e42cc3bf4b0595021d2419d43f3861219641f98cff044a265a3bfc30b15022e343bf46e1875e1b8257fc1db2256041408e422d85fa2c4a10ec129212213b4116821c95db02e454b4ae98cea4422573c49109260ef2572c9db12ce0e6c4c74aa18aa62a82571c161087a151432386e4887b05842a343eb887a0faa570c3111f090e3e17b826184c6098403082d30c49002e1c7800b067604943bf4adf9732257a56ece73106118c608c8e80843b08740a1452982522fe429484eb099a18c206fc55f01be1a9a569c50d19e12aee0668f888b6719542d98aba95a30e447b54acf881e16d2566d14f0b2a18442334acb8096013c0cc49fb93f61502564c229043200a22cec59b0b3a2a02563ce1f1d2518163028d269583246c0e289cc9577138432449f1882630f438346d3a26227c436944a38956128c0694ab385de00c2552c011014d2a865ad8b508327064c053811c953f2d9c8bc80c8953b13240634a9b8286192254cc0bb20292a5e32b84c90c912a565b488048e33164c38c4a8182562a02547c5730376151a2c9c59309d5014e0298fe08a0f141c4a44a878382034a540c1230051232e26185571b7d1d8e83687632111127e24f88ca94d30e0c8974a61820a04ba52fc5f10412315a4fac9a70c9625745348a8113ea25cc5308a5f133927d64fa890e950329a44ae8a8121b20c1c1ce86630c963f7c3a28805157d2a066cb895c94cb18043af4221828e130c11049f593ea06845324a7d8aae2caa4fac95d14ca29a44c389a11b2e14044fa883b128a24ac1078d2309e641f24fac129190227d2534c001135129964ae8e1f1b2d)) (q (ReplayFast.packedGroup 6 0xf433a80c3018e03b405c80ab02460c2410f83811a2a2cdc2578113101e012453082a320de1b8205cc03d213e19d406180b882470ec414c4113895e11f4156845b1e6d03b676b82df007a001433a80ad001a030c0638d15022a02ac2cf860d13fa3cb40248662818f00f457480aa818702ac1848b79007a2a340918aec817302ac01e867507e500360558309015a003401e8659000a19d459b8286801b196401e80ab16f20e041848005015a04ac09180b904f60032056c03d000a02ac8858153132d029e51a80a7204d02ae002803d1dae0cb201ec03d069e21b4002406592323efc4ea403d8cb23ac442a800515b203b401e80ab00ca030c16f8ed7061900f6076803d0a4602b408980c708ea309a089c0650156030c76b82df13b219344ca89830d161d5448f896d1d7a271a056c0ed0a463b5c0f180ab05be02b427582170c7e2a6c04782d081db0194253803c818700f411388b31781019632c8fe7015601942918b3080cb0b7c1088ed704b2084476b86590566019410b803d01563b5c32c8113018603b4198868e81db2a6c3bf80ec818702dc0618ddd0459044e05d8ddd154503b6405902d02d2044a032c0ab00ca04ac0768ed701260ce411e82c4842300f4113859d01563b5c16f85211c3e2e8410840ab8cb23f9c19180aa861714b409740ab87c602ac76b803d05be0c2c186c8a10be90c2e25382599142084610889e0844b431412e40ab87c63b5c16f80ab132a0cac2ea85ee842324ec2e8899481573b5c16f83e3132a02ac4f0403d90aa1964758803c80ab10cc2d6403d80aa00f45d5412f8c06142c62e40ad97120cda032c337176e1904185812e807b00f402a821106520c2c18680ad00c90846056803d061a191c16f821101be2fac04484650e920f8c8248b38842301542c3803d061619042e68225015a0842112cf8f159a0fbc2ca40ad807a0c3418586410c8e01540568b05064a0c9c5db812f811e28a2056c05510da02b401e8329064e04ac02a833a815b0b7c01e830b0c8a190432380550b0e1734056812f04121754387412f8cb20b3c2f48bb70c22349a056c411159901960978043058900f682482df0daa019402a8c4d05be3b5c32c84c9161233948338225022a1df4091812b0e9200f40568671083e452c11d8258883f0acc3314225a0ce019402a833716ce13245848225083d019603290670423015416f886d0d550196108812b02460154626865900ca3e4c33884e30a32192405680c1180a4252032d06705be0194000421180aa0cdc113820910da0844113820905be2284387c7f90eee1c3a108c05505be27641088b5707fe164447f8bb48e1f230c4ee42d19d36301443f88bf18d222b2123c52121bd08467d589d880ab215402a406580ca26b2047c24305a22c7a02acad900aa023c0028211048e265a108c2df069e419c0478ed7000a196410888a1063e12fc2fa4211869e023c108832b011d1b5683386ab914226b44ee89bb224e2762331c1e3132a24ec4d6891f10322742047c65911e6023a055c9d90b962da2047c2df069e419c0558ed713c224ec4ca89ad13b2247c16c864d011e3e0c65f85cb04a2265a055cdd1140640d405480ab04ba02f4330c013048517d64ca85ef93a2247c2e58fe48baf172c4ca45d58c9a2762208c4111f1d173613e871d019a034430985cc8ba3172c6bf45cd8aea1aaa2e5c983072e25b22d0c0a5009231fa285cd8d0d450b7e83382de865f0cbc5ff449d8c0637241fdcc5d0d461a1c8a642598c0637240958123015a179c59d85f51dae2a742888463150215a413b89e701a603bc12c43c19dbe453219cc09316b500f6672803c865f190c53b42b381f20aca196c6750c1a167c2eb860d0cea23b468386a4818f132409480c6865700143018ed70cb212fc34784a707020cb4133863f0c7a13b488985e6842308440028dc90c063b5c32c831f01660cb429184ef09d6105431f84cd02862cec62e86a304ee363218fc60304ce009e31e914b0bce453476f8027222108460028dc91dae14442b4856704210b7e0028cf10a1a0002053c04d014d0ace2af912109922c242a18b1d0566460c09b42b396ce2a7c3c8841f019a2cf4121805284cf180c13386a281f3157c89085cb01f2436a143c59f1705091e128914c8423279c8a6402b8b4a19d4306802b0ba907b6129815d106e19220a9c2470fed00168338ad91dae2eac5a88153069e0f0400280911b6e0faa0a9cad902a500ee01d896c82a72eac1a7821116a207b4002898312da276449d809102a62772108cad9000a2d44048821112de2d044ed4211800a07b4330864b190636647b741ed95b221540f68ed717560d3c4f98af916a22b145818a91000a024457e864d1cda2bdc18386690c9a1a2c82788230eaa152425d8c1c83db3b5c4318afb1526198c6ed41538b2219347ef868b0ec21d547688b5680cb276468f89dc807b02b454b400d86f600346734005a0ce001201dcfdf0d161d843aa8866802f32d4069400d86ea06e41bd400590aa2eac1a7803b1dae0c540a9832b002e052c12b8255049e265c1da803d008e3e340e6879d1e5639fc5d48ccf1dca3a7454481ed000a003479a403d876a2b4c73f8ba91a92333c7728e9d1e4600f414380db03da0acc108870f0daa1ccc0328fe305bd005e76b8bab069e00ec0a9831f0a16) (ReplayFast.packedGroup 6 0xfbc0ce84ad11fa33bc06488e902be2b220e9ce150c49067660483e3091a349c0c485990caa23f426480c9033a074c0fa871916c239a20e9cc0907de123432a859907c6349c47e84c9031203240ce8fb3076e12c407a80ef0cc604ec33b821916261a0438c419d8c9207e408788cc831302242cc8189027600fc67781ee831312346048d270ac239ca09dd0e30c06125c60486251a4e15a409d4155833206540829168814f2dfc27584ef099a029a027d1110609012e0028352808b011413e83851ed608bc00a804f00962b2c3e084a703b2074c043868f222201bc216404584fa0e147b581f7000a1b441f587c1045e011400a870304f205541c28087159633ec0d78d13069a070c0028a7922be44443ff88310312179c24786430b0e146c0a48b4914fa0ee40ce8f3c82ab0e1438181f7010e128c387815519f608ba387c0031ed6386c8a647038ca6346413ec1f704fa3854676422f83ee0014117428787060ea414380c688bf117c5d946fb901a34e226ec40b09b91bae50e8fb28dc31944422437186e20c4a229c45303f11b565508b168d57274c4b2839b131913c62788da48d47188c071401180222d320cec19d16591a866998be68cdf26a44ae8d21130d198e05e8df8858f0b1c7eb465f8a0a24ba319c443088202fc37d462d87da1102314c9a90866277a08bc11701c518763a086328c2f282c49d46058046004411742b99632072c2f989b683e307c415c8d5c8beb24740a789a48bdf10cc59143f78dae0fd422083f70a81175628287f30f9e1e242f88fff189d17461ff82090b75173676988b3159e00a21b9c1190dd60dca2e0c599207d16be2cc8f0683db193c3e787dd0be21e3c0f645ad8aa615ea2d2cccb1f1a16d22bdc57b192e2eca2cec5f31f95161e117915f1d6914b6327865114d514a622885ec8a2f203483543879c4618b41c3450ba2ae12ba1f6cb6d07d913660a3913a89a7360c66844c596da202a093c127204a13b202ac20f00a90f7620483dc893f1ec42d7447b880e33cc77143218b220c82201ca9508690f76219866b09b2100c3c185490f7a0f743514479897a19ac3ea41ed9bca12f40f6446d84d637cc23e445fa09a3aa222ec5531ee5107e04180850716065a208c941120e232c4a5416d841e3a14856816c881b083c0b643eb809e08ba0b6c64d02d90f762f88af28043003c010842117bd0f663018c5d0d460704251435b810e39e2185c63f0c860c2a06cc0d9172d09c60e68f0081e30e146d8840c813702845b1838b04e2445200ec38b0162068400e89f901e2026a0b6c7f911d62d5a04dc1d103ae026c1c58fd106b60f6204dc38b1fa202c41f589fe803b32c400e838b07b63f4404d411d9d160e2c0588fb70c7605b47e88f7d014233ac08e8105083e10441ee441fa22e3cb4350844482db0e2c1d490c71f2e3dfc24f86a481370ea41d6816d01360fac51b416d871605b40cc441181621a9c35281bb0592197a138c1d703a202841758b63112a09c4069845d223620c40338ea0850f0a1c7d4440d88c2435219dc46102ae15120b6c11d020a443c471816c83b71cc47ac913a82b30cec0ac41938326076c0b643f384ea43a2185c30b22950fae0618bd686e7051c761435b96520f9c38985e8869f32b42e18cd686573cac2e18e9c85f30d6c79687550be20caa073c2651111027e1c18275006231fc17c8083013e1c943e585c501cd0ca617f82090651025e6e486030b823cb4321863d012e317219dc27b0f950ce66308294836f32347db863b0c6e06da184c4610d1e18e431b85410a8e3cb40dd82998c0e128a14ac461156e2c343218096836f09d41a283e9036e0e92108c1d50421059e18482750e3e0a6414a802502cd0cde02790390259081e18782068663114413285ec865b3db43a184c48657203460d4329868a393c018432785b22ef2192c6570992448458d4323944e3f1a190c20f16ad0c7e2c88f24861b26ac31442fb89d6164c28b84e8829b15fc0a642078b4e081a003c341000d0be62d2845e85d3132c20642038712080a07fc64d08f5016e02d80fe85bf00147de429b8caa0a6a168c64f1e510afe3268eee812f0dcc04b8702852f199c3ca4007857e001a073c0e7052d0ace52c8b7e855b03246508a9e8547366c3514213860a453430182f305d20bec47483ad0d4a438c32086350cde15a4165831e818f09d41098554802f0f342ae8016814b09d405281250b42004400a8b6705321914063871e85332adc1f48466850f09d45868bfb14d2126452342598fca27ea11ec61d08da17c48a042278b3217b4302914e8243190c09084ec83b72a94113419383b60e2c0c9422d85f24372113c1db15fe28ca10fd18302c90876301914e842f0dfc1d4834c8423077403741ed8a923faa0b4c38304ea11e2095c7691c0d04a651c843307d50496052804d18fd048e0dd80d2823f114c0ff41138926124435440ed8b42265a063c29502cd030e309861101a5002e3b5800b0a52087419085b281730eac30b40ad84ca11442ca40ab8c061c8c2f3863d061500f607a84b080571184472400d875a0592002c005209200f400280ab06120e045bc8659015a00344cc812503da1964055803d000a19d418480ad16f200344cc8649023e04a426980ab061200f432c802a801b00140558b79007a182400280ad001a))) (q (q (ReplayFast.packedGroup 6 0x24fc0488953012a427c362895084db2294483402b812a255c333802b12aa141c136402b928a00ac4a78b99129100ae4a4894503b22544219809112a6255c2f985050b4a3c447a68681170e0f8c27e90f9053600aa048c957012209bc25383a081230244137c26f128d024604883cb052e16bc4a7429792ae19340f78951052e3bb41bb8f27053107be30081ee86ef193420840918796195c1b0916d1a32024414bc943128a09bc4a384a712ae195c4a88433052e34641e7894107320ed479542978c5a078c58a8e4c84df11a4137894d000e354c1bb895484df255c7e0894508d209bc4a78435052e17c41ca815f0e290e864a484170d2245ac4a689450a3a0e841e5cd5312a90e8637487a112a10e064a6864d1f8240c2137c9470b5209bc6a9895506d6253c6a989550dd21404348864d0ef90dde1b58951129e251c3268c5f12890dae4a78673128a0dac4a38407177d07664a2867306ee251c0ec81cf012a252435e8ff283b325347e081d90982255a0ecc4350be207621bbcacf1b550cfe28c83810cce0cfc38384c921f2167219fc6670c3616742a490f90d7213242ae432f9aa625547fb832f1aa6255419f85010a3225145928948867f354c4aa865312860cfc6fe8f6d05b2248c2b7894106ee255c6b783818dd225421bbcd53147a25521b5c1cf12910cbe6a989550ce21a0c4a68d5312aa19c432685011bd10ad64a68907128614043e3429991c613245b38049119d09be68f89508423192c1d0850d128907a6338852083a743146ee85ba837f13243ac41ab8a5a10cc4db418d9936325427c8c6a82d725244c489bd18ae2582016c02d037e2b7a06bd11d0b6d001e2538c7d03a615fc31284ad00de001c108816b07c61954347826f11c9017e61c844b1e55001e0e986250afe12b4037819b229a16641f18cb922aa110c32a868f0eea09bc2f688e511de063468c836b06de0a64324832f06ee08ec003868121a1001e55f86250be21a240f4858d04aa070c26b83810cde001c1eb84810896035c0d58f2a800f017c1e58c2d18722fdc06d82b50dba13cc0038c1e87970f2c2438c52879731142418c40870319bc66b844b17a50dde8a68676865f19542cc868f04de17b41f188e506d6074c65c914d11de0a64324806d0ced0b064d6917b123d0a665b9875884df074c312857f095a01bc2cc8cef0b6a057c47e9113085a0dda0e9c26f03a6195415d815e84df074c2cc83e30b6a057c47e80b3031a452c8a7822707961ea406440ad828e02b20e9c6230e2905ae1d38dee829b074c8a7409da23232e204bcef31d5636d47268f2b0f8a311a026c04d1e82025c0a6404d809a02720a4c7a90d0e1892051c63b06da1a3a04ec461065e34ec2f581610531021e346863b06f5013623080871a321a3c481836b06de15142a3863f0992013423e84a7095643941ff8cff04de17c42d1856900da2d2428d816b0311013604e80871a321a3c1b785450a8e133c0a084c90702240c81a84ab01460134253826f0b4615a4036851b0292267c4cd852d13521c4c3d2426f8a8e190c79640878c72150421e86350c761a3404384a709463e5c01f409d88b60e0c3478f6b15b20b04571878904de0bbc31d838305820aa4800809d0d82189222dc789070614f422d868f070618ec3728dd506f612ac37a426f84de128a3c4c87305290486783841318ca04823c1c5030c9e40c21dec9c313621d744e0422b877a064c00bc63f002d08060a58154827f08ec16982430046080409f421b84460492014c599156e086c1158be508ca00a20c1c78112a501260248105030604b23c0cd530b0225523bfc58112a51df64a6903112ad19f6329894d012a1f4c33e89411a322c5233ec94d012a25243f98fdf1eda1f8c33e8d39203e255a33ec7df12aa19f449f4777971e1f4a0cbc3910142065c155476b84121d5a3b4cebf07c51d2680d83e28e870e6c78647198216402c38c47338abe440416a86a68e530e2c75147238b12440a38eca8f0ad51c6608685428a4f149c7c3471396be243a387c5cf0a390426098812d021213a2381c005026119b6336839b0be63c320ebd09b1715047608e8fb71d16075c0e8863701863cb20cbc19704ca30ea368c20908cf0b647534025804a45cc5b384668aeb19cc29043438dea168c2ba40ada0ea1cdc3c9874b03ca02b41a145d19ad2174442e41db872219443f98fe30d161d2c0e181da84e71b4408a87310e6e1ce43a5876104e638aa368c0a1072233ac0cb81c31db9076e3a081da8cc7067434543a585e60e248988493074a03a47d243f387e60e922dcca4b000a29ec3288ab50b72001453d865115ae2ad2315d09b1b790d5e0e183b8846717c41ab82328b733c5c5ae421596c6304410a456188ea3e1c48884af0f22106c8b98ce3182914b6315899a89e313c46d144358aa6200c21a442d89222a1a210c4e7221d105e281894c8807193429643ef9afe248a1f5c4e1084103f600980fc876f149c2b5434d808a16da13cd0a913c908be394883c843308244094169882e16ea092c5990b7209d42dd8169150a04920fcc669068e43c43c041f78e2a1664604806d0c4a123423a8f8713ce23440b080c883eb0d4436941ef8b3e19741358b9a83b3403c5e6419d8ece1d043aa8b208313245c49084031225057e044848d0b3230241f181891a4e) (ReplayFast.packedGroup 6 0x16a400089a9025a269441a8209000a07b4107820b12562acc6158973039a17c44ae83030cd22f840898f0d01c23e9c879412d94ba2574112812d1fee26a2096c22506a211344d1822b125604b41c482eb045e2682115c225089a268c76b81ed060219443588ad7134108964c3895d044a26a400281ed0ca208ac36289a28457261c00281ed12ba08944d4839b04562684790892b048e0b5c12c914514be00c212cc5bd130e00140f6895d044a26a41cd822b13423c8449582470cd20c0441a897304b2315c08990f30d2a07e212cc673092a167c32985f10dd62e6a123c39b0cd219b43a183c3134617c43b0859f228a17a43a6833512e508ae875892b0da20f8a112c95d000a07b43288ad70001087e2a79012842b19a41808c5718361d0c104880705ae16ec3a38d5b0449081600281ed1256083c0fdce8d12b907c61ce8a6c83d30c345cf414f9fbe20143b087f90e8e0e6c75683c505ba053a014c57f0051077e1f883ea836f33a40db41a1819e06820eac00d0561074e0268204837f03cc39141af8c1e26ba0d4c87304b106860688ae6832b19443e94165870a0dd20abc3a50689053e1808c1b0f863a347e3848b0346376209cc14d07c504de35f87790f620b0c203858f047904b6175870d04464082092c1470a6a1fc2089cc1b100a1d3473581a91eca201c3a38743226a2f84070855903e1040607781d281f31b8c19886ba8123121410782d9052219440fd831d02ee4202014c029024901962c586a0805b357c77c8c5119b63cc40968e54802f43bc7c6859b0b6900362af88ed0202157c07c88110ce2003409b8017005a2e1c07c402d86d210a200bc11301f2157c00b80910a8a00b467a90fb102204dc06980e922c203bc3a791210e162cbc88f85f1001a04e47d481bf11fa00040a781910bea241403290f7121904e607c855f102204dc338800d085104de0dc8363230504b60bb813881f300340028113005a005c86f8cf50abe0d4c07c82d30a4204b45b3870b218a0f4a07cc017005a437c2af80f9025b02ec29080c90b9e2d9c0dc90e3122103e6002800d06a6044c0488cf50e1603e489280d281f3184c08940df869e337a048c55f091a124c26f402d8abe1ab4016800d0a2203e40488703043e0322048c02d012213243814091a24200b406f80910ca619c432440918226157c5a8802d002e33d43dd870b0c26437c04986ad0842091c09680910026322a089c55f001a448488086a90c7e458469785e8805b00b431f9161030a02c2016c55f0d4e003401681b902ba10a2016c55f0d4e00346d98dcf0059040600684be805b1ccc2af854511d2003425f91010926157c19d84b2802f33d42af80170d4e1aa431f9161035e03cc06140259aa639ba00bc0f30366003467a855f004a0f9c16a8499002e0eca012c55f1bca00140068353220218fc8b0810b0a820fd466340178d92077a006ccf50abe044c00681d510b2077406986130d510036089800d0abe206c86f8017005a379488082a30d5218fc1d68a370a82059409b84a90046344c8a780250a4100b62af88ed032a055c00b881b0abe02ec0808451095202f486f8501001a1c647fb852101920c940b281370cb61a740118b6704863b5c0f683ff03420f8c33c82090fc63424016877108e225d20d0c5b9058226b44d38f5b0eda11c20cac55f002e206c0ab80bb02020fdc76b84a9224203a407780df21be14040008195026214840f4841b0ca6192429f8065029e244c1ee891a832b157c15680b282af005c07c855f001a044c51b90e30965005e2af8157143e1a9c35482c901ea005a0abc38b02ae02c488041578d3a055c0d0824682af0e2c0068113146e03a40ca81570a7e3b5c2af91210bba194c88f87290c92004c1b84157801a044c51b90df0abe03d481e85cf06a21482089c00d0abe206c06880bf019e12342508113092608ac080400d8abe206c14c8157001a150467a83890d1e18d4399910113d2178c17880e9055105e67268e470892304a0abc55f19ea0a640ab829707560e2440d81790a9a1c6c76b85dd1f6e195c10a417982f22b9a006c63f09a200343534299a2c218e47db4297943e044c172417582ea0c5a136c6510fb9084600281ed83b200ac1088ff712a907661e5818384da251414b894f005619c40c1841311be2cbc4a88433147a073c0908bb90569060e0ec8951129202544a2802b1286060c51e850105320a6c8b681ed12450a6e14b894f170e43ac1c94299805619c432981830ade175449141d9852e07644a74297852e00aa136c02b04da253c14bc297065e254a14bc781005509b61e5802b0efe00ac30d821112aa19c413681cf095d09b6136821103b22552136c947042225544a8826d005621b41a8867d128509b60158a3d0a3225242f78944812313242a18b671d9231ca015c957079600ac048895103b20e044a7409192ae02444a9802b129a3f042d6402b87962514015809112a6255c28c826d129e09bc4a882970c7e13a41ff905a852f0f2c048802b0a3209bc49f895112a6255c7ee894307361f22137c673039d09b601583cb0122254c19f8956805700ac04884af12ae2524015894704da253c205809112a60e8c4a88d5306d62552136c02b128e025413783e31812088c34d83ff04da248a137c943012a02444a98957127e0e6c1f7894312ae)) (q (ReplayFast.packedGroup 6 0x225c0e888bd0b8e1d443a980b50ef21bfc08e887d098e05f446e811516ce078432b8fb7110d07861ff808100f601fc27d88fb1b72104c469411d800a225c0e888bd0b8e1d443bc80b500f601fc34d88fb09f6221c08e833d11a50746002837f075214ec0e8887d02ba435412983790bc61a920e8c89700fa01ec0598cc311b906be7fb88f481d71c941bd4009801203ac1bf8e45074e1b3c07981e1150614746318b491e35002600480eb94ca0bdc312838f178a12b4303879d0cc2096a004c0eb0011064e7fe83de8013064c53282f70da60e3c86290350a460024115827d026200946988d2918ce34fc1418a48832729947f7863f175a0e3c084c093218a13b2075c38b1bae1b3c0e882f717aa032e0378624811b1bbc00683ad0325017e0f68731025900b602f802c808f39bc685400984b6098c12380090212093c0028c63011a090402384ef019627b411c40cb89de318c06580eb04020092075c4ef1421032e2778c63019603ac20f81d1035e034a023c0471f2a0024126824f07c1032e0128a10811b091c0048109049a093c124823f019602341178d53047908be429822e847b27b463180411692331449d408d8492091c6a9824d049e0424004823f019609241238f8b047e0424127800518c6092411e808d1ce9032e065835b045e27b46318b4917463eda123c009049a092411d82a51aa608ec126824f0492318c49d8e751dc20a0476040098212093c0028c6307163094004823d845e08e60128d4080130e241bf81fd071640d4084824d049e092400980230f3a02ec0758adb050a0024482422f89de011c52d410980860014117838b194a4314084422f849a093c82983e0845713bc0218108827b04f42c98c7309d5089624d87d0842b02f484e420b87da3eca102d05309d907ee025825e83ef0b24163416d920a24a40e28932829b06346bb82831c5238b427c8d748293142400041378a1216b2096c11300aa19cc4bf8959029a260400281ed00ce04b44be409d8866000202ac05512fa019e32681490a0204dc4bd800b2062261202ac0550226165c0338981000a07b4328844d105625c4193892680cf027402ac11312fe05b44ba806700aa07dc4be8acf08821a14000890b026e25ec4b881e3038a3bd20fbc00b130a199409b897b0c9a117202ac16d12ea25fc0338149026e1474089916d124e346c0f6800b130a1994090800100aa25f2033c5f102da25d44bf8067029a2604089844103ee000403684331e9d07de09b897b001626142a4854f20b225e20b6c97f029a260409b897b02da17c4000813908f625f20b6c13712f6002c4c281490a0210d20a6c13712f6002c4c28553001626140a48501026e15ec4bd41498226052463189708293256409b897b0016261400281ed0ca2390209bc14912fa04dc00281ed000205341ff841312ee09b43c28fc4829b0524604897c829304dc00281ed0002044c0a4820f081a3eac08a83ff081225dc28c84ee829300dc089413792ea00040a6897d080e00140f6814902261f6c74280b1026e26020a6c9750292002c4c280070b3226043ed8ddf0ef21afc4bf8bed0479002e0a4800b13021604089400b8002002c4bb87f91fb22d947e2906312f9002e000800b12f600344bc8113105e14640028a31098607b42a4814d12ea07dc4be816d006d07de28c89f0829b25e43ed8f77170211442f88715026e25f20a4c6510421002e005890b0aee044c0a4897103c607143bb41499fee044a005c1130b0200042848981022619c46f481130ce21934327865112fa25dc00581ec825b0f8c10481130b0207dc0a68985201225c2089c9831aae2562084c10909dd00de0898037190e194c2b783b50ca61a3c36f86530ade00348b68671072a00042d48651147a073c28083bd0d162c943aa897709b2244a01bc113006e21b413486530ade09c201bc11304d2194c2b784690d1e00dc09681cd187204ac667829d054239747638ee5200a39fa01bc6530ade09a434784690002052c12a825722ce093c2368037039a04b64088585147900de73f8f2b1dca333c6d38e9d006e066c0cf82391c85044e0588939025a109c08987ab0f6e052449b85910f0e2cbc49e414982261ecc3b7812d084e0004137892f0cbe102422741138002194c0898937089a09bc494892f0cbe249420484bd06023a6431885ab126224142c7800d203a24f449682f91a32249a089c0011d521024089892e825b0004089892f025a1ecc3c28b64825b102475485ab126e163c313862f0ce61fb42268b9b0bb624f449489250be208c41cd91370d2d044e00080b11272194428c826f126e249418081130f561cdc75483ff1daa13ba089c66b0b221edc18f893d001a1adc49840b1800202c40f78937079e10cc7888351124a0c04089893d0ce228f40e7850107ba24ba089c929124a10cc335881f07363cac253902f029224b46da8f4f09ee0afa058c113025a0e4405881ce825b16a42538519062a0bec31f81ce822707d42538c2b0b52106c00089ab0ca615bc30181cd076a3c8a000c95d000a00044d083e3041207b40898b8b134d044e00089a1025a269408981f7981216646778a6505ee0d448628b12822704b44d28001134216044d48839130e00140f6895d042a17c40fb81388003081452e8001130e04b40fa89a4800300140f681fb077e) (ReplayFast.packedGroup 6 0x1fc4f080030103185c414407f927600140f682d90ec608241f1861680f701e449d8399000a07b41df865117a201e449d800503da01ec264807f2162276203fc00503da247c0ce880d000e34e44e8407b923e00140f683bf137639bc7048c2313b2001c5754079873200140f6830300fe26ec03d807880ff195c7bd800503da1944331891e80fb3bf44ec407b800a076c0f64079a272247a023c13103c62bac0234067932a2bac1e240619aa604740308067103901860308005026a07b4426865108490186413885f00f601f4030813500fe01e4146872b0dfe131c420826f10ae14643938f6d0a5e28f44324079904e021c03d807f087d0186002806103b1019e05a80810152001403c80e500ce21d443b88691ec21e6c3aa85c718de21ba033c0a9108e0184419806700f2217c426807d010207cc0e286f90dfe1e4c3b284370a6501e642f80670ce202a403c807d0102039428c89f70a9203b43cd8533108d03b6033800510be194c2b787550016171c0f640e580fa020407286fd0df23f4c3c98439000a02a405a88751126235c08c8c591145039600280b5102e0394420406790ca43ac054884701da217c329868f00fa020429b879b0eaa130c030807f071a0e0c088812500ce22e2088c88f0b8e22c2076c1110f3203b2088c0a9016a044443a40ed90be1d4c5d780ec822301f40408536815304dc054811111820e0c5c3885e826f217c33880a90ca615bc02a4135816a205a054c0b50152001411588688153044442f8653026e04d40b388f7182a04540548fe71135059e006884c826b04dc03e807b026a001400681ed080226ca09ac11100fa01ec47081670ea61bfc263813482cf04442e38134826f04740f986f90e96171c1084135800a226a088c85f0ca6044434780b50706047409a886f01da1d5437d413580fa01fc0f986f90e961fc4416411d80c220ca088c85f0ca602d4030807d00f6044443888c70ade2b64458888f0b8e1d4c37f84c7023a2312088c85f175e217c05a811110de25ec56c888d0ca201f403d87dd0fc21bfc45b811d82fa045460a411180fa01fc3f8874b18920842076c0b500c201f403f886f0fe221c206fc5031c7902d642f806101da383405a811100fa020403d83b501be0474460889d0736380409b8ccc823b044405a80df076a194c03e808100f6047445783971c02061c666411d822202d406f83b501020e645d2807d00fe30da06fc07d11622324463889f20d21d544068e5e816b01f405a854901be0474458889f20d2421c70c411d800a037c05a854900fa01fc09a888d023a222a09ad16d016a152406f8135105a01f403f90fd16e219943348209041e215c7c588a6826b01f403f81351105037e0888864816b0444432882d022202d403f80df00fa199c87e807f076a227c1ce8ec4816b04448b68167016a154c432416781be04440c9816700fe3b1a0c9c1110769059e34988c911820e5c45740dfa2da059c2f285e303fa2f640fe83f501bd059e09b84550bc611548b6807d00f6059c76f8013191211dc5d3416782ce189425a416780fa01ec64440b580fa01ec03f88c711ee25ec44287eb0fe219943a88857016a07bc14688f0822304440b381931bca178c63c86030969064e088916d02ce11547e186710ca6178c7eb81c10ada0b820b3c1110e6a204487d81b9076504468b686530222061c03e80811c2504de3298186822319c4329808100f601fc6598abf026e20447eb81110bc20b3a09bc07b010201fc6598d2f157d03b68b68061000a07b40768b86826b220408ec66921f903b61c2807b00fe20cc40e882d0b8e1d4405a84fb051a021e428800710b50186030808718c614644208c630a023b5c0768361102d03b607286fd1fa63f640f681190fd1039603e807b098e07b2043c201023a21f4043888700fa01ec03f80e506fe22f42e387510ea602d43bc86ff09f6131c47d88dd03c20a3c2dd40e5810e221c347807b00fe196432b868d0caa225c46e88fb026e1cac27d4087823a21f403d807f071233a446e81370ea6039445e81b704ea03b43478659010e2dbc44b8163026a04645ba40ed91a621f403e808100f6239c0f2879b0e02131c44b816701da163c2cc820911f6102c46a4137823a21f403e807b0dfe131c1998896823b01e403e807f023a04dc00288971f6e18dc0d783e907e504de443807b00fe1a6c47d8005112e10fc455411d840222ac0308a1f05ae01ec03f830105d6221c144820f0d3623ea072c5c704010186030884d10be318c280807d108e0004261854b211e1e5c3c68feb01c902a639085c680c304740e8884d00c2001432980a91ef2205a054c37f016607b4420807d00f6330a030c00500c202a44bd88c1116a04dc072c44d10ad02a611581ec80c3018448088f1117622a403e807f060e0e741b287550a2d01863298f7903ea01b40728351109e3fbc0548a7f0c7a33bc06f806105ee08b206fc857032601ec03f8cb70bc6037a0c9c08100f63362072cc6308c21c3a054c0e51406064c05441d183a221f400288970ca2020403d822b117a03c42fe88d2845701f403f83d483a30744100c005112d074603e807b0ca20744443868b0fba1f84380872d0ef623740be81e1228d074632887fb023a020403d846f11a601f403f8339035f0f5445e411d80fa01ec00281af1fee)))) (q (q (q (ReplayFast.packedGroup 6 0xec00281ed10c233bc8988829022609d41d284308053166401489ad0006265400281ed0ca220ac2da869b07fe0b04239403b84120f8c1048003132a00144ec8617071238c404580a900520b444d64029805227440018995000a07b4430803b0412012c30b838905e60c241ac803120ca02cc4e389e5025a247c4dd8b4906e5012e84d803b8076012c2d789d88097000c4ca803b0cae3edc49d800503da299419089dc807700140f6803b025a0c0c0018995000200a44dd85251692012c59f80670912247c1c58f6b0d1e2e4c7508bb080cf0ffc6048bc8809700a40018995169226ec01d812d13a200140f6886107120c241ac90eb0136271c4f28373123d00ee00189950052274417b821713ca013413c89c712da3bb45a4803b000a36f40f6403b8e6e1cfc7b687a716ee15f41ca81c31bdd00a6253800713b2000c4ca8005135a00a44f28a6513ba0bdc000896d1dc61eac3a5803b0412185c0188e39066a04b201dc00713b226b40028003132a29944ee80011dc61ed43a0802913ca19942c881ed12da0c0420380ff0076011e836812c8077000c4ca837f016612f44dd40298006084c4ca4003805200140f683bf0ca2000c4d6803b0226012c4f087f90d163f4c3968067008e0f8c104831705fe33dc49d82d917a23d746b9839504ca059448f4047808e2772033c029000600ec089804b13c200140f686510d161cb403e89d900ce167c7c883e30b2a2adc10482651eba24ea03ec59f000a07b432880290006012c4f0868b0e5a1fe47e9803b02260efc2d480671f222adc49d861717a23d740488317072a099448f82ff02c9019e03085bd000a07b432887ed13ca053c4b6404b8076044c014800503da1944025865d17de24ec3fc8fd300fa019c4ec407d9f0e237a025c9dd0076044c00281ed0ca21fe47e9804b1566082403f404b8052000c0258047935a011c4ec404b927626b400281ed0ca216641f185b504120ffc11380f9008a247a01dc04b000a07b407288290c2e0824328807d1d9e00ea03ec00501ca00a40f689d9138e3bf40a3819d07aa039c4f2404b800626b407289d913ba011e68f89a6800700140f68047025a20a4023812d000608242e58029138e247c0a3800503da0c0c2ad835f022a39bc3aa815100f9000e02380030b9604b400281ed077e19441398bd11275000e023812d0052271c00281ed0096021c001891f0b5e02b44dd40878096011c040c6030271012e023812d000a07b443089d90096279404085310c2e41b439e86090f6233444ee40818052271c096891f028e00140f683bf094e175c5758e868097011c0968029138e0e640258d7b123d012e023812d073200140f682730101011e00283bf008e0e1404389e11ed6028413a80450c2e1a3c0258b908143011c04389e101ae17a48a580a1016a279206bc6371a31028601489c7000a07b432885f10c06279410f84a713a1021e02383850052271c00281ed010e26ec06b80eb127643ac05088950556276416b91151c0a3bf2075c6511afe09b41ca879906f20dd40a286450a52079206bc047070a00140f6865110c2099413a893b05b20a2c6bf82090c2e0e542dd8169081e0562043ca83008f011c4dd8657000a07b4328856f127616bc4ec868b0e82019e6e2896c808f247c00281ed008e2764704879f12761d8489c832910b9011e00281ed02321742014c3bf000a07b403389e5001a274407581130052011c4dd80ed01e2147c06b404780ce2794014808713b2003426485230e0d00a603389e5001a27440758113000a07b41df865100520444188804b008e0e140ae80ed06ae411a088c9bb00ce279400689d1077e00140f68b490a3e035c03389e501d6044c006800503da0efc82b90bb12d900a603389e501d6044c04389d9005224ec2cc800d000a21842648cc9020e278416c811b0e4a2a5c2918ecb0221046e5fc8b8516d9044603389e501d6044c00683bf000a07b4129896d15d62dea083c6550d1e08748998367027503b60068b4881d7021c4ec80e5800a1da40f6408780ce279400689d1000a07b43288087135a03941ae89ba81cb021c03389e5001a00140f685a90992039429184eb022a2fcc510811281cb019c4f2800d0a46247c043806713ca00344e8800503da2dfc159813d022a046c7898bcb020e0b0438f8bf30259021e03389e5001a00140f6808701ca04b418190791fd903960068523099216a44308c2705d2164c517408780ce279400689d1000a07b41df89bb145a2d2428f89dd097a16443358087022603c406bc91f03c604c440a40878ca2432a03cc115032d019e00281ed010e276403389e101ae247c048893b00f2044c3288861052a26b43fc8fd909ba26ec264907f0412029206bc08700ce278403c8113000a07b4379893b0c2e119c4b640878caa01e4089856f00ce278449d82d9010e0f0c05ac39b12d9021e002908303d9019e03c8113000a07b41df865110c201344d68087000e274405a893b0d161d9c38080d7123e0b04575806702f605fc1ca81451cde13240af854681af0e140ae8b850b32035c1a680ea816b01e4089804d0052021e03c8113009a26b400281ed0ca22764043893b07061bcc48f87f91fb21374054c0b31375021e4ec800503da01ee107807b00ff36f44b6407b800a11640f640798d2200140f6807900f6) (ReplayFast.packedGroup 6 0x104c08c8988814b19446c2409f8d2203fc48a807d013e2bd436a8dc6813f245407f809f01fe19446c28914813f1a44180807d1dfa1d046e291391b7a288c4c48209013e0292080c7610f460f141ca839b1392091440840ff922a2aac0028a4d00fa2a2c55781c50ca203fc5568fe50ff211fc83b83951fa6285c3b08345078e0bfc16b817481ff194410d847f142d00c648a80311aa62d62018c07d0062354c57b4031800a29d401880ff0736354c7f28b5281ff354c5584031933a00c45558ab1038a145425c40319392084418080ff1aa62d545a981c50c420b5c16c8a43220e00c43b589dc81ff075c07f87610e7218aa07fcb53038a086c1f28a4281e303b42b7407d9aa6000c631807d0a3226c425e8c630a02084446d891480fb01f44df86910ad6318c28e8553000200142268351138610cc3168f0e81db194c32b8e1f0a422f0a075c39b060212f418c87370e7e0cb43c284da81c33f7c345880501c100663268fdf100a1d14332859100321d6c27b87c280c31944362806081cf0c3c82240c7818e19c432d8ac680f7031c03d80050ce2236414f40d785b206b2063c671000501ee3388b48809b047c04740459ea63d542958e16805b0ea42188df700f617ea003c06d000e0bdc00290eb0caa00b41f182511fde3004022804d0d1e17342ee8392808b001c1f182511fde18f42da802d04523b4c073800707c6035c17b80ea805b001c87582f707c609447f7863d0b6a284c73e401783664332003c101000e18942498df311be005a003c625181609841a88045000e180c0634007805a001c2d7851c818f001c86e83bb02bd01166058c09005a001487580070caa0984340859907c631f42ca9105008a07ac28e8039018d00b637486830c7a16d47c690eb147a18942bf8b9d18c63b4c0028007000200b436d81a5020a03b44f880c921ba0eec07f84f0805b0004341863d19de1ba42da8f8d21d628fc51e86250afe2e74344825518c6001c07889f116fe437456e83bb005a03fe50486ab0a123d52078c6830c7a16d41ff8a3d0c4a2e741048c631da600142f890eb000e359c2e08f5501e2437446883bb03da05ac50486ed0e5e0622078c683000e359c7aa863f147a111450440eda1d619542e08d19026103ae87583b502be4412073cd63035103961ff8d5481c3306c3e1848b07360c043b387410d860f0c1e28dbd1f8e03840d180b481c73ccc2bc8e4281af43ac02740c78832129400385b304a2056c392404f8c061d7c0639133179e3024209804f043a44cc09d8d2f059a03240838d8c818f001410e80c707c6011409840c7a2662f3c30191330b3215fc1f185b5018e04e48a68ac908ea123457089e7037a057a063cf870b69030e06680d10756182c67c406180c2053a05cc061056d016e030805a816b01846ec40ad80c21b62054c06120e5029e03087d88143158c1a1409b95862c0204cc5c5157102463488581009502361078c7b1b79022e4c581c5137d021e33886830b0a23e203fc70b01c501f67fb89c880972714025807d010e001403f864d0ff23f4c533865322da15bc5038ad51cee1cc2043c04b010e01f403f8005011639dc8b68914811726742048d68810f012c1df8005030501fe002807f141e0b646fe407f939201fc498899d08123e7c4e4407f800a299c0438a3a809701f403f899d000a012c5788a55144610241078eb30f6a1d046de8a8a809716a44e4808b0ce200140258a6680ff01fc4c5807d0b522724338808b0097012c5318ad481172674226875d138501fe0028c8714a901f64ce89c5139201f403f89be810f0b643d690f70ec240ca03fc64d200501f650a89c880f722646fb40679842311c2e18c5480972d0c18183551aa62d1c1a8844d168a1d5c358820914760bac1348c71036621b480b825a8077124409140298cd21fba00ec6511c75000e00e89d9000a07b400187690259000e00e89d900063a3c4ca401d8006265400281ed0ca216a401489e5003a25b401d811306fe0ea406386171b5100ee4b6801d123e00a44f2803b0c1a23b433a86a5072a152400281ed009627440068221138d012e328880117e63bf40b8875522ed00ee4b689dd000a07b4180801d123e000c4ca86b112760e2400281ed060202cc4dd913d097a187200ec00503da00ec0968303000626541c5802913ca16a4430804b00ce185c00e89ad00f6277426989ef022a375c4dd80a7011a148a03dc04b0006265401489e510c2183447686750d4a375c43c84971ae1019e0258003132a00a44f2886100ce23b433a86f10405019e0018995107626ec2d4800510c227744f7809b1359012e4b6800503da00a44f28003132a16a4430804b127620ec4dd809b135a102c03389dd1d5216443d584bd10f5019e05c867502a60ff442589e8809725b400281ed007604b4181802913ca3714358873713ba1d2c30686750d4a0e540738e2a807700a44f28003132a16a400281ed10c20ea44b683010076185c3ab834b13b900ee1d4838b050e09d42aa8a6901320de40dd80c2805325b401489e1000a07b4328803b0b3e377c4ee403ba0ee201477e8755007604b411981f0807700142d48003132a00ec10491530c2d00ee00290a703d900a600281ed007624ec014807b13b100ee01d8003132a00140f688610096191441481570225012e001899505e6)) (q (ReplayFast.packedGroup 6 0x431401982571fde18fc02fceb909d900ce86280ef004e01ec75c8519000218cc601814b1bba459c5b384ed0c7e190c7f78685049e020c23e86250bc601bc0cd805f01c22864142856b0066108c799405f8ad6078c040814d1aee0634019805f01b6388471284330169020e8aa84b080f74314215405f83c615ac0b680331c9500ee79884f51b4d009e01d8026809f05e4000403b80be03c48a680830762188c35480c107f6190405d80cd00760b2c1be805500f6013c31f86a3010e001413d858703f5021e04183b1018201548a6862307f61aa431f807b0ad20c147c3809309d9020e04190c30c7a33ba041d14d060a03d44744081850a05b203fcc1302563272039c0e5011d009e2c082bd004e01cc31e849c80e7452c1e086030bce074c040805500e631747dd807a80e7452c13b80230c06179c0e980730d3e14e407d407380aa154403d80c90a22046c7244027857a180c0398027024501ce15e8dc90c06015403980c322e20f647c3863f1e1601ea039c0ab1f0e0c2c02a8f0b018e04bc55d855080bf017c11d914b0c7a169c047405f9b92182202ac00d013d014e2648002809b2d9c00140418a82000a01bc0c9000500ce0018557148900b620280008043141400040139fbe1a2c41487610eaa3b42008c05304ba077c089400d801a008451e8519000a3834098400d83aa00340108a3d0a3200146088f990b0a379433886a7002203fc0098645005a04047c38594805b001409884930b0a1a9c2ef80910236063c6e7847d0965004e07c80a50266004c1894021806619c451e85851bca124c010802d00221a9c01b858b0a32013407680410b62021a019c005147a19c42c28de5092600840b786a7072a43ec2c58001002215dc25384a900be020c51f814b157a1d3c0398e0d0336015409a8469000a07b40bc8fb901ba072438486cd0ee61b9c79f80331a9a156c6a584571a9d017e0c88a19010a1d3a026c199070a28aa016c3cd073e03a48954021809a01fc4368a3d0ce216146f285f10a3200140f68095005a33840108b190f9e1a14357402d947a14640028011012a07b433885850d4e379401b85f121f6028462c805f063a00b4104895b010e1f3c4b540a1801a28f428c8005012a21b42c28de50be2140400186710e7e1e147758843004226e43e78685131101fe0028011147a1464171807f04120034280800309860282010ca3d0b0a379424990fb0ce21a9c0088005095a2e1c08e802101a502863708bdd141901fe0028a3d0a320044171804d0ce21614353902f1bca00dc12e85d30205013651e80110ce216143538de5092643ec0028c0301de1a1406983b10726024201bc49301ea28dc509402187620e4a008ca3d0042004412a886c802300841118519000a00842c580d7009a00343388137006e0014008812501e20c4a026c391222900de2c2804d04fe01fc00285190ce21614353902f00022c2c01b81e91b5a13e479c407f8a3200140988585009a00045f18d5108923562026c705165d008602682ed147a013403f80210542024203fc0c5019e01fa010c519014200842c284b30c463792010d0eb004102860fb80d30aca024435184b3072211b4875901104fe04e2026c67102760a9c05e80a10bfe0d6c09d8671054e02f405089f70a32379400685e30aa21c14259804d14a611f2050c00d0aca028205ec13b147a19c42c286a7017602f463f8c87076502d621780b4827728f428c814b0276021e0068671010e051a09dca3d027603b20a3c04d04b904f63388005026904ee51e827f01e241948758671000a07b402a803717e504e600285190262040c01bc1ed0a3200dc5cf40ed8b0a03a42ff84b280f3082403c404d81da013209bc0ed08a504d607686ea824b03b46d7412381da099a08fc0ed1655047607683c8823703b47bc411381da0b7a088c0ed0575041e0768d16820303b467f40ff81da0b8207dc0ed01f503e607690ec81cb03b40ff40d781da3972052c0ed0c910246076868e80fb123c105400b81da3adc16f40038016027c1b080028017262c00582108033194406b400b813e000c03e89310032272404889c112c6001c4e282d9014a082421d8f410015006607c807d1262083c072809f03de270c00c896281f301f4498809f138202944b180070412119c4e240e5938a119c4b140e181da346203ec0ed1ef6000a025c0ed1ef500c61cd87370e723db43b087c31ce20f12001c00500fa07644c580e11262354c01880030096270400389c5122a258c03089c9147a14644d880e5107d038603e898b1aa6000c02589c1000e271400281d90ca20c9a025c07d000a07644b18f0500962714002807d03b2354c01880b10005012e002807d03b2262c4b18d5300060244025408b88120002025c061139100c6018809f000e012c04889c0809724544b1807d011627240258a09055d035e00c80e0813f354c00140318062012e03e898a806326fc0188005009627ac52881c5133a14242c183971499012e4df8915133a07143288509077100c64df891501fe00c404f804b00fa00146fa8a5480970014539807d14aa27240258a71147a086c28080d7141d027e48a80ff006201f404f804b1316071408087391b7a0824052c3e31381027e07f83010ca2245403e809f014a166410d8c0907c6288c1ff82090ff203e47e98aef0636) (ReplayFast.packedGroup 6 0x185424d817c805f0154073817a802b124c0be4003802a030c0038003000a459c81686cb023a03341778b12805b01c401a40239e923d3c2958e0e802b000c81680cf0d96051c0b281a1019a186401182430c7a005458981ad052617a200ad1670007030c001802f0446001c00a8057042a00b202bcbbb005f0f8c001402d803a2c4a001c0150006030c02b802d005e2592016c00503da040433384030a020c0401680c9029e16440a88161097a1f5c71e402d800a07b40ac89cb0aa600b2001c00300ae030c00a806900be2732034ce3f0d2201ac36b809900d23c4478081c1150604a2035c5531e3901a636b809d1e21000e02b8691002a02bc0c181010216056c0dd80f3028e144c070863f0005015e02b805f813a017a02bc0810186277a01ac027095e0284035402f8f062582016c301073641f478a821903f1007607a815c8037154c0c6401581820f3c0808137000a005400d8055039600742bb802d006a00ac0d58c311df600bc0c381bd1c6e071c08c8122806b006c00a8101026e00140d58d94805b040409b8005002a006c00e81ab002a040409b80550aee36540a580691df633040c38035037a036c71b8177033e244c01680d8803700140808137002a006a00ec005020204dc00a813100aa35040e58bdb073606940f64015820a040400a801d1a82162c0b780550aee015c0708194820b0154070815e80af30bc6c880571c690076080800500aa00ac0608137022a40ac00e82c4802b04040a58137000a431400a83850b160552060c101026e030200ac05502be040403481370b0a03bc3ce80150dee064c60481051b263c2427c80da832736446038efe8007000c0ca81031dfd036e781916f186102be0c380ae808309ac36b80408147028c06d41058326022c0cb409f899613a2004c009020901c60048070806700cc04f413d827a027a094c009025107060048ac0800f001c04f409b8012026a0dec0091b11026600480988377002433f41b9844a027a032c00900c902c6058809e82db00240b641b7801243320dac561013d06ce0048ae4835f00240f341ad80122cf20d4cb2f013d069600486ae8347002458841a1a022027a0cec00921a5066600489ce80db01b404f41978012111a0cac0090399064e0048a04831f073c04f418d801245920c4c0090369061e00483ba83070024699417f9ea2027a0becde5013d05ee408809e80c700240314179947a027a0bacb9d013d05ce7e6809e82e33f5c04f416b80120e4a0b4c683013d059e340809e82cb19cc04f41638ce2027a0b0c0091311057e00483b482bb002417e415b8012078a0acc009131d055e004890c82a700244c94151801226320a7c00913210536004895a828f3fbc04f413b801224a209cc009144904de28c809e82231ba404f400d801a244a085c00916f902be00480ae804b042c805802481a3033c05f80d109220442037c00900dd04ce0458d68825f3e3458740898112027a095c2db013d0036006812b001226244d98df512c104ae00281ed0012027c00689bd131226cc0e28194801b027c0068123024f2aa40028a6f0602072c39d41238012027c4c48123000e08444b08019136904960f7809e824700140f689b912c2002403089888237027c33881a120e10206436809e80d70204087405f813e213c1e78f108013027c02f8c630012147202fc09f06a2017c035811b034d030e427809e80d7027c02f8c63218a139c08d8d8b077e030c5938f75205a35046ff8c351c7e3674287806a823b008c30282c48187027c22680c2822f045c04f411191d202ea02fc09f02363b5c1a8844d0d0a21b431f863d19d2044402f83df1be216d42768ffd066e03f438b405f813e1a1431f82f500be027c67486850c7a18fc226835102363b5c27685b501fa0cdc1624111813e046c6c58111215e0bdc7ba4111813e046c6c58b330d0a18fc2268351040a2c4a087cf9b095d0436492820f12cd04161c1838502d9040e2ab854b13a501c621480e71d2201c2080c689013d03fe04f8007095d0226003841d05f50216042808881f7051439b8f6d0cce1a642a48557006d03e602980a10e3a028405d40ed8a06022c1c340138ca2004a073c07114360eda041c2d90ece1cb40414089811202aa041cd011eb901be1c28dc100de014c05580e7024e020c3fe40e5820a1aca012c10d0005002604f8351001240f408886ee8013362c1a880050012006e0988d408013039408d8005004a0d44004811b000a03940128bdb001a072c00d839d1be204b200dc11b000a03940768025089a26dc58c800d03960ae43328bdb06a2077434b88090d7e187c16b801b04624342076c005023603940768351089a003407d837f025a03e40f640fb800a072c4db86650d9e0f841ed82b916320b5c1ca8ffb0d2d03e608d80e501da0d440068009000a072c5ed839d0ca211344db866505723dba076c11b01ca001401240e998a605cc60640e59b16027a06dc0410156043c8ba40d78b3e0292051c0a30155032600280c7803207b2061c351071d030629085751fdd02f624880708177014c02040818c22023c04087108003112400040b588960002001c543000502ae2a3800281431184001408f88c6000a043c1610005020e23280028103159c001407b82c6000a037c15d0005005e1e8801680130014004403381de))) (q (q (ReplayFast.packedGroup 6 0x2463980431d6e002c001801501ca007c01f80390175007e000800b0fd900560008165031e04947ba400b8012001400d8b6d04d63ecc0a080bb019e0392004c001000a006c001820b001201ac02f4009800205940b480050036000c10584e70122237c008800f0706002c0c78015009e068c0048211041e41fc3e6801d021e066435a8c171bc23d9c4358ca6803b04940004003800205940b484e7012200441c1800500362db40c780bf1e321bdc249848d0a16176423e805121b900060088a830002005409b8b350006007c25980f50039007e0018015000204dc00784e902e62cd402a84751ad5007600a800102561b6c09b800f09d2431402a80031be6001407e81ed022a2cd425982fb01aa061c12183e3012e0824018831c800700040028137094e0222000c001001e0422000c3cf003e01a4011800f002212bc10a80f1003a0004039825d0b5e002a000c023095e11a47ba801f000600bc01284e70001009601180031eea02f40088a83002a003c01284ed036a0ffc01681c1034606340cc810308bd00be05e80111506005400784d501ca1acc27680f7034e040c66e8e570316358200fc0050006003c00881790b2613ac1db801f150631ca011c011150600bc0018027076e005401181031cad00be002862c805b395c728852b1ba5008e0018027076e004454181c1020602747a7401f825e000c00784e9006a008a001c02d01760fd4008803700f6007c0178033000600e60508033000a00d40248015009e004401e85a1012205b41b78284806b11d407f8eda8067003c00884eb09da00940348475036a00f4048862506da177c052402f805a023c05d402d81a20164007802d0156009c0bc80a11f5d00b600880910706007c007808500f6021c1b4857302e204fc0b1802702f23ebc2e6800b0075007e0378010802b00445418057001e005427484eb1f1a011200ac13702b5003e008863f031e003c541815a801f18fc002818f00a605fc00a800f003601f4000401b95060042007c63f001e01ac85a8011031e3dd40788032801f18fc032814b001e063c0bf80ef0196142a00ac63f031e014c00f801b005e00b405e8014805f18fc013818f1ee900b631f806b1776003c0298011005e0ebc069820700ea050a00fc63f0c8e06a401a8106803718fc0b4802709c6014c0c7817f0022013c0128f75150602f40d1819902fa19343fa400f8c7e063c02984cd02fe191c00f800f016e0314601811f0002009c25b401180360014008816b0165004687580108037004400d80550071004600d80110fda006c01a813c8023006c0138055002212bc00d817900aa058c016804b02fe139c20a90c5022601cc0d7803b822e0972008c03b003605e40138055000a058c0ad804108d200b40bf8073218a046c7ba81a708ea3cdc03880a304ba0044052820904fe163c023807f0e7a127c0d140418036009c02a84ae80770ffc016c01b004e01540b18f75005900e609080fe804b00e407f4001876e040c7a78f430002314a00dc01b007615dc0c19099037606540af8f330a9600dc41280ba803700ec2bb815f00b6006c04990c5009a0654031401b8036010401d857702be0654012401b80b601040af805d032a3ccc01d85770206019c00d405d80d2001402e804e80cf00dc02681850121016e01d8577076e124402cca9901f2440a020c16902ca04bc31f84e9007615dc0af8059008204a40a48f4c8083038c798403b832a01044bd815f000a274c0f6803b004a016c08a804d076e018e0818f3280bb123c09a405b8ab603ec398402589c237cc79580591e66040c27c80251b4d0166248803f046e1c7201dc1690c7e0594275812f007501060af81370082163402c805a806304dc04e8629029e00c44b4405b826e04ac01dcf2b0db600ea02cc1371be6027c0dc4041826e015c2c481b1025e13c2015cf570105005e01585f312d60014020802b0b7a17c40038017149e01b4326862500ee0b5c0288e951041005e01585f1008217dc2fc85bd0d2201b4312807705ae0b9c032805100ce2084349832b078606dc03180170ec2066c39c80591c4e037405480ad200e1b1c79f831d014e1f9c6c34041829a00ae02080050d2200aa020c05d0b86016c2c883010ca219942de80990d260d0402087d70f1613fa020c4bb098601046da900b1e9d026618086651d061d144028349013213dc34c409980b616443288dcc80bb0c04328832300b902060458591004211e202ec05b00ba164418086510be619942de86910be202742e487b90f7e1f5c36184bb09860d1c3498081008201b47a74081872a04e4534809a80bb3c1402dc05b00ba056203bc48f07ea43bc1fc85e680bb016c2f9800702a5016e18086510cca02042df80990eb641ec3d7805b09ee3c5202dc0770cca17dc040907b1fa636f4106805d0b7e08d404c875b060219443d7839b1fc6067c02d80b88133194451340818602194419140778be617c403b8007185624d203bc9d721d624e2001d0a5000501ae127800280d3059c001406584ae000a028c24b00050116028800500ca0114209905300d206fc293802280d3062401b4065830231ca022c04520a6139407984750312067401180aa808b414c00284e51db60bec0c080ab037e008e02280e9016a008a02fc16500ed015e088812500c9011e02381ec806b) (ReplayFast.packedGroup 4 0x3e092800a800f001c005400d8002049a005c0050006002c00780010022003400281ed002600541048e8d124a258416c885d0ec62424070812c802b0f8c0054013801600440068005002600040f68ad100c22f6a009c00b000a07b4111817515a214046a180088023002c00281ed0e9225aa007c1ed0e9225ba006c001000a002c04a81ed15ae0532005c001000a02540f6800d02b2002c09d868b041e2e540a6400b80020034007800b000a02540f6814d002204b43f98fa310521d2c03c400d801a003c0058003000a07b4008812d032a09ca008c0e100150036000800d0016000c002809503da00440968385002600544ed8f0512dd005603087f90d163f4c086802a802724d449e8019124900460f68829021a0184009893c801f0004006800b0006001404a81ed001e004400a806112cd005600a895f07363c84025892c802b000403087f912c23f640108d34802325bc4ed804b1e0a24f2007c1ed02b211ac025813a801b000c00281ed13c625ac4eb801902a5002e002800b000600240f68119001a276c0ac80eb12cd003600481190265002e48e80031242055c00281ed00c22422004c0010019000e000817900aa1472000c01d000600040b2818f003600140078011095e13145c68fcf0e4a035a001c01b00020594002818f001e)) (q (ReplayFast.packedGroup 3 0x4c0018009001a004400581ed00320002009c0090026275402a8691001203b433d40138012275400489690026031c00540138012277a000c001154d00460008b4a801b00045a7400b8012003c0a7400983da00441808013010200042c8800b004e0024046800d00962902004c00102c2002400b8c57041e012c4974013800207b400883010016009c00389db02b206cc00b8c571e96306c52b820905ae201440682310e721d9c12e8c59078a052c08a8b9f038606440a280290ae204b2008c00712ce004400089608023022c00581ed002609fc058800b03da19440088fdf01be2592009c1ed1d0a2492008c02712dd) (ReplayFast.packedGroup 0 0x28007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28261 : (runProg 6 (evenMask 217) (s28261,get4 s28261 0) p28261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4999 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1713,Z6768,Z1713,Z1713⟩,⟨(R u117 Z2852 117),Z7364,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5425 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6924,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z7540,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z405 1),Z4727,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),Z5651,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z7062,Z2242,Z2242⟩,⟨Z3458,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z679,(R (R Z4823 u12 12) u76 76),Z679,Z679⟩,⟨(R u126 Z1533 126),Z6245,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7211,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z5235 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u100 100),(R (R Z6816 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7408,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z293,(R Z4332 u91 91),Z293,Z293⟩,⟨Z1116,(R (R Z5451 u91 91) u100 100),Z1116,Z1116⟩,⟨(R u104 Z2058 104),Z6950,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3257,Z7608,Z3257,Z3257⟩⟩,⟨⟨Z473,(R (R Z4750 u12 12) u76 76),Z473,Z473⟩,⟨Z1316,(R Z5680 u100 100),Z1316,Z1316⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7100,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3521,Z7772,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z6553 u28 28),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z7259,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4011 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z5276,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6863,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z7455,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4419,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5516,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z6994 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3337,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4785 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1358,(R Z5707 u100 100),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,Z7814,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4877 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R (R Z6666 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2630,Z7294,Z2630,Z2630⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4044 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5358 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1905 117),Z6894,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7506,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4587,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z5588 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2164,Z7037,Z2164,Z2164⟩,⟨Z3388,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R (R Z4803 u12 12) u76 76) u91 91),Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),Z5962,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,(R (R Z7170 u52 52) u116 116),Z2431,Z2431⟩,Z3615⟩,⟨⟨(R Z806 u76 76),(R (R Z4901 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1658 u128 128),Z6745,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u117 Z2758 117),(R (R Z7318 u52 52) u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨Z1726,Z6773,Z1726,Z1726⟩,⟨Z2856,Z7373,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5433 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z6930 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7554,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5656 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2247 43),Z7070,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3472,(R Z7745 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z4828 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 Z1541 126),(R (R Z6286 u52 52) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2489 104),Z7232,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3992 u12 12) u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z5247 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1766,Z6832,Z1766,Z1766⟩,⟨(R u57 Z2940 57),Z7427,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R Z4359 u91 91),Z297,Z297⟩,⟨(R Z1126 u118 118),(R Z5472 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 Z2071 104),Z6964,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7615,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4771 u12 12) u76 76),Z485,Z485⟩,⟨Z1322,(R Z5685 u100 100),Z1322,Z1322⟩,⟨Z2308,(R Z7108 u28 28),Z2308,Z2308⟩,⟨Z3531,Z7779,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,(R (R Z6593 u52 52) u116 116),Z1583,Z1583⟩,⟨Z2560,Z7265,Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4020 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z5297,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,Z6871,Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u125 125),Z7468,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4467,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5522 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z7001,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7660,Z3352,Z3352⟩⟩,⟨⟨Z611,(R (R Z4789 u12 12) u76 76),Z611,Z611⟩,⟨(R Z1364 u28 28),Z5772,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R (R Z7143 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3579,(R (R Z7821 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4882 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1633,Z6714,Z1633,Z1633⟩,⟨(R Z2637 u52 52),Z7298,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,⟨(R Z1046 u53 53),Z5375,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z7514,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4644,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1217,(R Z5595 u100 100),Z1217,Z1217⟩,⟨(R Z2183 u110 110),Z7046,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3425,Z7706,Z3425,Z3425⟩⟩,⟨⟨Z649,(R (R (R Z4808 u12 12) u76 76) u91 91),Z649,Z649⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨Z2443,(R Z7178 u28 28),Z2443,Z2443⟩,Z3620⟩,⟨⟨(R Z810 u76 76),(R Z4940 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1669 1),Z6753,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7326,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5208 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z6787,Z1746,Z1746⟩,⟨(R u117 Z2865 117),Z7385,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z268,(R Z4266 u100 100),Z268,Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5441 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6937,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3211,Z7572,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4740 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5661 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z7075,Z2254,Z2254⟩,⟨Z3498,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4833 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1546 126),(R Z6362 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z7248 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3998 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5252 u100 100),Z917,Z917⟩,⟨Z1771,(R Z6841 u28 28),Z1771,Z1771⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4371,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5486 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6975,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3319,(R (R Z7621 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4776 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1331,(R Z5691 u100 100),Z1331,Z1331⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7118 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R (R Z7792 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4860 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,Z6614,Z1595,Z1595⟩,⟨(R (R Z2586 u52 52) u54 54),Z7274,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4027 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z5332,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R (R Z6879 u52 52) u116 116),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7477 u52 52) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4516,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5530 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R (R Z7671 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z623,(R (R Z4794 u12 12) u76 76),Z623,Z623⟩,⟨(R u84 Z1438 84),Z5817,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2406 43),(R (R Z7150 u52 52) u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3594,(R (R Z7832 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z787,(R (R Z4887 u12 12) u76 76),Z787,Z787⟩,⟨Z1640,Z6725,Z1640,Z1640⟩,⟨Z2657,Z7303,Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4071,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u117 Z1053 117),Z5391,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6911,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),(R Z7525 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4663,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5609,Z1222,Z1222⟩,⟨(R u43 Z2194 43),Z7054,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3443,Z7714,Z3443,Z3443⟩⟩,⟨⟨Z653,(R (R Z4813 u12 12) u76 76),Z653,Z653⟩,⟨Z1485,Z6074,Z1485,Z1485⟩,⟨Z2451,Z7184,Z2451,Z2451⟩,Z3661⟩,⟨⟨(R u1 Z823 1),(R Z4979 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z7336,Z2825,Z2825⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3976 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R Z5221 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z6807,Z1758,Z1758⟩,⟨Z2876,Z7403,Z2876,Z2876⟩⟩,⟨⟨Z287,Z4308,Z287,Z287⟩,⟨Z1107,(R (R Z5446 u91 91) u100 100),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z6942,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4745 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5666 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,Z7083,Z2280,Z2280⟩,⟨Z3505,(R Z7763 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1557,Z6509,Z1557,Z1557⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7253 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5257 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u43 Z1782 43),(R (R Z6854 u52 52) u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u121 Z2952 121),(R Z7447 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4399,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5508 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6983,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3326,Z7637,Z3326,Z3326⟩⟩,⟨⟨Z493,(R (R Z4781 u12 12) u76 76),Z493,Z493⟩,⟨Z1339,(R Z5696 u100 100),Z1339,Z1339⟩,⟨Z2332,(R (R Z7126 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3564,(R (R Z7801 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4865 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,(R (R Z6645 u52 52) u116 116),Z1603,Z1603⟩,⟨(R Z2611 u118 118),Z7287,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4038 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5353 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u53 53),Z6885,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7488 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4560,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z5576,Z1197,Z1197⟩,⟨(R Z2157 u46 46),(R (R Z7025 u52 52) u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3382,(R (R Z7676 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z631,(R (R (R Z4799 u12 12) u76 76) u91 91),Z631,Z631⟩,⟨Z1461,Z5835,Z1461,Z1461⟩,⟨(R u43 Z2418 43),(R (R Z7156 u52 52) u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3610,(R (R Z7852 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z799,(R (R Z4892 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1654 u128 128),Z6733,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2662 u116 116),(R Z7310 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,⟨(R u117 Z1064 117),Z5406,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6920,Z1957,Z1957⟩,⟨(R (R Z3092 u52 52) u64 64),Z7532,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4672,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5641,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2207 43),(R Z7058 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3451,(R (R Z7728 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4818 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),Z6146,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2461,(R Z7192 u28 28),Z2461,Z2461⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z4994 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2843,Z7347,Z2843,Z2843⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5000 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,(R Z6769 u28 28),Z1718,Z1718⟩,⟨(R u117 Z2853 117),Z7366,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5426 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7546,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5652,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2243 43),Z7064,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z683,(R (R Z4824 u12 12) u76 76),Z683,Z683⟩,⟨(R u126 Z1535 126),Z6266,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7220,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3988 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5239,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,Z6818,Z1763,Z1763⟩,⟨(R u104 Z2914 104),Z7417,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z294,(R Z4339 u91 91),Z294,Z294⟩,⟨Z1119,(R (R Z5452 u91 91) u100 100),Z1119,Z1119⟩,⟨(R u104 Z2059 104),Z6953,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7610 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4768 u12 12) u76 76),Z476,Z476⟩,⟨Z1317,(R Z5681 u100 100),Z1317,Z1317⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7101,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3522,(R (R Z7774 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R Z6554 u28 28),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z7261,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),Z5290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6865,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),(R (R Z7459 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4422 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5518,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6995 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3339,Z7654,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4786 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1360,Z5762,Z1360,Z1360⟩,⟨(R (R Z2344 u110 110) u125 125),Z7138,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3572,(R (R Z7815 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z758,(R (R Z4878 u12 12) u76 76),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6694 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7295,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4046 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5360 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1911 117),Z6895,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3022 57),Z7508,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4588,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),(R Z5590 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2166,Z7038,Z2166,Z2166⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨Z644,(R (R (R Z4805 u12 12) u76 76) u91 91),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2435,(R (R Z7172 u52 52) u116 116),Z2435,Z2435⟩,Z3616⟩,⟨⟨(R Z807 u76 76),(R (R Z4902 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1659,(R (R Z6746 u52 52) u116 116),Z1659,Z1659⟩,⟨(R u117 Z2761 117),Z7320,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R Z5196 u100 100),Z873,Z873⟩,⟨Z1729,Z6775,Z1729,Z1729⟩,⟨Z2860,(R (R Z7375 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z247,(R Z4255 u91 91),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5435 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6932,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7555 u52 52) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4737 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5657 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2248 43),(R Z7072 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3473,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z690,(R (R Z4830 u12 12) u76 76),Z690,Z690⟩,⟨(R u126 Z1542 126),Z6325,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2498 104),Z7241,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R (R Z3994 u12 12) u76 76),Z35,Z35⟩,⟨Z909,(R Z5248 u100 100),Z909,Z909⟩,⟨(R u43 Z1767 43),Z6833,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u57 Z2941 57),Z7428,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R Z4363 u91 91),Z298,Z298⟩,⟨(R Z1127 u118 118),(R Z5481 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2072 104),Z6965,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3263 u125 125),(R (R Z7616 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z486,(R (R (R Z4772 u12 12) u76 76) u100 100),Z486,Z486⟩,⟨Z1325,(R Z5686 u100 100),Z1325,Z1325⟩,⟨Z2310,Z7109,Z2310,Z2310⟩,⟨Z3533,(R (R Z7780 u52 52) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4849 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,(R (R Z6594 u52 52) u116 116),Z1588,Z1588⟩,⟨(R (R Z2581 u52 52) u54 54),Z7268,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),Z5305,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,(R (R Z6872 u52 52) u116 116),Z1827,Z1827⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7471,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4476 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5524 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z7002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z7663,Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R Z4791 u12 12) u76 76),Z615,Z615⟩,⟨(R u84 Z1431 84),Z5774,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u43 Z2402 43),Z7145,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3589,Z7827,Z3589,Z3589⟩⟩,⟨⟨Z782,(R (R Z4883 u12 12) u76 76),Z782,Z782⟩,⟨Z1634,Z6715,Z1634,Z1634⟩,⟨Z2651,Z7299,Z2651,Z2651⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4060,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1047 u53 53),Z5376,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z6902,Z1931,Z1931⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7516,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4648,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5596 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2185 u110 110),Z7047,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3427,Z7708,Z3427,Z3427⟩⟩,⟨⟨Z650,(R (R (R Z4810 u12 12) u76 76) u91 91),Z650,Z650⟩,⟨Z1478,Z6014,Z1478,Z1478⟩,⟨(R Z2448 u107 107),Z7179,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3649⟩,⟨⟨Z811,Z4944,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6755,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7332,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3973 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5209 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R (R Z6791 u52 52) u116 116),Z1755,Z1755⟩,⟨(R u117 Z2866 117),(R (R Z7386 u52 52) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z269,Z4283,Z269,Z269⟩,⟨Z1103,(R Z5442 u91 91),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6938,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3231,Z7582,Z3231,Z3231⟩⟩,⟨⟨Z436,(R (R Z4741 u12 12) u76 76),Z436,Z436⟩,⟨(R Z1282 u91 91),(R Z5662 u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2256,Z7076,Z2256,Z2256⟩,⟨Z3500,(R Z7755 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4835 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1547,Z6386,Z1547,Z1547⟩,⟨(R u57 Z2515 57),(R Z7249 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3999 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R Z5253 u100 100),Z928,Z928⟩,⟨(R u43 Z1773 43),(R Z6842 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7441,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4374 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5498 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6976,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3320,Z7627,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4777 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1336,(R Z5692 u100 100),Z1336,Z1336⟩,⟨(R (R Z2319 u46 46) u61 61),Z7119,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7794 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4861 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u91 91),(R (R Z6621 u52 52) u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2596,Z7275,Z2596,Z2596⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4028 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z5340 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,(R (R Z6881 u52 52) u116 116),Z1873,Z1873⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7478,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4547,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5531 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u107 107),Z7016,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z7672,Z3373,Z3373⟩⟩,⟨⟨Z625,(R (R Z4796 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1443 u76 76) u91 91),Z5821,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u43 Z2407 43),Z7152,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3595,(R (R Z7838 u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z788,(R (R Z4888 u12 12) u76 76),Z788,Z788⟩,⟨Z1643,(R (R Z6729 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2658,(R (R Z7305 u52 52) u116 116),Z2658,Z2658⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4084,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u117 Z1056 117),Z5394,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6915 u52 52) u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7527 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4666,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1223,Z5616,Z1223,Z1223⟩,⟨(R u43 Z2196 43),Z7055,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3445,(R (R Z7716 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z654,(R (R (R Z4814 u12 12) u76 76) u100 100),Z654,Z654⟩,⟨Z1487,(R (R Z6094 u52 52) u116 116),Z1487,Z1487⟩,⟨(R Z2452 u107 107),(R (R Z7186 u52 52) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3666⟩,⟨⟨(R u1 Z830 1),Z4989,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),Z6760,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,Z7337,Z2830,Z2830⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3982 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5222,Z897,Z897⟩,⟨(R Z1759 u100 100),Z6811,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2878,Z7404,Z2878,Z2878⟩⟩,⟨⟨Z288,Z4311,Z288,Z288⟩,⟨Z1108,(R (R Z5447 u91 91) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6943,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7599,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4746 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5667 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7084,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3506,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R (R Z4839 u12 12) u76 76) u100 100),Z705,Z705⟩,⟨Z1560,(R Z6542 u28 28),Z1560,Z1560⟩,⟨(R u121 Z2541 121),(R Z7254 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4006 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5269,Z943,Z943⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,⟨(R u121 Z2953 121),(R Z7449 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4411,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5509 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6986,Z2083,Z2083⟩,⟨Z3331,Z7639,Z3331,Z3331⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4782 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1340,(R Z5699 u100 100),Z1340,Z1340⟩,⟨Z2334,(R Z7130 u28 28),Z2334,Z2334⟩,⟨Z3566,(R (R Z7806 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4866 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u91 91),(R (R Z6646 u52 52) u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7288 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4039 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5355 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,⟨Z3018,Z7494,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1198,Z5580,Z1198,Z1198⟩,⟨(R Z2159 u46 46),(R (R Z7032 u52 52) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3384,(R (R Z7683 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z632,(R (R (R Z4800 u12 12) u76 76) u91 91),Z632,Z632⟩,⟨Z1464,Z5842,Z1464,Z1464⟩,⟨Z2425,(R (R Z7161 u52 52) u116 116),Z2425,Z2425⟩,Z3611⟩,⟨⟨Z800,(R (R Z4893 u12 12) u76 76),Z800,Z800⟩,⟨(R Z1655 u128 128),Z6741,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2663 u116 116),Z7313,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z5410,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1963 104),Z6921,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7533,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4687,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5642,Z1228,Z1228⟩,⟨(R u43 Z2209 43),Z7059,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3452,(R Z7734 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4819 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z6202,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7196,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z4995 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6765,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2848 u53 53),Z7349,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5001 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z6770,Z1723,Z1723⟩,⟨(R u117 Z2854 117),Z7370,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4227,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5429 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7548,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4734 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5653 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2244 43),(R (R Z7066 u52 52) u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3470,(R Z7742 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z684,(R (R Z4825 u12 12) u76 76),Z684,Z684⟩,⟨(R u126 Z1536 126),Z6269,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2485 104),Z7221,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5244,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),Z6822,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7420,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z295,(R Z4340 u91 91),Z295,Z295⟩,⟨(R Z1124 u118 118),(R (R Z5453 u91 91) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 Z2064 104),Z6955,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7612,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4769 u12 12) u76 76) u91 91),Z483,Z483⟩,⟨Z1319,(R Z5682 u100 100),Z1319,Z1319⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7105 u52 52) u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3524,Z7776,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,Z6577,Z1581,Z1581⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7262,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4018 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z5291,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u107 107),Z6866,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),Z7464,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4431,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6997 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3341,Z7657,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R (R Z4787 u12 12) u76 76) u100 100),Z599,Z599⟩,⟨Z1361,Z5763,Z1361,Z1361⟩,⟨(R (R Z2345 u110 110) u125 125),Z7139,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7817 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z774,(R (R Z4880 u12 12) u76 76),Z774,Z774⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6702 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7296,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4047 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5361 u100 100),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6897,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3029 57),(R (R Z7510 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4624,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5592 u100 100),Z1210,Z1210⟩,⟨Z2171,Z7041,Z2171,Z2171⟩,⟨Z3415,(R (R Z7703 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z646,(R (R (R Z4806 u12 12) u76 76) u91 91),Z646,Z646⟩,⟨(R Z1473 u61 61),Z6002,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2437,Z7173,Z2437,Z2437⟩,Z3618⟩,⟨⟨Z808,(R (R Z4903 u12 12) u76 76),Z808,Z808⟩,⟨(R u1 Z1666 1),Z6748,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),(R Z7322 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,Z5198,Z881,Z881⟩,⟨Z1743,(R (R Z6777 u52 52) u116 116),Z1743,Z1743⟩,⟨(R u117 Z2862 117),Z7377,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z264,Z4259,Z264,Z264⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5437 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6934,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3206 126),(R (R Z7562 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4738 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5658 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2250 43),Z7073,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3489,(R Z7748 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z692,(R (R Z4831 u12 12) u76 76),Z692,Z692⟩,⟨(R u126 Z1544 126),Z6326,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7242,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3995 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5250 u100 100),Z910,Z910⟩,⟨Z1768,(R (R Z6837 u52 52) u116 116),Z1768,Z1768⟩,⟨(R u57 Z2945 57),Z7431,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4364 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R Z5482 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u104 Z2076 104),(R (R Z6969 u52 52) u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4773 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1326,(R Z5687 u100 100),Z1326,Z1326⟩,⟨Z2313,Z7111,Z2313,Z2313⟩,⟨Z3534,(R (R Z7785 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4857 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,Z6601,Z1589,Z1589⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7270 u52 52) u116 116),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4023 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z5319 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1833,Z6873,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7472 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4492 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5526 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z7003,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7665 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z620,(R (R Z4792 u12 12) u76 76),Z620,Z620⟩,⟨Z1433,Z5777,Z1433,Z1433⟩,⟨Z2403,Z7146,Z2403,Z2403⟩,⟨Z3591,(R (R Z7828 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4884 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,Z6716,Z1637,Z1637⟩,⟨Z2652,Z7300,Z2652,Z2652⟩,Z3828⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4064 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1049 u53 53),Z5380,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6907 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7518,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4652,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5597 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2187 u110 110),Z7050,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3428,(R (R Z7710 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z651,(R (R (R Z4811 u12 12) u76 76) u91 91),Z651,Z651⟩,⟨Z1479,Z6041,Z1479,Z1479⟩,⟨(R Z2449 u107 107),Z7181,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3653⟩,⟨⟨(R u1 Z814 1),(R (R Z4954 u91 91) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7333 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R Z5210 u91 91) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6800,Z1756,Z1756⟩,⟨Z2868,Z7387,Z2868,Z2868⟩⟩,⟨⟨Z270,Z4288,Z270,Z270⟩,⟨Z1104,(R (R Z5443 u91 91) u100 100),Z1104,Z1104⟩,⟨(R u71 Z2016 71),Z6939,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7591 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4743 u12 12) u76 76),Z440,Z440⟩,⟨Z1288,(R Z5664 u100 100),Z1288,Z1288⟩,⟨Z2259,Z7078,Z2259,Z2259⟩,⟨Z3501,(R Z7756 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4836 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1553,Z6425,Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z7250 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z5255 u100 100),Z932,Z932⟩,⟨(R u43 Z1776 43),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u121 Z2949 121),(R Z7444 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4375 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5501 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2080 104),Z6978,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3321,(R (R Z7628 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z491,(R (R Z4778 u12 12) u76 76),Z491,Z491⟩,⟨Z1337,(R Z5693 u100 100),Z1337,Z1337⟩,⟨(R (R Z2320 u46 46) u61 61),Z7121,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7796 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4862 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u91 91),(R (R Z6622 u52 52) u116 116),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7276 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3783⟩⟩,⟨⟨⟨Z87,(R (R Z4030 u12 12) u76 76),Z87,Z87⟩,⟨(R u84 Z1010 84),Z5344,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,(R (R Z6883 u52 52) u116 116),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7484 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4548,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5543,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7018,Z2136,Z2136⟩,⟨Z3375,Z7674,Z3375,Z3375⟩⟩,⟨⟨Z628,(R (R Z4797 u12 12) u76 76),Z628,Z628⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R u43 Z2412 43),Z7154,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3596,(R (R Z7849 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z794,(R (R Z4889 u12 12) u76 76),Z794,Z794⟩,⟨Z1646,Z6731,Z1646,Z1646⟩,⟨(R Z2660 u116 116),Z7308,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4091,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u117 Z1058 117),Z5395,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1951 104),Z6918,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3055 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4667,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1225 84),Z5626,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2198 43),Z7056,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3446,Z7719,Z3446,Z3446⟩⟩,⟨⟨Z657,(R (R Z4815 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1495 u125 125),Z6122,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2453 u107 107),Z7190,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3668⟩,⟨⟨(R u65 Z840 65),(R Z4991 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6761,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2831,(R (R Z7341 u52 52) u116 116),Z2831,Z2831⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3983 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,(R Z5223 u100 100),Z899,Z899⟩,⟨(R Z1760 u100 100),Z6812,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7405,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,(R Z4315 u91 91),Z289,Z289⟩,⟨Z1110,(R (R Z5448 u91 91) u100 100),Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R (R Z6944 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3255,(R (R Z7603 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4748 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5669 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7086,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3517,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,(R Z6545 u28 28),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4008 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z5271,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6857,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),(R Z7450 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4415,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5511,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6988,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3333,(R (R Z7641 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4783 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1353,(R Z5700 u100 100),Z1353,Z1353⟩,⟨Z2336,(R Z7131 u28 28),Z2336,Z2336⟩,⟨Z3568,Z7812,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4867 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u91 91),Z6662,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2613,(R (R Z7290 u52 52) u116 116),Z2613,Z2613⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5356 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1900 117),(R Z6891 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3019 57),Z7495,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,Z5586,Z1202,Z1202⟩,⟨(R Z2161 u46 46),(R (R Z7034 u52 52) u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,(R Z7691 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z635,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),Z5855,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,Z7162,Z2429,Z2429⟩,Z3613⟩,⟨⟨Z804,(R (R Z4896 u12 12) u76 76),Z804,Z804⟩,⟨(R Z1656 u128 128),Z6742,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2664 u116 116),Z7314,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5419 u91 91) u100 100),Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6922 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7535,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5645,Z1232,Z1232⟩,⟨(R u43 Z2210 43),Z7060,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3454,(R Z7735 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4820 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z6206,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7200 u52 52) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),(R Z4996 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6766,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2849 u53 53),(R Z7355 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5013,Z859,Z859⟩,⟨Z1724,Z6772,Z1724,Z1724⟩,⟨(R u117 Z2855 117),Z7371,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5431 u91 91) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6928,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R (R Z7550 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4735 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5655 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2245 43),Z7068,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3471,(R Z7744 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z686,(R (R (R Z4826 u12 12) u76 76) u100 100),Z686,Z686⟩,⟨(R u126 Z1539 126),Z6270,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2487,(R (R Z7225 u52 52) u116 116),Z2487,Z2487⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3991 u12 12) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5246,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R (R Z7421 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R Z4347 u91 91),Z296,Z296⟩,⟨(R Z1125 u118 118),(R Z5468 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2070 104),(R (R Z6957 u52 52) u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7614,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4770 u12 12) u76 76),Z484,Z484⟩,⟨Z1320,(R Z5684 u100 100),Z1320,Z1320⟩,⟨Z2295,Z7107,Z2295,Z2295⟩,⟨Z3527,Z7778,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,Z6578,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7263 u52 52) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4019 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z5296,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1820,(R (R Z6867 u52 52) u116 116),Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R (R Z7466 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4443,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5521 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R (R Z7658 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z609,(R (R Z4788 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1363 u28 28),Z5766,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7142,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3575,Z7819,Z3575,Z3575⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4881 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6713,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z7297 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4048 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1024,Z5374,Z1024,Z1024⟩,⟨Z1919,(R (R Z6899 u52 52) u116 116),Z1919,Z1919⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7513,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4643,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z5593 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,Z7044,Z2177,Z2177⟩,⟨Z3422,Z7705,Z3422,Z3422⟩⟩,⟨⟨Z647,(R (R (R Z4807 u12 12) u76 76) u91 91),Z647,Z647⟩,⟨Z1475,Z6005,Z1475,Z1475⟩,⟨Z2441,Z7176,Z2441,Z2441⟩,Z3619⟩,⟨⟨(R Z809 u76 76),(R Z4925 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1668 1),Z6749,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7325,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3895 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z5200,Z882,Z882⟩,⟨Z1744,Z6786,Z1744,Z1744⟩,⟨(R u117 Z2863 117),(R (R Z7381 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z267,Z4263,Z267,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5438 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6936 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7571,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5660 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z7074,Z2253,Z2253⟩,⟨Z3491,(R Z7751 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z695,(R (R Z4832 u12 12) u76 76),Z695,Z695⟩,⟨(R u126 Z1545 126),(R (R Z6341 u52 52) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z7244,Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3996 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z5251 u100 100),Z915,Z915⟩,⟨(R u43 Z1770 43),(R Z6839 u28 28),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u57 Z2946 57),Z7437,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4367 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5485 u91 91),Z1129,Z1129⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6971,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3318,Z7620,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4774 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,(R Z5688 u100 100),Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z7112,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z7791,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4858 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,Z6602,Z1594,Z1594⟩,⟨(R Z2585 u54 54),Z7272,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4024 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z5321 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6878,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7476,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4510 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5527 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z7007 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7667,Z3357,Z3357⟩⟩,⟨⟨Z621,(R (R Z4793 u12 12) u76 76),Z621,Z621⟩,⟨(R u84 Z1435 84),Z5782,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z7149,Z2404,Z2404⟩,⟨Z3593,(R (R Z7830 u52 52) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4886 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1638,Z6724,Z1638,Z1638⟩,⟨Z2656,Z7301,Z2656,Z2656⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4067,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,Z5381,Z1051,Z1051⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6910,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7520 u52 52) u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4654,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),Z5600,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2188 u110 110),(R (R Z7051 u52 52) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3441,Z7712,Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R (R Z4812 u12 12) u76 76) u91 91),Z652,Z652⟩,⟨Z1481,Z6054,Z1481,Z1481⟩,⟨(R Z2450 u107 107),Z7182,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3658⟩,⟨⟨(R u1 Z817 1),(R Z4967 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6757,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7334,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R Z5214 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R (R Z6804 u52 52) u116 116),Z1757,Z1757⟩,⟨Z2869,(R (R Z7393 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z272,Z4307,Z272,Z272⟩,⟨Z1105,(R (R Z5444 u91 91) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6940,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7593 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4744 u12 12) u76 76),Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5665 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2268 u12 12),(R (R Z7080 u52 52) u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3503,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4837 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1554,Z6469,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z7251 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5256 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1777,Z6850,Z1777,Z1777⟩,⟨(R u121 Z2951 121),(R Z7446 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5502 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6980 u52 52) u116 116),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3325,(R (R Z7630 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4779 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,(R Z5695 u100 100),Z1338,Z1338⟩,⟨(R Z2321 u61 61),Z7122,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,Z7797,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4863 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u91 91),Z6638,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7281 u52 52) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R (R Z4031 u12 12) u76 76),Z88,Z88⟩,⟨(R u84 Z1013 84),(R Z5352 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7486 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4559,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,Z5550,Z1182,Z1182⟩,⟨Z2151,(R (R Z7020 u52 52) u116 116),Z2151,Z2151⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩,⟨⟨Z629,(R (R Z4798 u12 12) u76 76),Z629,Z629⟩,⟨Z1459,Z5827,Z1459,Z1459⟩,⟨(R u43 Z2413 43),Z7155,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3608,(R (R Z7851 u52 52) u116 116),Z3608,Z3608⟩⟩,⟨⟨Z798,(R (R Z4891 u12 12) u76 76),Z798,Z798⟩,⟨Z1649,Z6732,Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z7309,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4095,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u117 Z1062 117),Z5401,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z1954 104),Z6919,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7531,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z387,Z4671,Z387,Z387⟩,⟨(R u84 Z1226 84),Z5630,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2202 43),Z7057,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3447,(R (R Z7721 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z663,(R (R Z4816 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1496 u125 125),Z6138,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,Z7191,Z2454,Z2454⟩,Z3672⟩,⟨⟨(R u65 Z843 65),(R Z4992 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z6762 u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2842,(R Z7343 u28 28),Z2842,Z2842⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3984 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5234,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u100 100),Z6815,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7407,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4319 u91 91),Z292,Z292⟩,⟨Z1114,(R (R Z5449 u91 91) u100 100),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6948,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3256,Z7605,Z3256,Z3256⟩⟩,⟨⟨Z472,(R (R Z4749 u12 12) u76 76),Z472,Z472⟩,⟨Z1315,(R Z5670 u100 100),Z1315,Z1315⟩,⟨(R (R Z2291 u76 76) u107 107),Z7095,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3519,Z7770,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1568,(R Z6546 u28 28),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7258,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z5275,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1814 u100 100),(R (R Z6861 u52 52) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2956 121),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4416,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5515,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z6990 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z7646 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4784 u12 12) u76 76) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1355,(R Z5705 u100 100),Z1355,Z1355⟩,⟨Z2339,(R Z7133 u28 28),Z2339,Z2339⟩,⟨Z3569,(R (R Z7813 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4876 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R Z6665 u52 52) u116 116),Z1606,Z1606⟩,⟨Z2626,Z7293,Z2626,Z2626⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4043 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5357 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1903 117),Z6892,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3020 57),Z7497,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R Z5587 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2162 u46 46),(R (R Z7036 u52 52) u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3386,(R Z7693 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z638,(R (R (R Z4802 u12 12) u76 76) u91 91),Z638,Z638⟩,⟨(R (R Z1470 u30 30) u61 61),Z5958,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2430,(R (R Z7168 u52 52) u116 116),Z2430,Z2430⟩,Z3614⟩,⟨⟨(R Z805 u76 76),(R (R Z4897 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1657 u128 128),Z6744,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 Z2757 117),Z7316,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5421 u91 91),Z1076,Z1076⟩,⟨Z1977,Z6923,Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7537 u52 52) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4704,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5646,Z1235,Z1235⟩,⟨(R u43 Z2215 43),Z7061,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3456,(R Z7738 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4821 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z6210,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7209,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R Z4997 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,⟨(R Z2851 u53 53),(R Z7356 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28261 ok28261)
