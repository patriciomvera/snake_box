import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26206 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412490002516081475612) (lf 155653) (lf 155653)) (node (lf 12349390984) (lf 1026922976333267002) (lf 12349390984) (lf 12349390984)) (node (lf 7449747535) (lf 828750301493461000) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 7453250305681208459296) (lf 3195139) (lf 3195139))) (node (node (lf 81000834017446539126980612) (lf 131951865233436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 126459138834496) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (node (lf 3342697) (lf 7969786166841337839658) (lf 3342697) (lf 3342697))) (node (node (lf 7748434236364146507923) (lf 1117019162968784940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32438948806682) (lf 15436775508) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876194) (lf 6272568606372032331796) (lf 1876194) (lf 1876194)) (lf 1080962874132037639)) (node (node (lf 88521223397517) (lf 9372062981116543303732) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027628456416746422278) (lf 136355146301546) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129386946608) (lf 972859988789985302) (lf 62129386946608) (lf 62129386946608)) (lf 14228185172))) (node (node (node (lf 1335435) (lf 6863008536317934354460) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1026922976333447226) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 6272640657369000624136) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 8191246169420499304480) (lf 3260687) (lf 3260687))) (node (node (lf 253963) (lf 8633886968994110799916) (lf 253963) (lf 253963)) (node (lf 3691405347) (lf 13422477384) (lf 3691405347) (lf 3691405347)) (node (lf 16644776148) (lf 5903651734897633214476) (lf 16644776148) (lf 16644776148)) (node (lf 918820095219302428) (lf 7674755358550294872112) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 954862087519248530) (lf 12080119860) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96114251527134608588390430) (lf 9150666041026793046100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1621361843598295112) (lf 7305631310497920057364) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 1144014370239397942)) (node (node (lf 6375858207) (lf 1026920777310011446) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 1144050660230021240) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859795) (lf 7453340372176197894166) (lf 1859795) (lf 1859795)) (lf 14630469643))) (node (node (node (lf 1220741) (lf 981870486714056732) (lf 1220741) (lf 1220741)) (node (lf 26391299309604) (lf 1117019163908309050) (lf 26391299309604) (lf 26391299309604)) (node (lf 132505178546321) (lf 891813890416492552) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260711) (lf 891806189405683748) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 900814488306450476) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 1117019164847833160) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410617757850) (lf 7969714092754625363980) (lf 120410617757850) (lf 120410617757850)) (node (lf 94567328645164) (lf 1071967774337515594) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 5972877321) (lf 8412670159695316156468) (lf 5972877321) (lf 5972877321)) (node (lf 1630403) (lf 1144042956669141078) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999)) (lf 1144016568389681163)) (node (node (lf 11476983971) (lf 9371900852629469298742) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 7305577260705321746440) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781943) (lf 8781623039076013375510) (lf 16577781943) (lf 16577781943)) (lf 15704612970))) (node (node (node (lf 1138699) (lf 981870486714236956) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 119852807929920) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 8191246156226359771144) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162439) (lf 972888576092618788) (lf 3162439) (lf 3162439))) (node (node (lf 11879587985) (lf 1035944474071171116) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 119860458373196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779)) (node (lf 900818886352863239) (lf 972881980096708670) (lf 900818886352863239) (lf 900818886352863239))) (node (node (lf 120409073868947) (lf 8855419039062914973748) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369609417) (lf 1144040763820064858) (lf 15369609417) (lf 15369609417)) (node (lf 140203773485263) (lf 7010456384819777716246) (lf 140203773485263) (lf 140203773485263)) (lf 981894678989979720)) (node (node (lf 10846928735012479320070) (lf 136351656640566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058123378647646346) (lf 8191029983444245594120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826908110910) (lf 909828290133966874) (lf 69826908110910) (lf 69826908110910)) (lf 131956831510640)))) (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 900822185827434554) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 7674566185375712411656) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))) (node (node (lf 112710479126669) (lf 8634103132980131954716) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 136354877866048) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 7305577262904345001996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 855777394668585002) (lf 3252619) (lf 3252619))) (node (node (lf 5704491029) (lf 7379517383576880857140) (lf 5704491029) (lf 5704491029)) (node (lf 104466155454634) (lf 139652204838996) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941383) (lf 7969669061156398088212) (lf 135805726941383) (lf 135805726941383)) (lf 1144013269854748683)) (node (node (lf 87971467575444) (lf 8043618185729653817398) (lf 87971467575444) (lf 87971467575444)) (node (lf 127007486189767) (lf 139654620758136) (lf 127007486189767) (lf 127007486189767)) (node (lf 16174948529) (lf 7453250300183650320406) (lf 16174948529) (lf 16174948529)) (lf 1117009264881107028))) (node (node (node (lf 1597603) (lf 8412535038512355262492) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 8634058113476532584506) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 8191102041038283653128) (lf 62127843434573) (lf 62127843434573)) (node (lf 3277079) (lf 8191264183819008819232) (lf 3277079) (lf 3277079))) (node (node (lf 81605370723245044590002182) (lf 7379517379178834346028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 119860189937736) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 828747003226963980) (lf 1794139) (lf 1794139)) (node (lf 10470088732) (lf 909831590682116158) (lf 10470088732) (lf 10470088732))) (node (node (lf 3691175955) (lf 1080962874132135988) (lf 3691175955) (lf 3691175955)) (node (lf 140200551866543) (lf 1117012562409111638) (lf 140200551866543) (lf 140200551866543)) (node (lf 60480320979018) (lf 828753600833699860) (lf 60480320979018) (lf 60480320979018)) (lf 102260353220619)) (node (node (lf 4362346525) (lf 900819986804178998) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 5682227753418909384712) (lf 14027399367) (lf 14027399367)) (node (lf 2023543) (lf 7969885235038023893014) (lf 2023543) (lf 2023543)) (lf 1053962168901124186))) (node (node (node (lf 319495) (lf 1144000075715313692) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9372026955618059157562) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360118928) (lf 999900281473581064) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195179) (lf 855780690384781348) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 1026915279751872556) (lf 3288473609) (lf 3288473609)) (node (lf 12148162708) (lf 9371999941716876279880) (lf 12148162708) (lf 12148162708)) (node (lf 69825364451407) (lf 909804095509135372) (lf 69825364451407) (lf 69825364451407)) (node (lf 11543085067) (lf 1071971072872398928) (lf 11543085067) (lf 11543085067))) (node (node (lf 5972959241) (lf 9150539922645040398388) (lf 5972959241) (lf 5972959241)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 13503521126143666798638) (lf 7674737328758622568468) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 119856096297024)) (node (node (lf 15235113123) (lf 1080963973643943990) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 8191020976244990836744) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528373178456) (lf 7305631313796454940698) (lf 66528373178456) (lf 66528373178456)) (lf 16644104312))) (node (node (node (lf 614411) (lf 1053928081825906716) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 139646433148992) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 7969903241739952013320) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511))) (node (node (lf 1812111379) (lf 1080958476085805100) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 136353133035596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772475619) (lf 936849886958714892) (lf 15772475619) (lf 15772475619)) (node (lf 918833289358835764) (lf 8191291226307494019142) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 8043618171440365453450) (lf 131953475846196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576581) (lf 9372026973210245202010) (lf 15369576581) (lf 15369576581)) (node (lf 9372026984762366017742) (lf 6125039690877872898070) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1026930675263766600)) (node (node (lf 12282355879) (lf 9150611981338590085174) (lf 12282355879) (lf 12282355879)) (node (lf 5369339978) (lf 693629111821877256) (lf 5369339978) (lf 5369339978)) (node (lf 17114783983) (lf 8191210137324945391642) (lf 17114783983) (lf 17114783983)) (lf 139653412905086)))) (node (node (node (node (lf 1204357) (lf 7527082315773431414812) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 9371846811632964010042) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 8781370829800298774536) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 936849888300892192) (lf 3178765) (lf 3178765))) (node (node (lf 112711552966797) (lf 1117019161895043100) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 1144046255204073536) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 5682272791614206427148) (lf 8120901719) (lf 8120901719)) (node (lf 810733703893778460) (lf 7969903260431649685546) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 117108525670547) (lf 102266661453876) (lf 117108525670547) (lf 117108525670547)) (node (lf 855786745484361882) (lf 9371972926716181774420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1071983720075411622) (lf 828747003763834900) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 954863185621057590)) (node (node (lf 2214846491) (lf 8855274924974350483510) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 1144040764491153508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 891813891356016662) (lf 974899) (lf 974899)) (lf 1138774))) (node (node (node (lf 2483101701) (lf 837755296893321244) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 131953878499386) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901283135817486237712) (lf 7010528434717234380808) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244315) (lf 8781587015776552484896) (lf 3244315) (lf 3244315))) (node (node (lf 1695889) (lf 8855256905078282829868) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 131954818023496) (lf 12550824099) (lf 12550824099)) (node (lf 51683154018330) (lf 7969687071156861091852) (lf 51683154018330) (lf 51683154018330)) (node (lf 126454307282972) (lf 909835988728627270) (lf 126454307282972) (lf 126454307282972))) (node (node (lf 100065692762246) (lf 1035937877538177076) (lf 100065692762246) (lf 100065692762246)) (node (lf 139650796011694) (lf 16107044950) (lf 139650796011694) (lf 139650796011694)) (node (lf 131407411962027) (lf 7453250299084138692628) (lf 131407411962027) (lf 131407411962027)) (lf 1026922976333217803)) (node (node (lf 10805805200) (lf 7822338321638029361206) (lf 10805805200) (lf 10805805200)) (node (lf 114912455614601) (lf 7010393326728413020168) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800663) (lf 8191264178321450680342) (lf 8523800663) (lf 8523800663)) (lf 15301927012))) (node (node (node (lf 1368199) (lf 8412634117704157593628) (lf 1368199) (lf 1368199)) (node (lf 11611226252) (lf 1144024264971190336) (lf 11611226252) (lf 11611226252)) (node (lf 5839167571) (lf 7453340364479616499720) (lf 5839167571) (lf 5839167571)) (node (lf 3178801) (lf 999895880608120868) (lf 3178801) (lf 3178801))) (node (node (lf 5436219409) (lf 1144008871808335916) (lf 5436219409) (lf 5436219409)) (node (lf 279253416822489110) (lf 116561923440716) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14967062734) (lf 7010528436916257636364) (lf 14967062734) (lf 14967062734)) (node (lf 1053936880133685292) (lf 1071978769453793374) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 50031738724379) (lf 126455917494324) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 136354072559706) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090831) (lf 7969903248337021779988) (lf 132507192090831) (lf 132507192090831)) (lf 125353654517824)) (node (node (lf 29140078338053) (lf 8412697182392592056374) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 675614713312362504) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130777) (lf 765696601867190298) (lf 16712130777) (lf 16712130777)) (lf 17046757502))) (node (node (node (lf 1663115) (lf 8412697168098940895260) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1080983764853276736) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 7969930263337716285448) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293515) (lf 972878685722574886) (lf 3293515) (lf 3293515))) (node (node (lf 10403094675) (lf 125355869110316) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 14227783764) (lf 16711622839) (lf 16711622839)) (node (lf 15772442787) (lf 855760901994168332) (lf 15772442787) (lf 15772442787)) (node (lf 12080701492) (lf 999907975907491910) (lf 12080701492) (lf 12080701492))) (node (node (lf 18143888236557) (lf 9150611980239078457396) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674885) (lf 131956697071716) (lf 15369674885) (lf 15369674885)) (node (lf 9372026984762097385646) (lf 7453205264187376533526) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 981896878281670732)) (node (node (lf 8486322024707295297670) (lf 1144040761404145718) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027432139) (lf 828747002958528520) (lf 14027432139) (lf 14027432139)) (node (lf 17114587327) (lf 8191327230915257237530) (lf 17114587327) (lf 17114587327)) (lf 1117024658312331376)))) (node (node (node (node (lf 1204359) (lf 1035926880811122716) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 8634031091878768312378) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 909801896485879816) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 7453340377673756033056) (lf 3293453) (lf 3293453))) (node (node (lf 7527046286980775231620) (lf 9372026939125384740892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1035944475950219336) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 6493929530858903093260) (lf 8120901705) (lf 8120901705)) (node (lf 837755301926486044) (lf 8191327239711350259754) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 117110136348821) (lf 9150422829054728552500) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823350956087) (lf 1144040763417411668) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642341) (lf 7969687075554907602964) (lf 66528037642341) (lf 66528037642341)) (lf 126456052113462)) (node (node (lf 4228112411) (lf 954863182198341686) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1080992568865325162) (lf 44535120453641) (lf 44535120453641)) (node (lf 64877763379250) (lf 999900282413105174) (lf 64877763379250) (lf 64877763379250)) (lf 136348770959446))) (node (node (node (lf 10000343173) (lf 8855274910680699322396) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 8855464078357723643962) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 7453277314084833198088) (lf 132505178595529) (lf 132505178595529)) (node (lf 3227941) (lf 1071944679627227168) (lf 3227941) (lf 3227941))) (node (node (lf 1695879) (lf 837764094462738476) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 9150611991234194735176) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 828750301761896460) (lf 120410684874907) (lf 120410684874907)) (node (lf 1116978478555529244) (lf 108864000032838) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 1543675913) (lf 8633995059783214399540) (lf 1543675913) (lf 1543675913)) (node (lf 4362584096) (lf 1144039658134208598) (lf 4362584096) (lf 4362584096)) (node (lf 130857656139946) (lf 891813891221798932) (lf 130857656139946) (lf 130857656139946)) (lf 1080966172666970119)) (node (node (lf 2617548835) (lf 116560447045686) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 5534689829625983565832) (lf 14564270217) (lf 14564270217)) (node (lf 16712130791) (lf 8191291199919214952470) (lf 16712130791) (lf 16712130791)) (lf 1884171))) (node (node (node (lf 9740205138888510980100) (lf 1035944472997429276) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 14227767360) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8781505937789120135176) (lf 14295916739) (lf 14295916739)) (node (lf 3244351) (lf 909831583300042788) (lf 3244351) (lf 3244351))) (node (node (lf 14026940557) (lf 9150503889449974857772) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 9150539935839179931724) (lf 105015777091763) (lf 105015777091763)) (node (lf 139652943790286) (lf 8191120057635816423436) (lf 139652943790286) (lf 139652943790286)) (node (lf 1144008871808172043) (lf 8191246185913173721150) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 85232590957989897410068490) (lf 1144013269855027252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867587) (lf 9371972930014716657754) (lf 14295867587) (lf 14295867587)) (node (lf 132507192058031) (lf 936830093333495828) (lf 132507192058031) (lf 132507192058031)) (lf 136348770959424)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 7305586267904576503816) (lf 129207314768067) (lf 129207314768067)) (node (lf 2089087) (lf 7453250302382673575962) (lf 2089087) (lf 2089087)) (lf 1080989262411497483))) (node (node (node (lf 42333143932933) (lf 9150566931048665137180) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 15704342592) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 972852293282758664) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277151) (lf 8781559997477323096102) (lf 3277151) (lf 3277151))) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 6980149346) (lf 8191264172823892541452) (lf 6980149346) (lf 6980149346)) (node (lf 1026919680415924276) (lf 999917871512141912) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 17594132414476) (lf 9150639001836842729524) (lf 17594132414476) (lf 17594132414476)) (node (lf 1026937276696379524) (lf 16108011632) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 62129856913457) (lf 8781370837496880168982) (lf 62129856913457) (lf 62129856913457)) (lf 1053954472319729740)) (node (node (lf 12416589961) (lf 900822184887844922) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 8191047997842755108872) (lf 114362968260748) (lf 114362968260748)) (node (lf 2089209) (lf 828753601639006240) (lf 2089209) (lf 2089209)) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 286725) (lf 1035922482764546076) (lf 286725) (lf 286725)) (node (lf 101166882275464) (lf 126456319967290) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 7010483398720960593928) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 7453277327278972731424) (lf 3260675) (lf 3260675))) (node (node (lf 95117487743109) (lf 136349911810076) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 1117018059967332416) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 6272559594774731063308) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244399) (lf 909828291207708714) (lf 3244399) (lf 3244399))) (node (node (lf 1220629) (lf 1144040760733057068) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 128657088397396) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526599) (lf 828744804740546580) (lf 131407143526599) (lf 131407143526599)) (lf 1080962874132037643)) (node (node (lf 86322065875085) (lf 837769590544482358) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 139653681234026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194321) (lf 828753600967917590) (lf 16175194321) (lf 16175194321)) (lf 14227767307))) (node (node (node (lf 1597579) (lf 819740898383806492) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 1116994970223034426) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 828753600028393480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293455) (lf 891800694129475616) (lf 3293455) (lf 3293455))) (node (node (lf 385035) (lf 9150395803058917769260) (lf 385035) (lf 385035)) (node (lf 12282405043) (lf 1026930672914841672) (lf 12282405043) (lf 12282405043)) (node (lf 136354006204616) (lf 693631310845132812) (lf 136354006204616) (lf 136354006204616)) (node (lf 954848892238331932) (lf 8781560002974881234992) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 954862087049461892) (lf 1026919677798383668) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96114251522628260181950494) (lf 9372026969911710318676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621361844068098120) (lf 7453205263087864905748) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 102263910039610)) (node (node (lf 1318945) (lf 126456051531830) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 9150666053121420951658) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 7969849206241004863510) (lf 1859763) (lf 1859763)) (lf 14630871130))) (node (node (node (lf 1105927) (lf 10469507100) (lf 1105927) (lf 1105927)) (node (lf 26391299309580) (lf 1144040761672581178) (lf 26391299309580) (lf 26391299309580)) (node (lf 1080978823360118984) (lf 909828288926007304) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3309863) (lf 909820588183601188) (lf 3309863) (lf 3309863))) (node (node (lf 2214731789) (lf 954857684640202796) (lf 2214731789) (lf 2214731789)) (node (lf 12349513906) (lf 1144040762612105288) (lf 12349513906) (lf 12349513906)) (node (lf 1826911) (lf 101164465291276) (lf 1826911) (lf 1826911)) (node (lf 981879286095626284) (lf 972891881070067792) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2214764553) (lf 1035944474608042036) (lf 2214764553) (lf 2214764553)) (node (lf 1663171) (lf 1117024657037197398) (lf 1663171) (lf 1663171)) (node (lf 69826572574827) (lf 101165002719252) (lf 69826572574827) (lf 69826572574827)) (lf 1144016569262653498)) (node (node (lf 12013854883) (lf 12214517814) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 7453151213295266594824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144050661371723958) (lf 6272613645666841002010) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 16107233392))) (node (node (node (lf 106507) (lf 10469687324) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 704576) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 891787499989942280) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211591) (lf 999910174259494948) (lf 3211591) (lf 3211591))) (node (node (lf 14027071633) (lf 8634031084182186917932) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 125358016593996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 7969786150348663422988) (lf 15772459235) (lf 15772459235)) (node (lf 900818890580885556) (lf 8781623061066245931070) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 837755303000948874) (lf 125356405981236) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13758963845) (lf 9150639022727563657306) (lf 13758963845) (lf 13758963845)) (node (lf 140203773485231) (lf 7453178242589612261398) (lf 140203773485231) (lf 140203773485231)) (lf 981894679258415176)) (node (node (lf 11745419427) (lf 139650191573046) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478159274122) (lf 675614717875765256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826907979838) (lf 936849887898239002) (lf 69826907979838) (lf 69826907979838)) (lf 136354877988984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371720694350722990108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 8043681238323460374586) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 855785095008075808) (lf 3227913) (lf 3227913))) (node (node (lf 112711552868493) (lf 9150611967044938924060) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 139653412798528) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 8781505956480817807402) (lf 3187075) (lf 3187075))) (node (node (lf 5704687637) (lf 100067638165556) (lf 5704687637) (lf 5704687637)) (node (lf 104466155454618) (lf 1035953272848678996) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805726941351) (lf 675621314945531924) (lf 135805726941351) (lf 135805726941351)) (lf 837769590141796363)) (node (node (lf 87971467575436) (lf 102266795671606) (lf 87971467575436) (lf 87971467575436)) (node (lf 927851487757353094) (lf 1053968771943579748) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507124760752) (lf 7010555464011580047382) (lf 132507124760752) (lf 132507124760752)) (lf 1117009265149542484))) (node (node (node (lf 7158066364012550996100) (lf 8633895967397272535068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434569) (lf 8781397851398063046664) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293463) (lf 8781559994178788212768) (lf 3293463) (lf 3293463))) (node (node (lf 1187979) (lf 7822239236948668891180) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 125357748158536) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (node (lf 10469212171) (lf 972881985465417790) (lf 10469212171) (lf 10469212171))) (node (node (lf 3691241495) (lf 1116991671687970868) (lf 3691241495) (lf 3691241495)) (node (lf 105015844192430) (lf 15301640278) (lf 105015844192430) (lf 105015844192430)) (node (lf 60480320978986) (lf 7453232284685629177876) (lf 60480320978986) (lf 60480320978986)) (lf 102263910219834)) (node (node (lf 35736342732817) (lf 109963377180726) (lf 35736342732817) (lf 35736342732817)) (node (lf 14564270279) (lf 630578717038575624) (lf 14564270279) (lf 14564270279)) (node (lf 8523817079) (lf 8191246163922941165590) (lf 8523817079) (lf 8523817079)) (lf 1080983766665396314))) (node (node (node (lf 581639) (lf 109961632350236) (lf 581639) (lf 581639)) (node (lf 11812577450) (lf 9372062984415078187066) (lf 11812577450) (lf 11812577450)) (node (lf 1080978823360086160) (lf 101164197412872) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3244331) (lf 891809487940616228) (lf 3244331) (lf 3244331))) (node (node (lf 5435957257) (lf 126455380443180) (lf 5435957257) (lf 5435957257)) (node (lf 12349513876) (lf 9150666034429723279432) (lf 12349513876) (lf 12349513876)) (node (lf 69825364451359) (lf 972854491231846412) (lf 69825364451359) (lf 69825364451359)) (node (lf 11543863340) (lf 999917876880851032) (lf 11543863340) (lf 11543863340))) (node (node (lf 17593662603272) (lf 9371900851529957670964) (lf 17593662603272) (lf 17593662603272)) (node (lf 14161600707) (lf 15436824666) (lf 14161600707) (lf 14161600707)) (node (lf 13503584177088541343790) (lf 8191246162823429537812) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1105984)) (node (node (lf 1017911383730471075) (lf 1116992771199778870) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 120410416455883) (lf 666607518621007880) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121139304) (lf 7453205266386399789082) (lf 8121139304) (lf 8121139304)) (lf 16643981323))) (node (node (node (lf 1155211) (lf 1080949679992782876) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 14630469696) (lf 12819243183) (lf 12819243183)) (node (lf 5704925204) (lf 8191264170624869285896) (lf 5704925204) (lf 5704925204)) (node (lf 3195211) (lf 7453277330577507614758) (lf 3195211) (lf 3195211))) (node (node (lf 1812127763) (lf 1116987273641639980) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 972878683977744396) (lf 15504007363) (lf 15504007363)) (node (lf 954862086377865268) (lf 936857581124190278) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 981886983751221386) (lf 136351522422836) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15369674957) (lf 9372063002007264231514) (lf 15369674957) (lf 15369674957)) (node (lf 9372026984762366017710) (lf 828750302432985110) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 126457260073032)) (node (node (lf 15503581351) (lf 9371972910223507357750) (lf 15503581351) (lf 15503581351)) (node (lf 43985633099788) (lf 6125012661583527231496) (lf 43985633099788) (lf 43985633099788)) (node (lf 17114783935) (lf 891797395594592282) (lf 17114783935) (lf 17114783935)) (lf 1117021359777448042)))) (node (node (node (node (lf 1335429) (lf 7822230220953321111580) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 954865381355978810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 765686706262540296) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 972878685319921696) (lf 3195149) (lf 3195149))) (node (node (lf 6346382602072256233604) (lf 9150638988642703196188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 1144050653250650176) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 5903633720499123699724) (lf 66526426865737) (lf 66526426865737)) (node (lf 810733704162213916) (lf 8191264189316566958122) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 117110136283283) (lf 8412553066105004310580) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1053968770869837908) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 7010456383720266088468) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 954863185889493046)) (node (node (lf 4228128799) (lf 9150422830154240180278) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 8855491123045232099428) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 909828289865531414) (lf 811091) (lf 811091)) (lf 125353654517846))) (node (node (node (lf 1409392645) (lf 837755298369716252) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 136351925076026) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716465226405969936) (lf 7305676339897124077576) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3277083) (lf 8191327234213792120864) (lf 3277083) (lf 3277083))) (node (node (lf 1433739) (lf 9150404810258172526636) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 136352864600136) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 8191048000041778364428) (lf 50033282596890) (lf 50033282596890)) (node (lf 126454307315740) (lf 936857586492899398) (lf 126454307315740) (lf 126454307315740))) (node (node (lf 10134634630) (lf 9371846808334429126708) (lf 10134634630) (lf 10134634630)) (node (lf 1144019321196298414) (lf 16643981398) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407411765419) (lf 765693307493105684) (lf 131407411765419) (lf 131407411765419)) (lf 1026922978950807610)) (node (node (lf 1319068) (lf 112162400469046) (lf 1319068) (lf 1319068)) (node (lf 119310502125705) (lf 7453115184498247565320) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523800631) (lf 909809595080851478) (lf 8523800631) (lf 8523800631)) (lf 15301959780))) (node (node (node (lf 1630343) (lf 9150503880653881835548) (lf 1630343) (lf 1630343)) (node (lf 11812577420) (lf 13690830912) (lf 11812577420) (lf 11812577420)) (node (lf 6107603027) (lf 7674701293364533772296) (lf 6107603027) (lf 6107603027)) (node (lf 3211569) (lf 104465953177636) (lf 3211569) (lf 3211569))) (node (node (lf 9731940489) (lf 109962706092076) (lf 9731940489) (lf 9731940489)) (node (lf 531458844581576742) (lf 8412670172889455689804) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 17047478490) (lf 7305676342096147333132) (lf 17047478490) (lf 17047478490)) (node (lf 1080958476085460999) (lf 130854232637544) (lf 1080958476085460999) (lf 1080958476085460999))) (node (node (lf 85231410240267290920763402) (lf 1053941275965440052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758963907) (lf 139652607492186) (lf 13758963907) (lf 13758963907)) (node (lf 132507192090799) (lf 8191264177221939052564) (lf 132507192090799) (lf 132507192090799)) (lf 15436177472)) (node (node (lf 55528894341157) (lf 8855419040162426601526) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 6272568599774962565128) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130745) (lf 792718200034066458) (lf 16712130745) (lf 16712130745)) (lf 17046683659))) (node (node (node (lf 1155085) (lf 1035947771532361756) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1117012562409111616) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 8191291192222633558024) (lf 14295916693) (lf 14295916693)) (node (lf 3342667) (lf 7453340380972290916390) (lf 3342667) (lf 3342667))) (node (node (lf 12013707411) (lf 15436447788) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 126458064978004) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 7453376395475658784780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 12080021515) (lf 972888577166475338) (lf 12080021515) (lf 12080021515))) (node (node (lf 15944730714125) (lf 1080990366486626356) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964864194) (lf 136354743648356) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 9372022478413690945710) (lf 7969714098252183502870) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 13691314252)) (node (node (lf 12416589991) (lf 9150639002936354357302) (lf 12416589991) (lf 12416589991)) (node (lf 114912724082829) (lf 7010456377123196321800) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310257855) (lf 972862188887408666) (lf 140204310257855) (lf 140204310257855)) (lf 1144046255204073483)))) (node (node (node (node (lf 1335431) (lf 8633886960198017777692) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 9150539925943575281722) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 972852292208590856) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 7969849211738563002400) (lf 3162383) (lf 3162383))) (node (node (lf 139275) (lf 9372062967922403770396) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 8634031099575349706824) (lf 3691421747) (lf 3691421747)) (node (lf 136903762026697) (lf 7453160222693544607756) (lf 136903762026697) (lf 136903762026697)) (node (lf 85771235622940) (lf 972878686393663536) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 117110136283269) (lf 9371783757939645825076) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 8855491114249139077204) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227529) (lf 6272613642368306118676) (lf 62129454227529) (lf 62129454227529)) (lf 126456052146230)) (node (node (lf 6375596059) (lf 100061330014262) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 1117021365884354666) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023651) (lf 101165136936982) (lf 2023651) (lf 2023651)) (lf 139646433148939))) (node (node (node (lf 1122437) (lf 9150422815860589019164) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 9371972912422530613306) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579145) (lf 8191147077034557440008) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162407) (lf 909818389160312868) (lf 3162407) (lf 3162407))) (node (node (lf 1695919) (lf 8855274919476792344620) (lf 1695919) (lf 1695919)) (node (lf 3557179428) (lf 9371972920119112007752) (lf 3557179428) (lf 3557179428)) (node (lf 122060489244874) (lf 7010483400919983849484) (lf 122060489244874) (lf 122060489244874)) (node (lf 1116978478823964700) (lf 1071965575314260038) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 5972877333) (lf 9150503893848021368884) (lf 5972877333) (lf 5972877333)) (node (lf 4362469408) (lf 131956831289430) (lf 4362469408) (lf 4362469408)) (node (lf 130857655943338) (lf 909828289731313684) (lf 130857655943338) (lf 130857655943338)) (lf 1080966172666970123)) (node (node (lf 2885984291) (lf 1035944474742259766) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013001) (lf 5682263782215928414216) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712130743) (lf 936831192845123606) (lf 16712130743) (lf 16712130743)) (lf 1884299))) (node (node (node (lf 13490004101) (lf 8634031075386093895708) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 1026937269984591936) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7453376393276635529224) (lf 14295916691) (lf 14295916691)) (node (lf 3277119) (lf 104460584468516) (lf 3277119) (lf 3277119))) (node (node (lf 10805715081) (lf 954857684774584364) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 9371900864724097204300) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 8781415867995595816972) (lf 1859683) (lf 1859683)) (node (lf 1144008872681259052) (lf 7969903271426765963326) (lf 1144008872681259052) (lf 1144008872681259052))) (node (node (lf 102814874558611) (lf 119858847760436) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369609411) (lf 1053968771272491098) (lf 15369609411) (lf 15369609411)) (node (lf 140203773485287) (lf 999880488116797460) (lf 140203773485287) (lf 140203773485287)) (lf 139647305891904)) (node (node (lf 10846928735012479320070) (lf 15436529718) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 7453160220494521352200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826975227999) (lf 7010555466210603302938) (lf 69826975227999) (lf 69826975227999)) (lf 1117018061242564708))) (node (node (node (lf 42334217805837) (lf 125354795368476) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 16107044928) (lf 1450033) (lf 1450033)) (node (lf 65427317923927) (lf 8781623031379431981064) (lf 65427317923927) (lf 65427317923927)) (node (lf 3318163) (lf 7010555475006696325162) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 139649520484396) (lf 14161207443) (lf 14161207443)) (node (lf 34088820293674) (lf 8412697198885266473044) (lf 34088820293674) (lf 34088820293674)) (node (lf 57181383442468) (lf 8781559983183671934988) (lf 57181383442468) (lf 57181383442468)) (lf 126455917928500)) (node (node (lf 15944663597068) (lf 9371999930721760002100) (lf 15944663597068) (lf 15944663597068)) (node (lf 1026937276964814980) (lf 16644882552) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 62129856716849) (lf 765694402843934742) (lf 62129856716849) (lf 62129856716849)) (lf 1144026464867303500)) (node (node (lf 101166882275464) (lf 954865381221597242) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 693629116385280008) (lf 1695823) (lf 1695823)) (node (lf 2089201) (lf 7453232291282698944544) (lf 2089201) (lf 2089201)) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 548869) (lf 8633850931400998748188) (lf 548869) (lf 548869)) (node (lf 12349472904) (lf 1080966172667019322) (lf 12349472904) (lf 12349472904)) (node (lf 6375989323) (lf 7305631303900850290696) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 7674638256163890004000) (lf 3293443) (lf 3293443))) (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 1144039658134208576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 828743704692031500) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 7305766430581369323562) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122323) (lf 9150638997438796218412) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 131955623329876) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526567) (lf 7010438369321756573716) (lf 131407143526567) (lf 131407143526567)) (lf 1080962875944468532)) (node (node (lf 88521223348365) (lf 7379535399074901999670) (lf 88521223348365) (lf 88521223348365)) (node (lf 113812943986883) (lf 136355548954736) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175194289) (lf 7453232285785140805654) (lf 16175194289) (lf 16175194289)) (lf 1026937272601968724))) (node (node (node (lf 1335443) (lf 7822239228152575868956) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 1144016568389910586) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (node (lf 3326223) (lf 7674755349754201849888) (lf 3326223) (lf 3326223))) (node (node (lf 647179) (lf 6863008545114027376684) (lf 647179) (lf 647179)) (node (lf 12550840499) (lf 1080973869248593992) (lf 12550840499) (lf 12550840499)) (node (lf 16644776136) (lf 6272586616372495335436) (lf 16644776136) (lf 16644776136)) (node (lf 85771235803164) (lf 8191327243009885143088) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 954862087519248516) (lf 126455917314100) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911309487) (lf 9372062998708729348180) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227)) (lf 918836587893719098)) (node (node (lf 35736342749213) (lf 1080963973643763766) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729796874249) (lf 9372063010803357253738) (lf 57729796874249) (lf 57729796874249)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691)) (lf 1026940571136852058))) (node (node (node (lf 73735) (lf 1080949679992602652) (lf 73735) (lf 73735)) (node (lf 24741830492172) (lf 9150639005135377612858) (lf 24741830492172) (lf 24741830492172)) (node (lf 941365585509941392) (lf 936849886690279432) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326247) (lf 972870983906312228) (lf 3326247) (lf 3326247))) (node (node (lf 3288473613) (lf 981879282807078956) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918100) (lf 8855491107652069310536) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232909938767) (lf 855760899175383052) (lf 52232909938767) (lf 52232909938767)) (node (lf 11543085063) (lf 999913478834339920) (lf 11543085063) (lf 11543085063))) (node (node (lf 5972959253) (lf 8634031088580233429044) (lf 5972959253) (lf 5972959253)) (node (lf 1728707) (lf 1144046255204073558) (lf 1728707) (lf 1728707)) (node (lf 62129856929839) (lf 7453340371076686266388) (lf 62129856929839) (lf 62129856929839)) (lf 112159514787904)) (node (node (lf 15235080355) (lf 1026920777310191670) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 7674512142180183867400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 828750302701420570) (lf 2039929) (lf 2039929)) (lf 16107044875))) (node (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 125351037157440) (lf 7449468967) (lf 7449468967)) (node (lf 5906276434) (lf 8781541966586139164680) (lf 5906276434) (lf 5906276434)) (node (lf 3227975) (lf 111057654333476) (lf 3227975) (lf 3227975))) (node (node (lf 14027202705) (lf 9371900847131911159852) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 15436709964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 855785093665898508) (lf 15369789635) (lf 15369789635)) (node (lf 900818886352863243) (lf 909835983359918150) (lf 900818886352863243) (lf 900818886352863243))) (node (node (lf 981870491076804746) (lf 15436513332) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369674953) (lf 9371999951612480929882) (lf 15369674953) (lf 15369674953)) (node (lf 140203773452495) (lf 8191048005539336503318) (lf 140203773452495) (lf 140203773452495)) (lf 13422878792)) (node (node (lf 12282290339) (lf 1035953270835413046) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 8781325793804024987656) (lf 1679437) (lf 1679437)) (node (lf 69826371108926) (lf 972878684917268506) (lf 69826371108926) (lf 69826371108926)) (lf 136354878021752)))) (node (node (node (node (lf 1106053) (lf 6715425576528734748700) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 891813892027105312) (lf 3293449) (lf 3293449))) (node (node (lf 95118293049477) (lf 1053968767111741468) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686383) (lf 1117021358502264896) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 8412535051706494795828) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155389082) (lf 8634103163766457532500) (lf 104466155389082) (lf 104466155389082)) (node (lf 1108016365720846534) (lf 5903651739295679725588) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837769595577647158)) (node (node (lf 86321998758028) (lf 8412553067204515938358) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486430125394151096454) (lf 1080990369707851876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 7453277321781414592534) (lf 974947) (lf 974947)) (lf 1106006))) (node (node (node (lf 1089541) (lf 8855256896282189807644) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 15436562490) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 6494019600652427411464) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162395) (lf 8191291205416773091360) (lf 3162395) (lf 3162395))) (node (node (lf 1187975) (lf 8043600165833586163756) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 15436677192) (lf 12282388643) (lf 12282388643)) (node (lf 51683154083914) (lf 7305604284502109274124) (lf 51683154083914) (lf 51683154083914)) (node (lf 10470121500) (lf 104465953521726) (lf 10470121500) (lf 10470121500))) (node (node (lf 5838921751) (lf 1144013269854847028) (lf 5838921751) (lf 5838921751)) (node (lf 139650796044470) (lf 1884246) (lf 139650796044470) (lf 139650796044470)) (node (lf 60480320782378) (lf 747678908983590932) (lf 60480320782378) (lf 60480320782378)) (lf 981886982677020730)) (node (node (lf 4362346513) (lf 8412616117599299239990) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 6272523563778688778248) (lf 13490512009) (lf 13490512009)) (node (lf 8121147479) (lf 7674755344256643710998) (lf 8121147479) (lf 8121147479)) (lf 1117012563684425818))) (node (node (node (lf 1122439) (lf 9150485866255372320796) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 13422362688) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823225868432) (lf 1071957875511640072) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3260715) (lf 909823886718533668) (lf 3260715) (lf 3260715))) (node (node (lf 3288604689) (lf 1080958476085624876) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 7453232280287582666764) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1026915279751708683) (lf 118759604682840) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 48380659286036) (lf 12080300084) (lf 48380659286036) (lf 48380659286036)) (node (lf 15235342531) (lf 128657491050586) (lf 15235342531) (lf 15235342531)) (node (lf 132507192090855) (lf 891794097059708948) (lf 132507192090855) (lf 132507192090855)) (lf 524299)) (node (node (lf 29140078338083) (lf 1144014369366655030) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206509478091) (lf 5682272789415183171592) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121139288) (lf 7674566195271317061658) (lf 8121139288) (lf 8121139288)) (lf 16644137080))) (node (node (node (lf 1269899) (lf 1116978477548617756) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 126458467663936) (lf 16040468655) (lf 16040468655)) (node (lf 5906276372) (lf 909801898499457032) (lf 5906276372) (lf 5906276372)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363))) (node (node (lf 5570256915) (lf 119858310889516) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 9150639015030982262860) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (node (lf 981883684142137396) (lf 8191327255104513048646) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (node (lf 14295867525) (lf 15436906596) (lf 14295867525) (lf 14295867525)) (node (lf 8855513644349823500462) (lf 7010483406417541988374) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1053952273028038728)) (node (node (lf 15503646887) (lf 1080990366620844086) (lf 15503646887) (lf 15503646887)) (node (lf 5167988748) (lf 6272586614173472079880) (lf 5167988748) (lf 5167988748)) (node (lf 17114718431) (lf 7674755346455666966554) (lf 17114718431) (lf 17114718431)) (lf 1144042956669141003)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 792708304429416456) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 999900283084193824) (lf 3244301) (lf 3244301))) (node (node (lf 7526974222789667537028) (lf 9371999917527620468764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 954873077937373256) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 675616912335618060) (lf 5973385289) (lf 5973385289)) (node (lf 819740903148535836) (lf 909820590197129258) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 99516339626117) (lf 8633913994989921583156) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244535) (lf 1080990368634110036) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720617126) (lf 7305604288900155785236) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 12214919222)) (node (node (lf 6375612447) (lf 9371783759039157452854) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 9150639028225121796196) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 936849887629803542) (lf 811059) (lf 811059)) (lf 15436144726))) (node (node (node (lf 2483134469) (lf 8043618171436002656284) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 139650460008506) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858317001) (lf 7453250292487068925960) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293467) (lf 972865487422292000) (lf 3293467) (lf 3293467))) (node (node (lf 1695883) (lf 9371765739143089799212) (lf 1695883) (lf 1695883)) (node (lf 6863008549520194945170) (lf 139651399532616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 423388398255423514) (lf 8781343810401557757964) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 1053928084040663068) (lf 972886383511928902) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 12215050374) (lf 7822338320538517733428) (lf 12215050374) (lf 12215050374)) (node (lf 35738356162593) (lf 17046683734) (lf 35738356162593) (lf 35738356162593)) (node (lf 129207851638955) (lf 7453277320681902964756) (lf 129207851638955) (lf 129207851638955)) (lf 126456320581690)) (node (node (lf 10805805200) (lf 9150503894947532996662) (lf 10805805200) (lf 10805805200)) (node (lf 14564335817) (lf 8190984947447971807240) (lf 14564335817) (lf 14564335817)) (node (lf 7986667575) (lf 8781559988681230073878) (lf 7986667575) (lf 7986667575)) (lf 1884167))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1117004865827602496) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7969849198544423469064) (lf 6107619411) (lf 6107619411)) (node (lf 3244337) (lf 111063023042596) (lf 3244337) (lf 3244337))) (node (node (lf 10805715085) (lf 9371846803936382615596) (lf 10805715085) (lf 10805715085)) (node (lf 531458844581576726) (lf 1035944476218654796) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 139652943790286) (lf 7453250294686092181516) (lf 139652943790286) (lf 139652943790286)) (node (lf 1080958476085461003) (lf 7674737351848366751806) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 85232590831888008332066826) (lf 1080962874132316212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295834819) (lf 1035953273251332186) (lf 14295834819) (lf 14295834819)) (node (lf 140203907735783) (lf 909808495569223700) (lf 140203907735783) (lf 140203907735783)) (lf 128652189450304)) (node (node (lf 55528357404677) (lf 9150566945342316298294) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206509461699) (lf 828744803935240200) (lf 129206509461699) (lf 129206509461699)) (node (lf 16711884985) (lf 909811792090529818) (lf 16711884985) (lf 16711884985)) (lf 17046790270))) (node (node (node (lf 24740957921293) (lf 8634058096983858167836) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 15301640256) (lf 12819226791) (lf 12819226791)) (node (lf 14564368533) (lf 936823496263729160) (lf 14564368533) (lf 14564368533)) (node (lf 3178833) (lf 7674755353052736733222) (lf 3178833) (lf 3178833))) (node (node (lf 14161191059) (lf 128654404042796) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475188) (lf 1080980466318360660) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 7674755338759085572108) (lf 1876069) (lf 1876069)) (node (lf 12080734260) (lf 8191327260602071187536) (lf 12080734260) (lf 12080734260))) (node (node (lf 18143888187405) (lf 1117019163505655860) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284611940484) (lf 139653278580836) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1974385) (lf 8191075027137100775446) (lf 1974385) (lf 1974385)) (lf 13690830859)) (node (node (lf 11879637129) (lf 9150666024534118629430) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 7305604282303086018568) (lf 13758980237) (lf 13758980237)) (node (lf 140203773386943) (lf 909815090625413152) (lf 140203773386943) (lf 140203773386943)) (lf 1144046256076603504)))) (node (node (node (node (lf 1597575) (lf 8855247889082935050268) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 9371900854828492554298) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 999873890375467016) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7453376406470775062560) (lf 3211535) (lf 3211535))) (node (node (lf 647185) (lf 7822230229749414133804) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 8855392028460266979400) (lf 3959857203) (lf 3959857203)) (node (lf 136354006204616) (lf 8191029985643268849676) (lf 136354006204616) (lf 136354006204616)) (node (lf 900805696441352220) (lf 7305766433879904206896) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 810733704834072708) (lf 900818886352961588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96111964126363120197550110) (lf 9150639019429028773972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500738633) (lf 828750302298767380) (lf 66527500738633) (lf 66527500738633)) (lf 1080963975456096310)) (node (node (lf 4228112407) (lf 981884780365217846) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 1117024664419238000) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 1071957876451164182) (lf 2023635) (lf 2023635)) (lf 14630469639))) (node (node (node (lf 10000375941) (lf 9371783744745506291740) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1053968769125007418) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 8781442887394336833544) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211559) (lf 101166478606372) (lf 3211559) (lf 3211559))) (node (node (lf 927837190414745734) (lf 9150422824656682041388) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557179412) (lf 1053968770064531528) (lf 3557179412) (lf 3557179412)) (node (lf 122060489244826) (lf 7305631306099873546252) (lf 122060489244826) (lf 122060489244826)) (node (lf 1144000076588236828) (lf 936859785516154954) (lf 1144000076588236828) (lf 1144000076588236828))) (node (node (lf 2214780937) (lf 954862082821095476) (lf 2214780937) (lf 2214780937)) (node (lf 1597507) (lf 139653412798550) (lf 1597507) (lf 1597507)) (node (lf 129207784521898) (lf 936849887495585812) (lf 129207784521898) (lf 129207784521898)) (lf 1080966174479351866)) (node (node (lf 2886000675) (lf 8634031089679745056822) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211819656) (lf 5903624711100845686792) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114783975) (lf 8191327228716233981974) (lf 17114783975) (lf 17114783975)) (lf 15704580202))) (node (node (node (lf 13490069641) (lf 9150539909450900865052) (lf 13490069641) (lf 13490069641)) (node (lf 3154468903) (lf 1117009263874179136) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7674737322161552801800) (lf 14698569923) (lf 14698569923)) (node (lf 3309887) (lf 999907975236206628) (lf 3309887) (lf 3309887))) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 13690912844) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 7010555458514021908492) (lf 7181475939) (lf 7181475939)) (node (lf 819754091852234763) (lf 7969930293024530235454) (lf 819754091852234763) (lf 819754091852234763))) (node (node (lf 120407060603027) (lf 8412697181293080428596) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369674947) (lf 1080990369036763226) (lf 15369674947) (lf 15369674947)) (node (lf 131407411994831) (lf 1071938082557460500) (lf 131407411994831) (lf 131407411994831)) (lf 954873081225707592)) (node (node (lf 1324083581831888902) (lf 128655075131446) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8634004080183119200394) (lf 7674521149379438624776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438225983) (lf 7453277323980437848090) (lf 69826438225983) (lf 69826438225983)) (lf 1144039658134208523))) (node (node (node (lf 80999653353768227677749252) (lf 15436316700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 16643981376) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 999873891047030792) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178857) (lf 7305703380186586021930) (lf 3178857) (lf 3178857))) (node (node (lf 12013756563) (lf 8855464070661142249516) (lf 12013756563) (lf 12013756563)) (node (lf 34088820293658) (lf 8634058127770183745620) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778798116) (lf 8191327223218675843084) (lf 6778798116) (lf 6778798116)) (lf 1053941277911760948)) (node (node (lf 17594132365324) (lf 9150666023434607001652) (lf 17594132365324) (lf 17594132365324)) (node (lf 1026937276964864132) (lf 17047535742) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 62129454063665) (lf 792716001010810902) (lf 62129454063665) (lf 62129454063665)) (lf 116557561380948)) (node (node (lf 12349472934) (lf 102260353269818) (lf 12349472934) (lf 12349472934)) (node (lf 5436465223) (lf 720650709586149384) (lf 5436465223) (lf 5436465223)) (node (lf 2040049) (lf 7969741125347505913888) (lf 2040049) (lf 2040049)) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 286731) (lf 8855211860285916020764) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1116994970222854202) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7453205256490795139080) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 792721502327144480) (lf 3318163) (lf 3318163))) (node (node (lf 95118293082253) (lf 1035953269090582556) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 131956831289408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603593) (lf 7010429357724455305228) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309935) (lf 7453340383171314171946) (lf 3309935) (lf 3309935))) (node (node (lf 3557007381) (lf 9372026947921477763116) (lf 3557007381) (lf 3557007381)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 127008828350631) (lf 7453160227091591118868) (lf 127008828350631) (lf 127008828350631)) (lf 1116991672963498036)) (node (node (lf 720662262378037388) (lf 837769592020877366) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520195) (lf 139654083887216) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507191877809) (lf 6494019608349008805910) (lf 132507191877809) (lf 132507191877809)) (lf 1080980468130512980))) (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 8412697184591615311930) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535523156041) (lf 7453232278088559411208) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227927) (lf 7969903254934091546656) (lf 3227927) (lf 3227927))) (node (node (lf 647199) (lf 819749694476828716) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 1144024264971305032) (lf 12148170915) (lf 12148170915)) (node (lf 136354006204616) (lf 6493947545257412608012) (lf 136354006204616) (lf 136354006204616)) (node (lf 981870490002604060) (lf 891817192172601406) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 1237015) (lf 1053941275965259828) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 14630469718) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030076604459) (lf 720657311219318804) (lf 61030076604459) (lf 61030076604459)) (lf 954865384912748602)) (node (node (lf 2214830097) (lf 1116992771199598646) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 5534653800828964536328) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255098540210) (lf 7453376400973216923670) (lf 135255098540210) (lf 135255098540210)) (lf 126458468065370))) (node (node (node (lf 188423) (lf 1116978477548437532) (lf 188423) (lf 188423)) (node (lf 26391299260428) (lf 9150666026733141884986) (lf 26391299260428) (lf 26391299260428)) (node (lf 8855378520966094717072) (lf 972878683709308936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162411) (lf 101166881308708) (lf 3162411) (lf 3162411))) (node (node (lf 2214731785) (lf 11543248940) (lf 2214731785) (lf 2214731785)) (node (lf 101167217918100) (lf 9150639012831959007304) (lf 101167217918100) (lf 101167217918100)) (node (lf 69825364451415) (lf 891789696731217932) (lf 69825364451415) (lf 69825364451415)) (node (lf 11543830572) (lf 114361558171728) (lf 11543830572) (lf 11543830572))) (node (node (lf 5972860937) (lf 8855392017465150701620) (lf 5972860937) (lf 5972860937)) (node (lf 1859779) (lf 1144050653250650198) (lf 1859779) (lf 1859779)) (node (lf 69826438324303) (lf 7453376399873705295892) (lf 69826438324303) (lf 69826438324303)) (lf 5771886603)) (node (node (lf 12013887651) (lf 126456051712054) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 7969660047360073564168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440295513) (lf 7010483408616565243930) (lf 66528440295513) (lf 66528440295513)) (lf 16643981319))) (node (node (node (lf 352267) (lf 126454306881564) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 136347495612480) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 7674755336560062316552) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260743) (lf 122052770775076) (lf 3260743) (lf 3260743))) (node (node (lf 1204243) (lf 11543429164) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 909828289194442764) (lf 15369789603) (lf 15369789603)) (node (lf 900818890849321012) (lf 7969930297422576746566) (lf 900818890849321012) (lf 900818890849321012))) (node (node (lf 981886983818403978) (lf 128654940913716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14295834757) (lf 9150666044325327929434) (lf 14295834757) (lf 14295834757)) (node (lf 140203773452463) (lf 720658406167543830) (lf 140203773452463) (lf 140203773452463)) (lf 13422911560)) (node (node (lf 15503515811) (lf 8855464076158700388406) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 5903651732698609958920) (lf 44535388921869) (lf 44535388921869)) (node (lf 572022031244836926) (lf 7453340374375221149722) (lf 572022031244836926) (lf 572022031244836926)) (lf 139653412872318)))) (node (node (node (node (lf 1138821) (lf 7379508363183486566428) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 8633977048683239768122) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 720650714149552136) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 909828290536620064) (lf 3326217) (lf 3326217))) (node (node (lf 112711552835717) (lf 1080990364876013596) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 1117024657037197376) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 666609717644263436) (lf 5973401673) (lf 5973401673)) (node (lf 774704907143184412) (lf 7674755355251759988778) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 99516339626131) (lf 9150404814656219037748) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816283967642) (lf 9150611997831264501844) (lf 102816283967642) (lf 102816283967642)) (node (lf 1108016365720846502) (lf 6272586620770541846548) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064886784054)) (node (node (lf 87971467526284) (lf 1035930181090885686) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035937878814244998) (lf 1117019166726881380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931)) (lf 704523))) (node (node (node (lf 872488965) (lf 9371765730346996776988) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 128655343566906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396576851988690042896) (lf 828755799051681800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195163) (lf 936836690403262496) (lf 3195163) (lf 3195163))) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 128656283091016) (lf 12282388627) (lf 12282388627)) (node (lf 51683154083866) (lf 7453178237092054122508) (lf 51683154083866) (lf 51683154083866)) (node (lf 1026906486276390940) (lf 1071961177267748926) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 84023517546408279781031942) (lf 109963242962996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650796044462) (lf 15704342614) (lf 139650796044462) (lf 139650796044462)) (node (lf 58830449360938) (lf 828755799856988180) (lf 58830449360938) (lf 58830449360938)) (lf 12483387450)) (node (node (lf 10805805200) (lf 9371846809433940754486) (lf 10805805200) (lf 10805805200)) (node (lf 119311039013063) (lf 6493884492663606050824) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147447) (lf 7969903249436533407766) (lf 8121147447) (lf 8121147447)) (lf 1144034161448697946))) (node (node (node (lf 1237127) (lf 9371846795140289593372) (lf 1237127) (lf 1237127)) (node (lf 96768634470540) (lf 1026930672914726976) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 7305766411889671651336) (lf 1728595) (lf 1728595)) (node (lf 3309867) (lf 972874282441244708) (lf 3309867) (lf 3309867))) (node (node (lf 5436088337) (lf 1116987273641459756) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 9372062992111659581512) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 828755799320117260) (lf 140202699612367) (lf 140202699612367)) (node (lf 126455381057580) (lf 1071975470918910040) (lf 126455381057580) (lf 126455381057580))) (node (node (lf 1269787) (lf 1026919677798563892) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735787) (lf 7674755343157132083220) (lf 140203907735787) (lf 140203907735787)) (lf 1138752)) (node (node (lf 55528894275619) (lf 119858981978166) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 5903633718300100444168) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121024600) (lf 7969714100451206758426) (lf 8121024600) (lf 8121024600)) (lf 17046683655))) (node (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1053962166686400576) (lf 11745452199) (lf 11745452199)) (node (lf 14564368595) (lf 8781559980984648679432) (lf 14564368595) (lf 14564368595)) (node (lf 3260747) (lf 909828290939273254) (lf 3260747) (lf 3260747))) (node (node (lf 10134659219) (lf 9150566939844758159404) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 9372062994310682837068) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442819) (lf 7969849200743446724620) (lf 15772442819) (lf 15772442819)) (node (lf 12080021511) (lf 972886378143219782) (lf 12080021511) (lf 12080021511))) (node (node (lf 18143888236565) (lf 1035953270701195316) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609349) (lf 128658162139236) (lf 15369609349) (lf 15369609349)) (node (lf 9372026984762365821102) (lf 7305631311597431685142) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1117002667811340360)) (node (node (lf 127005875298467) (lf 1117019163639873590) (lf 127005875298467) (lf 127005875298467)) (node (lf 5369339916) (lf 6493947543058389352456) (lf 5369339916) (lf 5369339916)) (node (lf 17114718399) (lf 909811794104107034) (lf 17114718399) (lf 17114718399)) (lf 1144042957541720170)))) (node (node (node (node (lf 1138823) (lf 8412526031313100505116) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 8412670162993851039802) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 855758700152127496) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 101165808025632) (lf 3260685) (lf 3260685))) (node (node (lf 7527046280383705464964) (lf 9150666010240467468316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 116561655005256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120901717) (lf 6272568601973985820684) (lf 8120901717) (lf 8120901717)) (node (lf 819740903416971292) (lf 8781559999676346351658) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 117108525670533) (lf 8855274923874838855732) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1117019165653139540) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870067985174806694) (lf 7453178241490100633620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12214255627)) (node (node (lf 2080595991) (lf 900819985864589366) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 9372026978707803340900) (lf 57729796874311) (lf 57729796874311)) (node (lf 679987) (lf 972878684648833046) (lf 679987) (lf 679987)) (lf 131950724382806))) (node (node (node (lf 9463472261) (lf 102265050841116) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1035953271103848506) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 8191120055436793167880) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195173) (lf 8781623044573571514400) (lf 3195173) (lf 3195173))) (node (node (lf 1433735) (lf 837764092986343468) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1035953272043372616) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 6272613637970259607564) (lf 122610245001371) (lf 122610245001371)) (node (lf 1080949681804935196) (lf 999907981276201030) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 2214780949) (lf 112162266251316) (lf 2214780949) (lf 2214780949)) (node (lf 4362584112) (lf 126459138834518) (lf 4362584112) (lf 4362584112)) (node (lf 130857656139978) (lf 855785094202769428) (lf 130857656139978) (lf 130857656139978)) (lf 1053944576715079738)) (node (node (lf 1319056) (lf 954863182332723254) (lf 1319056) (lf 1319056)) (node (lf 14027399305) (lf 8781280757807751200776) (lf 14027399305) (lf 14027399305)) (node (lf 17114800375) (lf 7969930271034297679894) (lf 17114800375) (lf 17114800375)) (lf 1884295))) (node (node (node (lf 1140924421) (lf 8412670146501176623132) (lf 1140924421) (lf 1140924421)) (node (lf 3288719399) (lf 116554004594752) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8191210127429340741640) (lf 14698586323) (lf 14698586323)) (node (lf 3211583) (lf 118759604551716) (lf 3211583) (lf 3211583))) (node (node (lf 11879456909) (lf 112161729380396) (lf 11879456909) (lf 11879456909)) (node (lf 531458844581478422) (lf 8634031101774372962380) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 17047478478) (lf 7969759128750899150860) (lf 17047478478) (lf 17047478478)) (node (lf 1116987274916986924) (lf 7969885257028256448574) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 85232590957989897477251082) (lf 1116991671688151092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369576643) (lf 8855464095949909688410) (lf 15369576643) (lf 15369576643)) (node (lf 132507192058063) (lf 8781559987581718446100) (lf 132507192058063) (lf 132507192058063)) (lf 131950724382784)) (node (node (lf 10773132750418740527108) (lf 9371927874227233570870) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314800843) (lf 7010438362724686807048) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905708208312) (lf 7453232287984164061210) (lf 136905708208312) (lf 136905708208312)) (lf 126459139121252))) (node (node (node (lf 42333143965709) (lf 8855419025868775440412) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452263) (lf 1884224) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 8191327221019652587528) (lf 118761551708308) (lf 118761551708308)) (node (lf 3342673) (lf 909818391173873702) (lf 3342673) (lf 3342673))) (node (node (lf 10403111059) (lf 131952938975276) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1117009263874195540) (lf 1531963) (lf 1531963)) (node (lf 57731139264549) (lf 7969903243938975268876) (lf 57731139264549) (lf 57731139264549)) (node (lf 1026919680147488820) (lf 972891875701358672) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 17594132414484) (lf 1144040761269927988) (lf 17594132414484) (lf 17594132414484)) (node (lf 1026932878649868420) (lf 15705358442) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 62129856913489) (lf 720658410730946582) (lf 62129856913489) (lf 62129856913489)) (lf 13691347020)) (node (node (lf 12416508041) (lf 9372062982216054931510) (lf 12416508041) (lf 12416508041)) (node (lf 14027432077) (lf 7453178234893030866952) (lf 14027432077) (lf 14027432077)) (node (lf 1148553160883421374) (lf 972865486348124192) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1144050654123114616)))) (node (node (node (node (lf 1204363) (lf 9150395794262824747036) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 12482953274) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 1071931485487136776) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 7674737335355692335136) (lf 3244303) (lf 3244303))) (node (node (lf 90119) (lf 98967589650476) (lf 90119) (lf 90119)) (node (lf 3959873587) (lf 9371900862525073948744) (lf 3959873587) (lf 3959873587)) (node (lf 14564360392) (lf 675616916899020812) (lf 14564360392) (lf 14564360392)) (node (lf 900805696709787676) (lf 7453340386469849055280) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 954848892909928580) (lf 954862082686713908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608856825886) (lf 9371999948313946046548) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66528037642313) (lf 7010483405318030360596) (lf 66528037642313) (lf 66528037642313)) (lf 1116992772475125814)) (node (node (lf 6375596055) (lf 12214337590) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1144046262183510128) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603)) (lf 14630838362))) (node (node (node (lf 1155205) (lf 954848888547180572) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1080990366889279546) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 855785093397463048) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227943) (lf 855777391849848868) (lf 3227943) (lf 3227943))) (node (node (lf 1187857) (lf 9371783753541599313964) (lf 1187857) (lf 1187857)) (node (lf 3557064724) (lf 1080990367828803656) (lf 3557064724) (lf 3557064724)) (node (lf 122060489179290) (lf 7453205258689818394636) (lf 122060489179290) (lf 122060489179290)) (node (lf 837764098019508268) (lf 972888582535184458) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 5972959255) (lf 116560312827956) (lf 5972959255) (lf 5972959255)) (node (lf 5033746499) (lf 1117021358502264918) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 972878684514615316) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1116994971498381370)) (node (node (lf 3422904355) (lf 9150539923744552026166) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 828743704423596040) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 972859989864153110) (lf 17114783927) (lf 17114783927)) (lf 15704342539))) (node (node (node (lf 900799099506311300) (lf 9371900838335818137628) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1144030862041055296) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 7969885227341442498568) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 936859778536783908) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 8412670155297269645356) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 1117004865827684428) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181459523) (lf 7305703363693911605260) (lf 7181459523) (lf 7181459523)) (node (lf 837768496066019380) (lf 8191327250706466537534) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 120409073885339) (lf 8634058110177997701172) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295867593) (lf 1117019166055792730) (lf 14295867593) (lf 14295867593)) (node (lf 131407411994799) (lf 5903651740395191353366) (lf 131407411994799) (lf 131407411994799)) (lf 109960491614280)) (node (node (lf 1324087980348203014) (lf 131953610063926) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8634058124478226456714) (lf 7969669054559328321544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826908110942) (lf 891813891624452122) (lf 69826908110942) (lf 69826908110942)) (lf 128658296627306))) (node (node (node (lf 81000833945388945089052676) (lf 128653330300956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 17046683712) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211625) (lf 7453277332776530870314) (lf 3211625) (lf 3211625))) (node (node (lf 14161240211) (lf 1080990365949755436) (lf 14161240211) (lf 14161240211)) (node (lf 34088820228122) (lf 125358553464916) (lf 34088820228122) (lf 34088820228122)) (node (lf 6980149284) (lf 5903633724897170210836) (lf 6980149284) (lf 6980149284)) (lf 1053941278180196404)) (node (node (lf 88521223397525) (lf 9372026952319524274228) (lf 88521223397525) (lf 88521223397525)) (node (lf 47834057990211) (lf 131957099724906) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129789796400) (lf 909809593067274262) (lf 62129789796400) (lf 62129789796400)) (lf 14227767303)) (node (node (lf 11812520072) (lf 12482773050) (lf 11812520072) (lf 11812520072)) (node (lf 6376005711) (lf 6125039683181291503624) (lf 6376005711) (lf 6376005711)) (node (lf 17047683312) (lf 7010528447911373914144) (lf 17047683312) (lf 17047683312)) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p26206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77e31781df084e39ac7348c271bae333412c806705f20324017823b042e193c33d861900fa05b40b88658884f0b3c8058d6283bf18bc316862f084e01940ef8e6b1cd2309c6c28ccd04b20be4064802f0476085c327867b0c3201f409e816d0cb306cc6fd41df80ca012413181df0c4e39fa1c8c0530721077e131804900ca077c313c2f9037a186e10c864b0d1218fc7b241df84c6066403284a91b1230d466a80c903be03240a08e91027a38040178e930cb23a4c31382630092066403281b302da186c7ed83fb08120ffc7468e8f0bf6038c1d7844a8c371314054861b0bf61a2c4ef8611050201f232cc0c91159077e0ef84d08c4f03ac1318049033201944c183210cb21974344867b0c4e188c09784c50151260e13184c9098e3f6a456c263115a3f6c26489e2915b131c4f1462f9ce63a7c7438ced04ae08ec7c24427a01e109c316cdd71bba32bc6ec804904c6018c11d8fae884f403c0328199201a06640328263084e39fc6c682f9037a03ac30ec1590c173ee410c41df80920fec0ef442784c6066403288ad084e182c4eb898901d604f470081b3036e05b4058815509ae18bc2ec868d0cae0c82305cc3505f20c344c1442784c601240cc8065066a2624075899d186a335470080c9005e06cc0db816d01c6055474786310c5e18b4344868d0d16182c30e861100b202a4213807e933b098c024819900ca0be47e1498984c601240328d8919360be47b2823b1f22085a456c989097e26742fd89d30502093c456500fa01e375c1678d62a01f01940cc900b201b39ac7348d85199a096417c80eb0476056410b8fb99f7218ca805c19900ca012413182cf1b1a2f6c6c48c9b01920be40de802f0476086432586490c9e1a24346867b0c161874329861900b202a4143828500fa02040d4839307f615d421583e51ae236b40718446a01319ec32e49d784c601240cc8f7513ae3d927e1cf6502b23f0c32149d78c7e1a2432c4989897e26744eb8317061a2622803ce6f059e364a339c65f0ce54016344863f03b9400e013837aa00303c40154fff853a16627cecf9d04313c6601d8f189ffb09cc2b94ffb8b6217827fcc41d0a2d3fde02481dc8c4318840544ff581ca104405e4ff388aa3c4a418c41301792086410831910613fc60dc81da9fdf0a3405e4fed8cc218227f5c16d035d3f4619f8fd083bf077c0544fe984ba3d927f3c6630cd71a343354fe580de099c05e43df80e20f7a7f1c0d701793f8614980bc9fbf035c7ee43e380e20f8a7eec05104d202f27edc19900ca03ac1678f769fb316d42cc4fd7805e0202218c67508613f5621f80bc8c4b18940544fd38152186c345860900b13f4629383c69f9f186c0544f679ece07727e5cfcb01513f360968a249eeb0be418e41df9eea077a7e5c6210cb71a1432d4f6d801602a47b686009f9319ec3274fc781de04ce02781329f8b03bc7d14fc38cf618d27e0c61d01513efe7cb861484270be41094fbd84d60cba7ddc06704253ee6342864c9f6f193c33d86189f6b114c24b84669f67188c0544fb1826e0af279bc29d0579191e3238f3705093ebe0de8f939f263d927d6c29f06360bf27b0c0d51ec13eae14e82fc9f53114c2cc4fa7882a02f27d2c0d31f113e8e02782dd02613e8614e82ba9f3f08547cec0a91eda19227cdc68b0c8d3e66344863e9f2f1a243054f77808e02a47bb812e9f2b038c0db4f7d8c923df414346678072199a309c68d0c253d8e7b182869f0b019c02481bd1f0a3e4e10a8f918c7a3e3e34686489eeb3dd431f4f8d80923e127c5c19102e202a403f861b0d1618427c4c06b006e024a401c8031032074c443461f8c3e02a2332c6890cc93e1e02782dd02693e160de81dc9f070cfc24083829f0302f400f81329eff01f414286131efb1a343294f7b80e2103c05e4f798d12189a7bbc6271eeb1a2430f4f6180d606147b04f738d0a18ca7b8c68b0c753dbe346862e8cc31a2c3304f6d8d1a18727b5c6330d0a19ba0b3c06d02cd3cb60388f2c8c0f181c3214f6989ba14a27b3c6430152181c311416b80da05aa7b2c1bd03b505ae07b816a9ec702a4328868b0c353d8601e80929ebf16ac2f04f5d80da05aa7adc5ab0b953d6628f85c8838b070c0e285a69eaf16ac2f14f5584f60cda7a9c2a305893d461978f4f8176135a7a6c5b30bc53d2e09682d49e930c2c18682b1045d3d1e2d38f45804a009c2794f43839209cc117444d84de08ba221c443016211327a0c5b306320b4a79fc4871e7b11442324f3b8022009c1ba4f1f86923c7a79cc071082e0d241f14c719e7231c41cb8c5e9e73318c63a839b18b93cde34586508a0f014c2d3850707213cd605881b098c70e841ca8c628717014c1c54667809a036c02f46298cce1a143144f33854a0b0a798c0b5017200aa797c053082e0e2a796c41907c53cae02680e30776017a794c42101793c9e2dc85d69e4b036c0d84f23809a0ee402f4f2181c20a5a78fc071082e0f6a78ec41309a93c5e03883431e2d3c6e208805307520d041c64f19809a037c1db805e9e2f0fc420783da9e2b10441d8838a9e270f042564f11838208b2787c3c10a593c361e084b29e1716b424885cc9e1303fc0b24f07960a12245984f058b5e1732781c45908b600aa780c5cd0b220aea77fc29f062a0bea77ec1c104de07c277dc2810481) (q (ReplayFast.packedGroup 6 0x68c03381bb067218aa0eec21701520774737462f868e0d142d341dd85ba109c6c28d2b03ba04e4613460d84f217bc1984217842e309c30684271a55183609c81351b090cf614d82ba842f02a40eec04d01aa01ac12a8e3b1cee08e40dd862f042a3e3c3298659050d02a6054821703ba377473f8e9f037a097c17c82cd06790ba60b9899c83bb077410b860d05d23a1c66a8e01066a37640b88e4304ae031401a823f1cb11836054821705d2077466a82cd0c8230d44c4860d1c85194607184448c1b00bc06286070c1a01647b886510c7a184c12b823f0d0e0a1c4ebc42d07d1262612b82cd13ad195e22984648c83390c0628257006a06e411f81e10c7a184c03e816d1e49181623a849e85d3085c0de825703ba02a416682e9195e08ec10a864b1f32193a174c1bd04ae0ba410c821505f208ec67641dd842e02a4166865703ba181461a8e750c4f38040a18d31027a3f1c6c44605842e095c0ee80a9059a06f473a86050c9e18f47c78627042918160de8257059a193c31e8f8f04320be45fb83219b96050c09e8d171f8e358a0eec21701520b3432b831d042e02a416681dd1c023a1c069803700be376403280cd03220cd412b80491c8606e40f086410c0e196c7d9832107f618142ec84d71d2507764c481dd1bcd267607481da931306f412b864f0c7a3e3c10c821505f2189a32bce9f1bba39fc12f82f9037a0cf610c82e98c963e640f042e185c2167c174431d81a606da10bc0a9059a375c7398e691cd60be412f831d199a08ec06282170c9a3f2432d86190cba0cd46fd833d184e00bc4ce807c867b33340628e690476375c7928e3b02da06ec19e431d9bae39cc0cc8e6904be0be473580a9059a39d46fd8335063a195c7c789889ceb03540db48ad834222b2315c2550c550cf612f833c9cb3018c7bf4c8b80923d9a631c0c31f15076e12f81da8427019c109468d80d23f42345c4051f051a260298ff48d0f018c7eb468584ba3e12340c3a318c50166022805882a701940a9408180c6020210ac06704290556032815482b301940ac438180960e0203ec06300f90f1603483c48707012c1c1415780ca055a0f0c04903c104be023812e878701a41e1407f80c601fa10cc06704310f1e03483c6842f019c10b46398d1218e233dc68b1f9d197e32f86808cef197c33b46798cf61a1a31bc6850cf1180634686008c071a3431b400b8c06002a300c6010015197617c819904be0c72327c0491fd119260378f42889b01bc22643db80e20f6a04cc06b0131025e035809687bb01c41ee43e180e20f820f8c05103e108d60378234845b01bc116422f80de08ba118c06f0461191e0378f10846701bc119438d80a60e3202fc04d00bd02560358094812701ac049464380da3c220b2c06d02c9058e036816282d301b40b4438f80a60e3a31fc3491e5d18ee0288efc8c5f15e42be8e791cea09e47d3462b8c8e0852311c4ef0055186e07781308c170fdc2234131809e04c2054c135015118161ff84091d1e0ec474644c5809218ba214c0e701de076c1bfc37f02e205bc645437f997e05cc691433d80ce0be410c864f0cf618640ed800100f907760de806704b2375411c81dd04290a16707816f1a75077632586890c7e0772131c2150c9e19ec30c8feb00f9077e11d8239199104d6027813483b7019c0cc82f90c16054a054c1df0cba02a46ee8e6b1cfe3634032819905f203ac13181bd059e0864324864f0d1a19ec32b86351eea054c0d4816d1e4a380a054c259050a131430d8dd91b123354032819901d60b3c72180c5009201340dc823f006a076c321863b0cf61a2c31186050c3218ac32880a9001602040978287067a0dfc2148e8d1e2a3a3a30dc25900ce06f430d8d6305f208644c1c64b0d1218fc7c6461b859e06f4033804904b2186c657823b1f25186e16781bd00ce012412c82f90c35131612c8e691bae3614666806703320be4075823b042e193c33d863502a605b40b88f251bf50a1612c804d01a600dc1428049130637646c4806503320b3c02f84c51c02033409f8e9107760ecc7218e8f1d1a06e41fe8f66898b0134069803700be03ac02489d7098a190c068867b1d1e18ac79583b1025e3a4423f8e8c898b03ac032804913ae190c33d86230c5618d4054812f07f606cc0b68155095213142688e9293af01247f88e42930709644c18d63059e06f403380491eca18fc344864b042a08e46ea4983837a019c12c82f90432192c344863f037a0776024825903b90a166eb82850cb30344319cf191ce90a166c280eb033239a417c806704b20a140b681530c661a143268982850b034c12c8f89131208dc324868d0ca60a1419a865883bf077c32ece731d3e3a1c12b8f850c4f08e472c461d80ca18720efc1df0c4e39ac7348c271bae19746c249d38bb2134a4cec16d036526260338983843206ec71d465d81d6066417c806704b219740a9816d027a37ec06a81ae915b22b47bb812f099218ac8048322915b131c2628fcb0645197603386330d0a193410b813d027208dc6fd8f611a55189e0ef804904c6189c1678d631b12019417c81bd043218be802864a8c5b176426a462784c601243138bf71bb2358c03381bd027a3d946e5863f02721a2468b864b1ec208dc10a462784c6012403286271b1230d409e8e01027234c4213c1850365) (ReplayFast.packedGroup 6 0x9740de804900ce01ac4c48f66983326747e38bda933b06f412e82f90432193432d80eb059e076c0d4865c850b301c0c88bc31cbe04dc60c899c83bb0d340188d7f04ba0a140fc898303ba01ac67340d1997e03446fa41dd81ba07e40ee498384ba06f44c18ea89a5734ec70781451d7d077601c805f04ba383c0c881dc99cf37b467342858312037412e81f9050a09ac69a837f1a5534d612e81bd0092383c0c88d8c850b0a1469a4d8581d60b3c456861c9a573774673460998ce07e475e434d8c12309c6668dfb028604f46958fc71b090d2e1a6834b0b4d39e6033825f05f23e72737d0071d5139ae2218091052d39a631783749ccb030c6734e6199ce030c707499d98a226745e14e5f978605bc6034e5984da02f272ac2a3058538ee0fc8e829c0708dc700c03f012537be7df807e93070be44c1821898332f6c6218fc51bb22f0c17b80e91cb108560b88215183137b66ee81711c1d377610a8e549bb309ac16e832a8a9f153c29d4dd78b0e0a5a6eac191032e35c26d9c0f9061d078612e81bd00ce01240f04d8d809a019c0358fa5017a08dc1fd8f9e9b132fdc6bfc1f91bc1358e1668130885f192c0988f99085d34d675481bd03b603a469d4d31809e02f2670c19903223862666c031187303840db46778176111233ac32f0ca70cc4155830e8c1318247374641823e049407982c28c5715c42b7861589d214f22a8c551017918260fc8030898b04cc013838a885f0b3432744278c5e0de2054c42101510ece13c8f288763138c29e431d89d2144a131c341083a0e2a0eec1dd009a019c0248d9301de04c4166864f0c0e3ecc1fd80bd04f23b04200840b1d7a0ec475841dd837a019c09f8ebf07660eec7588e3b1d7902a62fa8e5e806307f401880a903ba39aa10ac23d0c81077673f8ce11c9a034611e8684815300c406880a903ba37640de8257195e08ec26241df882219520eec0cd03be33540b881dd006a390a0eec2571c8606e411f81dc8153034412b8031015237646578dcb037a08ec06282150c963f247cb8619063a2fdc01780590d0e379c216826301c637b218ecf251baa05b432040a981a2095c0248031015218ac66a8e01018a0c7461a842700ca065c7ca8cd5005e3a3c30a867b0c1210bc02c461587f610041ff8e97199a3a4a213cf871b110c7606282571e4a390c0b681b9047e00d40eec07d1bde1852068c1dd1cd100c605480d1006230e418e84271c0510ce11b8684884f050c09e8d351f8a363218ecf87084e363409c8d34806303440548031186a0c746988fc51b12109c09e8e00885f0e9474a442b853a0bea18ecf8702723622018c0d1015218ac21580310c5607740548433085e00f406c8685046e194a018c0d1015218ac215831d0c5607740548031086519561a0838a8063064405f81bd009210bc7e2813d1b5a00c46bf443180520dda18ec0d1015218ac18e842b97ee050c68b8fc5027a358a1fec29f05f90c7631581dd015210cc18e8011007a3e8c0a1813d1a0d00c612a8067047200c410a8de70c963e3c7cb8fc10856016218ec31d1f8a0ff409e8db287fb3f140c880cd037a012412a806700d604f46d683a50afa379c11b809707ca10c41fd83fd0802369c33b8db4863b068c18e442f828604f47c38d06863b19d434240d19e320342143c2570af20a1a068c0a901a239ac750806b009a034c32a8ddd00ca39fc12e8049006e017c1c9831d1c0606440678685046e025c1f2867b085d19561fd8401017a09e475140d18152375c7348e8f01a237640328257009200dc069804d00d6017c1c98e951c8615f432a8237012e0f940db8e0103223984218c67b086139861fd8401017a09e474b46558372095c143c2870caa37be7cc8ff69baf39846eb8ded037a03446f78dd50afa3a32730c0550865397e13c85708ceb08dc73c44338c5607740548675086602bc06980d918ce00f40668191037a012412a80671cbe07867d986071f92078272fcfc517b603ac0c881bd04aa0ffc2008c6b18de17d473082cd0c9e18f47c78e5e9cc30ccc17b830f1cb20a94159816d0239397e72f8214886702a40ee862b0cea10cc0ff4e5f847230624c4c3fb07fa100462d8c6f0cef014c4c444339f8a00f402f843307761a1411c8d7f027e3982219c393037a09547c680cd04aa18f43228f8f0cee085411b8239012e399472f83e50afa10ca262c4c504293a3611c8de69cef0ebc268838b0696130233ac1bd04aa39dc10a8239046e19d460c4e798312024a33ac1a30ce939de12a89829ce70d041c84217837a3dc47cd81e183c20864166821684c7032412a8067047600bc131462b8c5601540ff4e5982a63ee410c46339c4a10041ff8e2b0bea38a2315c1dd0152396431580d1018a18cc5d9462b862618aa72cc1dd1cea37d411c86849c770ff46454cf5817e06da0efc1df0d0918ce78c8cf48c5706f419c80670c6618ac11d8cc89bcf09547be82148ceb06247d2442f8cea10ba666c5f509ad262613c80bc842f0bdc19541dd83ba37ec0548217184e39bc0a18d2b1f8a04f46c2465981b2194e1fb80968c170364305421783ba085a320c035037601f47db8214842f085c6fd463380ce08e40dd862a842f033412a8e3b1cee08e40dd82151f1e194c319828683bb02a40ee8ccd0626085c71d46338afa18ca10bc0c50476))) (q (q (ReplayFast.packedGroup 6 0x362439083170e1d362618a8d6386361d6a65dc02f035b100c0d64c8780d601b46b18c871a3e05cc65d4d639ac6371a6c2c06b00da371465481751a2135fe22583f89acb007c0984d639a2605d46554c8782de05c46434cc182e633026b0c03f012d355e10682fa838f071c0e485a69aa7169c0e4830e9aa3100c19f83831fce0f1a6a7c0e50891101e203833f0705351e18281629a8b038405e4d3b8a3a146455f4d3588a612ba695c4dd09f9348e67380bd00da0c3a16bc281066d0b46168859105ad341e11d807d1f6e3eea67ac19701d6054a673c06f04e202f2670c0fd1eb933360dd823d1f7531be2758c698b82169a633c0f702610fbe03d83ee983308342a18e8a97ef13242a385de93a702440c7499d85e60b12092c0f102c504860928011024126262a185e0930709c419848ad884215c2418c09104a50df62ca84fc86e70dcc00a837c8d13036404b467b807e0fd41a183748cbb115c23b465b8b2a13e2327c2a5061d12d626384b48c9b0c5c17f464b80c6019c1214639812218ce0af818c8c5b16ac1fd462985360c6416a46278b421402311c225061d187624484668c33150c296460987a612ea2f7c15f0979142614c82bc8a07139c01544d98b561732262c271065d111e233858f0b9910ce2c684f8885f115c25d442985163f82205c5ad0b990fee24285cc8777046416442438502090a1d7c10d02f50d3624485cc8643089429c42e989c6140216cc22506110a1614e8300843316a42e642178be60c2a10ac4dd0a5d078622984b283bb01a4203867a83b701ac06a80bc83430d041d5838a833b00fc04a41998332065c0ed4199833235840cf8de8833306740cc81a11ac9076e0cd81991b4906b619f839f07023fb402c41a781c620c20b3c04709021a2c314812e81db13a429b40d1806e0252067c4e90add032e078817f02c5015e0b1816701fe12ea018c03100ae38ec61a8c390c4d015e018834d01da02fc06780c70196015c06081b71c4a32fc7078dcb04ba06f406881a71ae23f14077842e834f085470c826b0b1210a2068cdcb1832348c0688e191f4636cc6ec40d181d20be40ed821902da041c32586391bea380c0eb40cf806236240f080ed069a00c406781dd034e310c076834d130606b473280d0835b03b405f803900be00c41a6826b0d0a08dc04b843b052d069e05f825d037a07e460380c3035a069c5d9821717b63f140778c5105f20864326865b1ac6197210bc1f9027e26746348c5104d60ed442185891cd5077612e81bd050a07e40ee83bb1a55077605f805f006e3982067c0ed00620774067860883bb00c40ee81e199ea03b20eece0f03f2301a076c1dd199a0c8466681dd069a00c417480ed05b2102c7e38dd504d6039412e8433029204f46d78db1042e078430883fb081a10246da8da70b0e1a241d78297088e01ac11b83e50d0e326a219cdd504d6039471481e1081a38ac2c3842988660a5a205cfc7082609ac6ea8429029204f46d781e1064617d46da840b1cee369a214cd710c9e0504713841309ae17d4715840b1cee387216cc031069a077466680ed05d20b64214442f9c320be4217821888533f1c67080e504ba06f402484c505f239e410c83fb1f9218642148149027a36bc6d8840d081236d46d3826d0b0e1a241d7806b088e326c1f2802f02e201fa214c2f904ba06f402480671ae2361471442d9999a00c41a681dd01da0b64174431d8ae20c742b7431f89e2188a16ccfc70826338412e81bd098a0be410c864d1ee6196c16c83230bb20c7c0d4815707ff12a426843238826135a16cc1bd04ba0be410c864d0cb635c407582cf0c3a0c8c25489d281db03b417482d91f8e09ac6ea83ff027a17bc0f043ff84d60ffc0f042d985d23f1c076825d037a3754327826b085204f46c98bf70bea0cc419782d9061d10a61fd8dd504d635c431980eb065e136417b842881db03b417444018a0614242d340ed9f8e338412e81bd0092019c26282f91cf203b42f780eb027a0b3c30e88ad1c5103b60de825d098a0be410c864d1ee633840248e790986100431681a903b6055c07684ac8c5b06f412e82f90432193432d83fb1ae203ac167861d064612a431644c59c3204f46d0440184ba06f402482f91cf208641fd864d1ee6196c32e831f059e17646b884d9095205640ab84c101ce05b40b88457023e00f464d42e9983231bc2008f8704ba06f40248ce118ce39e41fd82f901ca306402784c502860ba465f8ce700d638a405e840d04da38aa262cce118ce39e41fd82f91832348c0a48d5119ce26241d784c499cf04cc26880e7085312a430e4401809206f412e8c6f18323e1c6708c67080239e21ffce2507fe38a2200c3fb1832013c214814305d2389465f840100d6035c72c8e2a88530fec60c804f1a9e10046ab813304da007c7f1842898df34ec0a18e0e98cf35140a18e18983330646b881431a0d306609c813d1a4508560de825d05f208643258f9904292fde6d684011b6926266a28d531a8e06642048e788c9f09ac0f045ef9b5a0ffc6d84215859e193a0eec34d04ba06f40188ccd03ba2fdc603828518862fdc10a8191183231447e28bdb027e31a413581e107f617bc637840d081631ac73b8c5a8bdf09ac2c385ef0c5508566338c1918a209744c480d70429262612e81911312085610a8bb29313) (ReplayFast.packedGroup 6 0x2f160268f93181d2f0e09b80429783010c09b8bc08c7b18f47fb4bc187360e647c98f7697771534288468782ea05bc6584611808604e4021813b0086013409b8f93181501fe308807e8a2b02e4056851487373e4c1cd440785020cea1cdc39b0086101c0818f8a8c3f02e405683930a2b0fdc22244078736050c02143c580ce06f4300439b8086014c026804f17b23e4c09b8c04810308fc040404387360e4c05c80ad003a00345e0804306ea11d41e28399073e11146ac43c5809a0e4c00e800d06ea11d405c80ad1efe11145e240438e320e6c1c98ea1009a2f0428a804f008612045dc839f1a15010e5e5851517820e4c5dd839f17760f9420480b9015a013c6ac8d0b07e20fdc225819f1aaa323c19f8043080e3572021c0c100d2014469680b70086006c33186650cd6184c30f83c50d0e09742928237045e34ca5ddc04d07ca1024027804300322f145dc83f107ee2f0c19f868b0cc619ac1e184a909562eec0b28f93031d2f2e5e0804d07320e5c5e54bc180a6013462f8eef1a9235345e04eef8e320e6c1c98ea188ea128e2ea84a29a73083477f4c5f87260e6c28a84c3017202b4225844507e2127c23784bb0f1a1e7c26385fb0fa11c661c980b9015a014402687191f22112a62ecbbf1a720e6469e4719809a1c6462e8c5f1889317638c83991f011c66026805318821c64759439b8736014402681fe87370e6c1c980b9015a1624225439b80a60134777868107363a8462e439b87360e7463a4eef9e123bbc7504f0980a601346388c78991706f46454efd83a60afa77bc39d1ddf0e7c1cc8ef69dcf09747c64ea180a60e9a6adc15f1d41352e2df8efc98bf0e7c7634719874a3ae228acf8718be1c641cc839f0a2a1eda38cc7b70e321f241c980b9015a014c026878d1e96123426b8c791e12112c6384c5f8e321f246a580531ab63bbc77384250e321f24029804d0f02124c7c28c5e9ddf1c643e483931dde1e04249849d07263e6c3db4eef9a961c643e48d5b00a63b9e23a836b0f6214747738eee9dd7164415e4ee78e323e5c3e44d5b872602e40568053009a0074006844506ea11d47738d5b074e3172773c393017202b4222801d001a0dd423a8053009a317e1d38c5e9ab7014c0268680874f0e9c1d183a51ddd0e9e77383a71dd5352e029804d1ab62f046a58d491a9b0e946a64d4b9ab6352a7cbc48d0f19352e0298d4b072602e40568f969ab70e4c05c80ad1f5e0e641cf8d591ab63e5e2258f970f6d35762c18d5c9f5f01341c987191eca12945e34f9d89c214023ebc51d0fad318e0328c628a2b0e4c05c80ad073a3bdc28a8ef89f3702e405680531dda3b9c28ac51508953e5e05c85159e12135a288c5150b3614427c9c0ad036d3e462c48202997b3e446e4817319793e460ba816f19593e2e029804f1ade04e46904f8987a614da7c3c3930e3212920dcc1b904ad3c262de8f089f0b0e4c24e4f8383a613fa7c0c053009a31041cb8c4a9eff014c0268bcb072e2f02792c2f10bf23c92234c45108d13df6029804f009a2f8c1cb8bd89eef014c0268c0f072e3012095c12b02523db27bac3991d6d3d0e085846c8e333d0c38c4f718172135a7b2c78d091e1d9238cc7191eca013c6de878d1e9602b40db8f67827a38ca7b2c7190f1a3d947a5804f015a06dc0a48d749ecb1e3438c81411e953d862fc83309e97014c027804d18ee2f8423f8c60819f144c06785149e8702e4797c5f909ad3cae623813f17a93ca609b8bd49c5338a409e81431a0538a668e81391ad51e5609e8e148e3317e405c84d7009e17547928f290e3238a43ca4f29817202dc02980510b72144c28a85fd019d3c9605b8051009e0b842dd82e705560cba78ac3191e993c460af81889e13014c02885550a293bf6028804f064e0aac1754ec189c2144a754c5330a6a143212bc25719153a8e2d085a503953a86155830a84cb06e41328ff69d2f00dc069805e9d2b3cc41c6453f89d214fa683c0b1036d185e2ae84e90a1909561a183da80fb03a40b9815480070be411d800302a600040048254800718d47b98fc90c2e084c001807c82b312ac0ac425584aa341a097c19701d604ba749c3510b4d3a46020837706f611d41de4e8f81f604c26eccdd90a913a3609982ea9d173a2c083810b10ad3a2e40b810912813a0e0278f809cff14647ad4e7989ba13e273bc51d09f113ee27d858d0b9539ae2d585c88cb7196c15e4e65879a0fe2730c2a902260b2272fc091049d396e1ab83690055396600890029c930c6419c461580e201bc30a4e3b853e0c6c6ab4e2b80e201b425f4e29825a3662713c5190b95386618d8c189a2315042f04c859a3a34440b88c849c1f042c15e4e038b5e172a6fdcf0b0f2537d614d8ddc9bdb0a6c15e4de980d601b40c64ddd820e0af26ecc6791f6537560e98fa099e333c411e8e5a9a1f08f411c8cdc998b331411d8e48994f0834641c06f1a1e320c0b881731a35320e687806b00de320c0b78cb6994701ac037806d02a201ec6518ca7047232926e9c07100da364a6e8cdd10212041c3754dd18d26042c3514dc78b6a3d2a6dac4510916119a6d9c18d1b5f040c15e4dad89ba08346d3c3c10a5d3686035806d0315328e035806f00da328c6e8823b1ba5364e22b84c09b1b01ac03782509a1f01ac037806d194a370c0ba8d0e9b13)) (q (ReplayFast.packedGroup 6 0x25ec30c852f0b1a0d8449984931eb125ee4bf85ab0b9a12244aa4953877e081c251825912f6254c26c4d5d81ee0592251c4a31e72081c1df8d5d0a5a14bc2a084db1fc62c026aec4a31e72081c1df8d5d0a5a14bc2a084db1fc621f26aec3bf040e128c6ae810d0a5e164c2354fe581c6112a6aec4a31e72081c1df8fe51aba14b4297854109b63f8c4a14d5d9aba16a41a6c34d129935761df82071e723f9c6ae85f706260c9c48589690b5e0cdc29685790b953f9e296852f0a82136c7f189249fcb14bc29684db0a8225d47f1c5bd0a19128e581887f0946259a7d1cac51a8e3e8a7ebc41b0add21a624488689f97114c25684c7167d254e24489529f47081c1df8faf1f462c0c43f810d17022dbc5bf85191dd6172a6aec207077e3572562cd4700a63ce410383bf0bf22b1420d8fd71fb63f2c5be8fdb0c322de27e5c9671f962c0a7f0c14f06153f6e2708fc49faf17e410383bf1f6e2c0c5c18b4d08a63f462568fcf898e2cba7e5c87f169a0434229846a9f8b16e42864abf8a862afa7dcc54316f12c562a18b149a8f2d945624ba5898e3c525b2c41b086e1a06148858a874f0e9c3404b41898e2cb2149cb6508a60a4a562c053146f0d0c1f1494b8a3a3d6a251cb4d17022cbc22984a2928f11442514301842a258a029c30100a5251610a8a368e23094c13382350026048a180c301079602441298639051e3f9231cc01b016e08d2180c091079601c40af8639031612f407a85a506160c04006812286033e0412940538602014c38847b1928a252c30c89468e2312f42d08207077e2c0c28087b080a70c04388805292b339ac2e488958b5a2562388c4bd0b42081c1df87110a023e8a388c3bf097a168410385011a95014e18084bd00a6259c3888a79040e2d02149c895021a0a4a55ecabd15892d061e287e7945e0c5c5c14789846a02dc015471192ce113c2fc8b2f10fe128c5c043c5885628ba029c4bd08be16942d0859d089e0c2c02983c48d2b122420544a3821a1872149cb410c3a2e92029c221043a0f2c1038293094625f414984a307960f3c03883bf0d2a3edc1b7802b00a2014c28b87c30c321f9a34ac7bd0056023c7c280bc89470c9c2fc83cf00e20efc34a8b03042a1e243d8836f00561c442518f048f63085457f47898f123ee458746958bf20f2c1e78071077e1ec47d1836f00561f242518d470d293f0e0868dec8f631ef40158d23011e3e12149c3cb05261ec46914fbf89123c126a3c10d08cd1ec61df80431f7e1ec21e2c4bd0442117c1038967079e0efc10a83c506de258a1e2c071077e00ac1e283610dc520de2c984648527022c1494301829e081c1df83f51a8e0c047dd8837050a14bc7cd8a149f8309ec1294301877e081c48889670a5e16541804fbb850a28ba6a3c3cf00e2351c7dd80431f7f0d843b24fbb844205847dcc36f0055351e1e58d4685270a4c1294fb7842a2dc430c8b749f67081c7d7c3bf1a95351e1038071077e1ec47c28d469f4708542978aff10f63e6e2ca8f968f631ef410a87b09f2f043415e4f9389b614ba7c8c10d057d3e3618b83388dc7010c3714a45850a29123aec0430eb93e2e0e0826f0469058e00881629f0f02bc11a802502c5249e086846c8def1bf437b89269f0b0a3c1294d4b92c608544b34837850a20da6a3c21d01791aa637886a9075e1e02687c2711a8e006405e4941928208544a24cc588ce1ae62cb82bc8d2b17e46a586b91e0a1a524c0c4d9112925f6139856e8dfb14bc2ca84dd0602244a37bc9150c9a25ea1e2c6f7042a1bf212cc98112fa18644bc400384b2000a0cfcd0f1989059e0cf8166810300d4040404980920f120acc19b02b13e061358d44896b115425a421384be084a346c4030d191a2e025868a9eff03dc0994649854a0c22298c5310c91191e13786469b7736ec7b580969efb0d0c1ee4f7787be0f74014834f0bde08ca7b6c1f90b153dae00980151e9708bc05d83dc9e13164c2594ef782be12fa777c15f1d4312f42d2830e9b9f019403382849b7702bc058822f00520f726aec5410a593566210827301793556117826703fd35360af8bca9a930aac1714d33821636d2696c5190b9d342e2d885de9983168c2894cb18b4a0b9a64fc2a5061515b620d82730a6615b2343c6871982373a647ce29188d31d62d685b1174131c62638ff298bf146c28f8b8e95872b0c55ec54315790e9e1d38c708d030e9c63a868118f10e9e77b83a69583146c28c8ac081a3034c0684bd9844609425e5c45709792f162d3862f178713b40154bc1861e0cca226c1c108991f5e07f84b91eb91c6607b8fa28ad713bc1e885368ad315a405d856a8d630894125461f80ca03ac0cb8f6c8a2b122c2488b0689471e04244878c87370a6c2cc4043809e0134251839b008614547c98bce8a2b0e7c0278f931aed010e02784a30736010c08183930346187c1cc839f0a2a063c6dd804f017202b402980510896160c64f851102ea1ac228ac3930a2a1c6230fc0430946013c026861f174e05d40d18103031e1aa230fc04d0946013c30f87d68fc70f0c7b581548faf3df45ee4719809e0e641cf8dba8c23060404a44a397820e4c3088719008602e4056804d178604e45e284a30baa2f2c7c98c090fc61f5c1b58444979704e41c9805300a2144405c80ad009a3e4c60485830895) (ReplayFast.packedGroup 6 0x92a1e2cb550fd90c062e185a682c70d7c252891504b2081c1df81631f6e1f9c4b3416382c609641498f8b06da3ce410383bf0f1216742d085f70a2e0c4c1e28301085625121e2c3c512cd1e264bc82931f163ce41038071077e11dc1a181030f1207244278faf16ee3cdc4a2425982c609644af836d044202442e8c5d10bd701c478184770686044401545d180e20d0c23a802b02b6063212cc36b04b115b626384ac84b315b412c822102c6081c48a85d10bfe01c44af836d1e060efc1a1802b05660c2c2f58a268ba30884038816312be0db4781856d04b2081c1df8a170ba226f41598a279f26169a50bc22100e2257c1b68343142e00aa3b6c51f1eb5196e2d88639898e178a2b6c6390eda18e42b68259044201c40b1895f06da3c0c10e8f390bf217447eb89bd05660c2c2d38f45146e0cc231cc56d04b20884038816312be0db410383bf06be0d0c1f1802b0836285c31c85ff0f62196a50bc2b3061608742fc8331141f16ec17885d68cb7352c32d8f0513b926f6038894b868600aa48ac16307e20d0c1f1887188361a022b6c5fd0bf615b23b6c35f09491bde20d858a8adb0d7c2b64639970217a63b48aae84b308840b1895f00e21bdc781836b02c61db41108259060a0c1c0a7821d1e72081c1df86390bfe21c420d85e91d260f8a438c7b10bee16f40f8891310e11dbe0388477068640023b6c63904b2058c3b6465b91262b1c5ca8ba30a36041c32d476d860a17fc1a183e3083617dc2de8b7684b3058c103836b0bf609641df8215029e2d2459584b516e909662fd814f077e096237bc01102c918e6183814f02c6081c1df85f902ca03c423b85d10b4e136c2978259965e2d3425a8b82843703c408e416388ae12f412c8163029e081c1df836b04363eec10a8285145515b65c08b6f155e252c5c1421b877e1bda0b1c457097a096431c814f07960f3c1038071077e058c048815d06be1db410d81c70ada0dac12980bd0b7a0e2c07080dd01ca274c23a83a70ede0a14507476d86da1e222b6c0910c72086c12980bd0716038406e80e513a611d41d3892e82c7115c25e82591f16053c1e583cf040e01c41df8f8702c6343c2fc876d004a08d4139836b06be17dc1c585a90b7a15b23b6c5f91f16081c03883bf0f120d7c0e3838b06d616a42de85e90adb3ebc2b6876d0edf0a144a2476d955e17343b4c48d165d15b648a8a4484b30f3c1038071077e09641af836b0ad91c46021876e8adb15b410a80430ed115b6021876c84b30584110836d0055014e0298259012215b44bc8f5d0e2206324bcc025004e08d405d83e28fcf28bc53c87e7085525c60a78284922b14bc10a84db109e2e3a30ec97112f115b612c805315ea15b44de8a270122081c1df861d142e2bea2b6c56d137a081c1df861d042a14bc2c68d468adb18744de8a270122081c1df856d122a285e29785951226053c6d9456d9e72081c1df85f90ada1ec429784db0b1a165426e89e9171e16f442785f703b20c4c16949bd942e2c744de861d161926f658d85191cfe172c58f85af0ada1ec44de4b1d944e285c5b38b4c887b10f405e461d844218724afc01d12bd285e5138a17169a2c745814b5983460ce258ec453077e3f445c14a1781220efc2fc856d16c62c743d889f30536285c15e4af580a609641108207077e18742fd8af5168a2d647848aff1eb3081c10a4f098b560efc10a8d478b9a2da62448b2a96cf042c7da4b59877e2d5610a8b74968b0efc10a8b238bfa2dca57dc21515f52bd62fd8af516052bf60a781e095eb2a7c562cb830b56226c2e64a9f8bfa2e0254ec29104a52a6e2d983190bc125c610a89708adb024420d856d07c616f40138015069e0d4451e83070b4d28f6091818c946f07b42884a29804e00540914a27844218747d94a198926173250bc1e10206053c0c6461d81220d6c30e895f81720f8a4aec35107c51ec619387b08c3b01c41ad836f07c600ac058815b094706dc0c5425980a60964251861c922b08545ab861916b121c610a852f09b6213c5aa47b18b7e17da251c207077e1ec44ae821510e2128c50b8a2910ad128e3d8895d077e081c10a887105263e2c79c84a30a22221a251c3bf040e08542518a2a90e32bec4388915144d2576103895d12be286442d8a2982a20a124afc95d05263e2c79c895f0a2222324afc3bf09463ce42888a3c92bb28a443a8afd122b043479b4293883609cc14949139e1214ba30ec05304b21ec430e484f8b7a145a3d8c6fd046a02ec51b46fd8392140230ec207077e250430e82150dfa244c4ae8151102d187648a895f1036128e0a881e0852708d401483e284b3351c0298ac51f46128c10383bf04b20a4c30e884f0c3214bc1b0858d0f622a7a427cb1f0b560d8454d87b18a3e172a30ecb1d0c322c92149cb2316420d8454e84d9091a2bd212cc2591a8e014c5628fa30946081c1df87b10c3a0a4c30c852f0b261654232849306c23e5c4274293852625ee2d583610b9a254e2498aae91371224597461d8c3a0d8426c8493156118765b4889908a6043430e8b448f63081c1df87b112a618642978f9b1135254e5b1889308a604342338361158e121c59f4897862617823d8cb67112e114c086846706c22b2c2438b4284b3014c6a38ac50946081c1df87b1077e081c6a38ac500a63e8c251825912a6)))) (q (q (q (ReplayFast.packedGroup 6 0x42c223488d8522397a251c247094622341a183e10bfa259c5c0810d088e0d844a9488d894622344b3810d16de3bf447a488d848e05b4354846a9117053c1864889845e0c22251cb65094521fe24283bc90db0aac0b2830e90d32bf4187465385320c3a251c2471e720efc25182151ed215044b28653104b167c2d1850c8ca7081c187814f03c2256a1e7c165079d128e412896288d70d0c1f043cf8ca60c32123c5fb048d0ebe24685cc848f128c1d783cf048e249c1e5807110aa057c77784bd0b4a0c2c138822f0026006c23580bc907f15042c543cf907e0ebc0388247124e0d843ae83cf0a0714041b78502909b0aec2ca82990a5e14a410385410612162c1898f54907f17f41df84a3048e0ebc584883f109a230c5818b0d14b521361df84a3048e0ebc584891f107f24fc58188dd107e2c34587483f8b56172c41f884b95fe147454b483f887606a419d827b0b1615047b48afe875f17f42518247075e1b141b0883f110a213426c8493109521364268f3f10d91b1649383cb02be3bbc25e85a5061609c41b786c5045d217e155885b8b820b9a41fc83f075e17f442bcf9d16f520fe41f810d048e0ebc1b0844710a312242498aa0907f0ebc412cf9d12c9203627085c118dd202625c85a6875f203454f880d075e128c1df8b23104a2022408c9e110ca23e2404c811161a2022408c5fd103d20361d782470796128c4088927101a21fa408c3af048e128c1e583bf1022213c412cf591ddd2046493887b101b057c77784bd0b4a0c2c138822f00261b1600d846b19cd151e29782071e0a3bbc406446b811228f21d7c247094611ac1d785470d8a20440e98f90902317f448246c58bfa2e522a3c10d11350ebe251824708d60ebc5918b0d14890ebe1df84a3048e11ac08683af0a8e37b477e88ae8a8f04346f689d8875f04342ba82ab102208547b48067040e098475083091dfa053c18983af02ee030c463810d1dfa069447d86c5066e151c7b14811821a2da4223446b92ce11ac2fe881090270a547f7481192d6242c782880589122532235c5fd124e0f3c03883bf12c608541038ea1097225ac15586f112ca17042d384ed00560d8c1f6c92f0a3a39e2123c5fb08d63bbc402824710be204c42c83ed1f3a215a1f6c3bf10b621645638f690a8214440ec81ed107e0fac41242478946201412388e315ae01ec1df83ec848f2014562880509460efc5638811048e21446d98ad315aa074c7b482bb0a820a6c28881ed1361214646f88e11ed2150428888c303b207b445583eb85363d02123cadb11ca2c4403d81d31ed20fac1238541084a206e13d858a902322746d98934900b11ac77784a31282204440d880510a222247ce888c90a3074c42885fd1125214627e859310d2119240dc46b1dde250440d8f9d10f9206e251846b1dde250440883bf103620241df8851161617f444548538a822a6a428c5fd10a520262fe880890373bbc428881a90cb074c19e485190a22c2c4328b6290a32144586c1d31a55206e77787fe90231fe44088f9d103120461df881b1022205c585c21507da08f46954aed869e3a4a4a0cb65128129162fe88f89283128c45049398bfa25aa450c89f077e36cc49b452d92723dac6dd88a088d7128c49c8d4b08d614b45818207077e08546dd807110ae296c7bb815f031602ec0d1833906263d22450c15f147914b623584a31272352c1038941114211341038ac7077e14b24a0c3bf0946081c49c8d4b08d62502450c8e315ae0914586452d842a14b458585410a2118762e08d4888d7128c49c8d4b1b7611341038ac7077e17f430e8a451142224c0af818d097a040c227846a91430854297852d1116136c2a0815f11422e3a522c4a31272352c5228b6292df113c23348a18a2e167425e461d894639fc2fe89391a96081c56383bf0c3a22844828aed048a2e52450c2071689187630e88a1042a14b4297896f0a82136c7e2424583a601ec1224e7f894624e46a58fb3021a111c522c207077e291249cc025004e3d2a450c8a1127236ce03d83ec9a973dac1a183dd0dfa3cc25d1cba30661128e2518b549a8f09ec1254d0f9bda278244dc89b088d31be0f68512974702bc05d828b07ba093c00a809496cb043435c484f909e2d8e2e6858f08c92d56148824a93030d4427944a38bf6128c2fe8981158b3e74580498193022b145c04b1f86260cda562c98115891bde20786f695eb0814517c0d104a526062518207077e14bc26d8500924f117c0b084bc90cb122443244a38bf6128a35cc6b908d5128e10383bf09462bfc10a8b02894717f457a8207145e128c1df8b1f042a249c5228893167e04346da4927842a249c4c08892963f2bd451784a3077e081c58f8a4516e52c7e43d8b73163b04342234b1b855631ba57aca2f15ea2bee2078f7c95eb0efc10386810a8214b44b34ac78692105c1ee4871881e21c2522c489165e085459544a382be12f4750845f069e08841ee80b11e6202342514a2f80a63bbc354465382ca194a513c4550b31285e186814f0961251618c85e2922b16ac2d989e0909f122443146a980a61aa4186830f05560fcc30685fb06620a2c2c546a98d5205940138b6507c51e2602187648d53014c750814f0f121fb403986a88fdb0a4412743f387e61624127478980e2014c1e587888fcf023c12747898852) (ReplayFast.packedGroup 6 0xaac470836b0d022e3c26e8901109b074c27e46818b82176e27685a684b3014c1f0816307e609641df8215040e176c22c845b111a0f8a2edc3bf042a081c4af80710d020db41a18d2b07c6074c05d8901109a176a340c3bf1ed2150479c8d2b03a628dc4804093807a035c04945d1898e2cca1f9c05307c20dac5b943e18bf6058c43683df0836103c34083f302c621b41f08015004e00a41ef80bb12be014c117888d0bd612142e8488d81760f3a436c5fb02c621b4012802907c602ec44a8221111a0f3a44ac16310da00a41f1841b01760ac400983f312be3ce4038889512c9230e2268308912b230c226851090ff16842ce887e90db014c12c805307e6058c436836b11c2258c1b683bf12be0854103889491c7017c10248e192be0aac46f815b00e20db44a548df861e0c2c138822e90db014c1f98163077e0dac4b18215040e21b4029895f06da22561a185db07c521b61df805307e6058c1b58963042a081c4af889508b621b244ac2ab0ba212141b6876f061d17462e685ab11290fce0b183f308d50fd62e882211119096612c83f4895b12b418648c389da2134184859d066221fe0f78516909b00941588bc50612206e2e08330895b081c29743f380a6206c0b185fb09ba0efc2978f69040e150425683f30d0112b642684ad161a231a256c5ab077e3da42a084dd0a5e081c1f8887f095a0c4c2ee8a169143040c354484d877e29fc47d81d307e2213243fc5cb0a3a0d7c554481b82c6206c23543f587ea1fb2438c5a30611206e2fd805306d62dd41af85ab155612642e648178b5637b440d85cc901719741a1880380820dda348c51d0b95058e0b1869106d6014a354ceeb0b991a46029892702c60d0c1ee837102f63cc2123c4d916f905ee273850082c7058c0bd896b07da091a2a3c63f0a210fb658688f8848f2dcc0bdc16300a60fb42a3817b00a6353422b84bd077e091c43d86a9042a1214103836d1a561dbc40185958562079c27681ca82f70d7c1df817b1cf234ac28e81d311a505ee22b84bd029e05ec0818477090a17ec348417b82f60afc15e88f10b2a08f4297469189b22dd22a3c0531a9a058c1f689270a8e21ec35484850d211aa626c8f0103a617ec405454782c6151c1f6469d9e1629a22a3c053124e35342a38691090a17ec33c46918cba010408e467989b23c040e988fa8a8f0efc5718db311e10fb60298d4d07da205c26e854706be19e22a3c0531a9a0efc40c8f690a8213742a386799cee203a2a3cac700a635343488457097a0efc33c83dd0052005458d876f090a151a33cc511077e103c2c581ed03ea21fc2a343ed82c6014c450842906be0fb2214cf0b129d091e021835f0d39058e123805302c610a2284c2ab064a0c22214c3cb00e20d7c1fa87890852093a123c0530bf635341df82470a121aa45414509877e14245c48b7313c2085418c854b840e351c19b450988ae0efc1558509040e2dec22b86788a1308542978b8f09b631a2123c54b00a6091c02985fb1a9a0efc43888c3042a136410384851746197418481030a11230e4ec84d911570a6c24282bd02061972438cac700a617ec22b8d4d077e21c47b482150a82081c5d183090b3e168c2868b7c90e327ac434cded10363c12123c3bf1a9a091c22b8869042a081c33c8a7690d30aac22b83bf1502170458d85a707ba136c058852f033a081c12846a9842a081c5aa42478bf6353435485ab124e35342e684850cba0d0c02083dd1e6202c41108246909717045e2481b8206121423b46a985560efc5ba8215040e0c24189833704f6093c0ce80b11ef9152e4b580531a9a17ec4b6881b0a96248c56383bf1ed208542a08925040e2e8c41283088a9716ac56385fb077e258c48583191ed208544b28541040e152c5d186a89037014c6a68457077e258c10a8965040e19e658d83dd0162091e0ce825080a7014c1238b028ca70c6419b42478bfa091a31ac2ab0b76169a2a5c2d303b21442123c5fb048d12b640d8336848f091c7ce805316010d461988308848f014c12384ad06a2152c583461d85560c422a5c54b08762c244258f5a8a970efc79c854b1601176e03880bb079200ac19882b30611152e7b48541161213647ad84851096162c28881f5077912b60298afe86a33ce41df83df07c202ec20d834f06a22bfc5808b1b066214342cf84a39eb20c22029c5fb00a50e6e22984511651041626e839b115d014e2fe8105048e014c251834307c20efc5c18b4d12f63f2a251cb6f12ce23d4231c1d306fb0df415d41058bfa091c0828f9d08c60efc5a58453168212b2249c14f040e0c3a231c34307c23e745d0846309260d8455a4463877e2d842e6858d0b5e14bc43889f0857302441284261898e2caa0f0c1ed0c39041602984a3048e0efc082826108c6114c15c8b7309ba3da410a8207095a07842ed814f0ca6166215cc4530b56152c26e82b90d71152e5b484d888c73ce41df846311de2dcc0e98f690a822d7c19e851103da2752231c5ab1692137435c84d908c60ae62cc82b91a5509864ad896b08a616ac4b184dd0a5e1664103829910d104161df896d16a6114c2ba82f716ea3da410a86b904c2041425681e1081a066c0a986350cf2152a44dc1d31e0121c610382ab10d11aa614c830880a7091c029887107bd014e35480531119224e2448b34888f)) (q (ReplayFast.packedGroup 6 0x2e0c1408c9302a7053c58f8c9e81d303a40a9895b14322d420a9c4af06c2054c569800a82a717a425780e9143224fc229815294330a943b2c2f3058512be257800b0bd22b44257800b0eca2abc55a476595a616ac3db8a190ec92b4e3e487b695a31d743db4aaf80861ede1528d4b15b631ba2c9c14f16fd12be257836f0bfa2c2c3db44af8b2603a42f4893715a22bac57082a508a62e5456e814f098e12ba2c9c0e90bd2164c5578af116062c246388af8955f2abc55484951a912abe2298aaf092a1192557caaf156a2b4c5504d4b822a0b226a4c2a508da2e3e08182c88b2725b44b3895b0b2617f44b440e9856e03a25a2cb8f007e063258dc15f08f617a458d82ab168a18d2685c5431535260e18789830615323e140857e9623004c0128b1081d311ec2fc80e8968b117c46f801316212756193888c81d32d140af814f0bd227540748c8f1926342c6998b269a17114c78684af098e2b72649caeb16fe2d4a647caf915a23c3422a8af081d32c0c5a68b8308a603a24eac36f00da1ede28084e10f6e2752637c9d50a0131a605884d696cf150c2efc5b30bbd2b8e2a185de948b10641ee47c782060622296ca9711ba2b4452c8b05085a147c1408ae288f711ec005449d82be14b425f447b82be2d12005c00b12d6002c2f4893f03a31a544a641538de21bd4522814f15aa0ac41598e5a801712740a9800b16a107360f38512801731bc2f48b6718d22e04229816d05ee2ba43e587c711f22e8c789814f1022278419e829b03a2073415e8b3308f6002a637cb671702114c5748b890ba23c4a634c65716cf17a4583415382a62d9a223c497088d2d9e2f48af90d2a2c9a0a9cb6702a5137e78284d913c503a67e784ae80173c4c2cc8f0d0336137c074800a82a717a4562400b82a63dcc0054ba395d22c3c5a88f0d17012e565b588de971f06240c680d5012d2dfe2298f0c96d7004c014837496d300ec0ff49138782244a5b2c3c107d12d7e7ad8b0893ab139c27289d4968b2c6c2804b238b66178258dc5a309ce237a588c12312952c3e5a88453160d2c2e0358071015602d46bf4afd80da005c51e4897804a118444b4ae792f60c22113c01b0396089c05e448795ce21442434a7994f22752573caf1160e123454b4ae38b022c1224ec5e906c212741b78ae705ea2b8c00c804d009e02b47b28123036e323a571c9d715c52b9e1b0878905562b6c571c36f06b62754012835b0a052b6e036802111bd121e559848716652b5e2d585af13e12a0e09982e08bd317a415283ba91171bd437889d48bd30dac1b28ad7150617ec2f4895b126e259c4b4888b125d2b5e22b8d4d02be130420c88e495070dac2f48a8295ab237c37e830e95a7131c7894ac792be25aa54fc5130a1a07ac2b74a8392b6253449b896718e225b24acca5b12b129e605b822e94b712444a64a4592b624dc786896692633c2c4aa48958a3e24c22f4c5e9112a115c6a6815f099e239426048958bd217e444a4a3d86160c34037897a926b01b4037830c912b0dac1b285e90bf624d44618895142f26c44af49d7815606dc6d049d592f600ac0ad88de918720440ad88c29363124424c8aa0918704cc4614895912a2d424bdc2b1056600aa4afc9410b9924d649a8b8092a717344a7c5af0b5a266a4a5c1891cea06324a0c5ad0b5e270a461c2ab064e16fc46182ea926b2abc1d78b2e8bd317a4491c4571a9a057c477c4c10832135a472c36b1ef9225e15884e70b4d22565c28ae91566222e1e089d68edb17040f684e10a1d1da67f084ae8bd317a45c18b5306d60d945758ab507820fa42168b870bfa2e2459a83af8b5a0eba2f4c5e90ed2222c5a7854306ca2aa43b68b5114d6225454d89ce912b2c9c2d888971119222e1b587690bd2222c1b588949117150c2c98add1097131c68545938a860f0478788170a52081c1898593061a053c78644b38a8623941e084b3109616cc4458a6291cb294c54d89b2912b2b9c1e088948ed317a45a68769170229e459785b1098e3c542f188e513b91da65bf8365155e147c3b48e6a8bd317a47ce8b4a8bd30dac2f488ef07823e7457248ef8bfa215c1b28f9d11dd247e289850f120b107c1c548ef95ca2ab426c8f5b07420fa22f4c5fd170213641b285e891cb0c4c446488b898e177a259c9df139e150c30c88170a52081c1898593061a053c259484b8c32205c10383131116212a2b6c4550ad922565a78b8714f62de4270889513be238614d85b306320b547d88338912b0aac2e085a71662113c2b6488d8b760aac184830b089a056c746487f8a863fea425c319139e12d44e148178a8614a42c685e090230aac193830a8d8b0aac19383088d0315042bf452d9dde1b1429644a3847e0afa1fac5ad0b950fce47a8b6f02c721944ee405380a60fcc23540538bf6058c0298b830bfa2e0426c876906be2aba1f9c5fd02c6259c2fd816300a62e04493807108ae2e0c3de85ab102e17344ee8485055619745bb804110950f862b9858a82c717f40b14259825a324a0b1c16308d60f844b585fb04b20fcc048805302c60db44af83f487e7096402983e102c6257c03883bf0d02169422c83e301760db478183f310220cc4251486d93aa29cc18c8b6a902311641f1841b0b4a113c79c83bf10fe20442498214902312cc5af46818d020dac4088b728d03) (ReplayFast.packedGroup 6 0x38cc76f83351d492b467b8802a816f3cc40158445016e0f82563ca4509812abe088815b129525062e089990b4d1da63b48940930b0c5c4c24893949a0c5c44940fb85ce03ec2d34a79815e0cba52bc397074a310250cc5010b460b0a505c53d0aa608b2504c5010b46139427382c913f7043c01549dd854e0aa4015495f86ba257a4eacad70b99266615689988cb300fc32c499d815e02c42b94999855e00aa4c3c4d70842104c2c5495f8232241a37ec4570982060c32e46778dfa19dc2c54941940e0c6c4d346778cee08d2483ce6105920a9c01548f782320b2a47ac2730dfa08d2469cf030056044423b48c381220fe2449ca0b098e2822446c3170632261a445ceab1d360cd4709487f95e2131c57c47cf93f60c6c4cc476986320c5c4c946c781e603d42d346799a0e062a310c45f0979179e24b849114ad122e590848b1685133600f81048997125c46e445382be13021f6c0af06610a660f282e684ff0d041c7425787822b7a0b1c26b0661041600781231bd101fe18c82d680170414005816300fe2dcc0e8c4911655058e082800b00fe2dcc2058b2a820b0744152810512ce23d41558162820b074415982b10b4a041412b827f090a11dc08b8299161a1b1c365802b09320d544694299820a07442d2827f090a11dc08b8257054a0ac4445849906aa24ba13fc27f04ae13740e882ab109a132a13fc1d1054a095c15584cc84af01fc0e882a507da25aa082c29904ae0744155827f161a237445788ed0b5e114c082429984ae13740e882ab054a0a64485893f0b5e09fc7d4895a84ff09fc0e844cb91ce1da445743f39282172a0e8c5e70cf207442658b4d00162cbc1f988c31706131c31046798cf21f3c78588e68f9f2c342f347b78b42116448f476989223c12275c4eb178519e62f3807f08c623e2310c4550cb60c4c3b441d183a21e0412b41cd89da07320e8c1d104ae19e42f3c7b70bce296c31047b787761eda3e3c15f06151ede2f386210f03125c2488af08c43188426c85e68ecb3ed446e46218c42179c3b283bb14b51d9631085e703a218de4498b088c4318841dd896d00fe230c56346218bce07442f9c40b1669179e03f896b0776095a265c15f0616115c6a685930be61d9221ec865120d0a86198827904ea144212bc00b00fe2dcc03f88f904ae25ac0e98d2b170109fe0e885a50b25095e03f8b8109ba23e40e88b89087a29f43108b51161e095c2f389e084af1f2c2d983191e2a16645fb83370672132c150827f04ae0b4409b813f08cd188679982ed054a057c0e889828bcf0bb4799443d80fe2c1a0e8c1d1001610f457f8695165515162d685af138914be78284b38816271221ec1d1001601fc5b94243840e150429541d1848601fc21e84b303a2230c34a88e710ca270a0e8c24300fe10f40e884b2899b3c1448544b380fe2e04599896b0966230c4f044b388a213743e1443d960e2bc42d68e27087912be0a787c688830a54220858a8487090c25788c3092e257a257c24300fe2ccc1528b8f1b69090e121843d8bf62c12121c07f160e1464578807f0942230c3db89b90a2a04b46df407f801601fc2fe8b71087a2d2412189d900fe002c5b789d516ea150c595888d098e16c418985e685df0bbc3c0424380fe002c53a85fd16e22dbc2fc8d0b16e901fe03f88f51432259c0e9843d169a0cf44ee89d517062cbc44683130cb507763108637099901fe03f85f9087a077444683130bfa12cc12184af0cb62cc416b88e6895f12bc47d44b394fe29ac32d8a6283bb17f4259852f14f207742a285431536212c4e1454593c621944b644b394fe29ac5318a7b133e131c5b344af961a25b2121cb27169e21fc5a941dd92b621944e7407f854a12bc152843d0486077403f424391da2b4446e407f887a01fc12185f90bfa2b5416b81d509662abc5844243933a296203fc5fd0bf210f4569824300fe14be47d88af1a1623da121c2a503bb0bbc161407f887a17e42fe8ad315ba1924103807e83ab273c18c8b5280ff0f9426e816d15b614bc24e8ad5080e150c2a28efb0486064c3e781d50186077403f4add8bfa0c4c56dc2d715ab2e1c4ef8b4f174a2cc2569ca7f14d6298c53d85b1098e2b8a568c8e70916195a4ceca630916267253cc9df10ca25a24cec65714d5225e7dc8b7c8f870a6c7ec47bd878208523dbcc67026200943cfc2b311bd1e0608c82c4857f042c15f477385e6175a3b2cd5311bd17a61df8214887b17e42c985a508ae10f22c9c15f11de17ba21ec15f087a3ccc17789828a5b0f2c26b44af8232267224ec4dd0a5510f658888de886b10d421e449582be364a23dc10b1bd90d5e14d84551fb1054e1a5839081d306240c5803d0245007624a848b1541002e00e847b001617e40af85e9093a2c6c4c185a511dd0076005815f054a2b52005c0e90bf2002c00e86c70f6d007607481530bf2002c1528adb0bf60dbc257801b003a1f0c3a58a7905020d5a257c0e90bf21edc005415381d217ec0a94357866e0c4c324415381d2054c2fc847a82a7054c1528adb0bd203a425787810a5a0b24580810f0b7a396c1ab8896895f054c2578f3305da273c24b8f04895f054c15282c902063ed20a9c2a50bd21d945c288f914fa0a040a98ba281d312bc1b080e90b8a002c15285e90f6e2b543c087730f3e164c3de4aaf91f6))) (q (q (ReplayFast.packedGroup 6 0x13a42ad85388a970c542a58efe9a43081c6a34d198a82127267ecf7f05d50f8613d83e099eb0a047234ceb83da338e2ad84e919c503ee17380fb0265338e2de850e824b049426044fb83a613ea65dc221061d32e62ad850c8863004c2184c9f872626c2649c3d31ded2f4617a81fc803700a4010801b00262b9a133c519110d00de01b8266972b0c6c14f82fa901320241874a8b89d22e520b9ca8b02e62f42646c2ed1ca932262a680ec951705d45e84a039516280c18d89a2988f09cc11a4c1b83da07f25fbcbf7191105c66468d1902e234925fbcd2102e234525e8ccb902de32a20b9c1731b892cfe3ed86d703a61c1a59ec2790add2bf67958149027a365a324cafd0292192257ecc1b027e2f42568c02502392866363811c896f071c1164255883212dc12a4057860a015a47ac4ab1891238e63084ab18b5224e254816490a315bc287481b86ee009c08e47e38752077a3e4c0110f911f46033806519491f2601383768f2b00a401382b50c5d1e3601c81228f13036c0db463d94fe06a44424049809218f23b5ce9703f51d961e984c08ec30bcc50c42ef85460bba3aec1ed0e97170438ac4e90a1d1c46103842a8de30f6425d46e391063c2c43146898c7607f233dc207047a2cfa33cc0451fa509be037826f017919de299897c8c9304f46c046319ce20b3c755462789d20c822f7c139028635d210bc59f0b3a057c10b85ee8a2f36643ca8c4889c7138c3c645078b46166c17344e389c61f242d6849109c617343e444e389c63c9438a44e389c604b43c644e380a2013427186f109cf0bcc10044e39e4a17e43a587150c521f42251c29f062a0b4a1f0c49d040e092a1bac2250c910a4e190822510e10316299829281030314040412b8696141a023c04702550dbe251833a85b700e402f429582f6396a082c04106e903de14e8ddc81cf34fc62381391b2d02b605780b10add003629c86470a2d000e00185010b46352c4eb87891411000e0068003009f024454e4019862e1782001c00d06d600341b784a700060064026804f015a048c0db875d0e222144586404380da01c42604003801a010c1b7817b06b6041428085a109c61384001862102ba14b42604003852a08cc2cd85a30b4204142538487071e03dc1f084d3090e039c25383e502da000c75a8ecb1d7e3794204833f0956066c3f14003800603bc4a540038202000c53c82db0c61000e08184d3090e129c0b682eb033207cc0fb84e707ee2c8400188fb15b61d9447644e789a6121c1fc83a7030a2c3c2738dbd1ece31da273c4871126189c5c443e18cf619e44ae40f78b36168c00f80f701e20f8433b81e909ce0cbc172467785d629e4318c32f00be0a340ff44e783ee07a45fb83f903022c321f0c67b1996257214ac2f5052a02bc14688e2852b0bd40f88b3d052a07f216fcef91dda0e7c63b4105820a00aa097c28d0aa6162a021c00d02f6002c1b7835b016e010c1e98ef708a6117c56840438086002a044c08907f1010e006835b06de0dac09786e30eba1c44021810b1f6a1d82097c4a7016e138c17b817b02da2f0c4bd802b02b60c3c4a5822901de1b1c24384d310360e3c2e182cd05be365c6f28eb51d9633d424086311ef204ba05bc06d00de02cc33a8afc801b05ec006829116aa3e74280825300de168c2cd84e509c600fc0438e69016e006455788f50ced0e362e081ed123d099e0698096800733f474c8ea51be23b7c06280028173030465d400d9f3a05ec00689d704ce0dc41ae80b911a5099e021876a817302e400682e906e211d4344818f07c202bc67140b99f3a327c64982e904ce0a54006835d06e202e41c6844513ae33ac088847500be0e9c3b5899909ce00aa05cc37106ba02d405c899909ce02e41ae8371016a12944694d098b46166c1724ceb86e20a5467144e789ce07940e5475f892212643af4ce3812e06dc0c74c9f851a0a54006850106e2139c0f88b3d85ea017c1004689812e1a2459749878a16169a313cb3d0b99003679d8c9305d23e740068c9f016226742c586590ca2062c7ae89870c4d327e64f800d05d235847ce85010b46166c734803b008207fc0c781e907c1003614a8d61051a0a5428085a30b3639a4007800d008202f4665cd07031d327e64f85010b46166c734803b05ea081264fc28d1f3a14042d1859b09ce39a40f8803b193d33262e08512993f0bd41004c9385d2002a63ac9b109b1257e1b8895e955f2abc0154c7181ea0632637c54d0ab208d2620c0af036d0f86683865107c1302e020812297ef10dc7ea4bc7855e3d72569cad315252f0e015815b14792cf663a8b3c8caf195c4ad4b8f831e062c0878b8e974738a46008f29177d2e562a68538971f01b40154b7f8c8e151a5b7ca79036d2d9e036806f061d2cfe6648e4d0476390a597c99d0b152ca60cf8e7b19a208fc71f46f79eba062a313c62709761bdc7be4b2196423a04671823d1c9d2c865908239047e335a590cccb04763912452c319062e229217ec31705f92c7e19184be8c430574310426784ce08c258dc4d7097d2c4672b8ceb047e3a6a587ce1b18aa04f46d142579652095c59f4b0d95f234945e3813d1a112be65718bdf028635ca571c1370272302a138c27104690d3e1a783da95bb04cc1734adb8ba22d4256ac2790ae518a62d9862895a7292c18a89f6866b) (ReplayFast.packedGroup 6 0x193c05983310bf202cc01081f117a103ae65e8bf68187002402380b3066213842de860d0a1901265d68049175608e45d74049847608f460a40478012011c061804901d504a6035806f165101261d880b5016601ac03785f90bfa093c2b78fdb02521c843fa86db0fde0c54140804882531f84365831700de30643e040eb926a1cba061c9350e461c3c01886c107621d5405a80b300e201bc2fc85fd0eb61d5c3158e188093083473d404780921c7a018c06b00de0932004c0090062011a024c75900920c5449a873e809301ac03780ea808f011c3f2801f0262011c38f807100d601bc0368159018607d40fc80811cde0c443ac873f062a3bfc7538d8f19ca39b4729833f02520122061c04702b2030c3f8806b00de093438f806b00de1b5c49a873f0eb20c54140819f1cf50566059806b00de01b40ac8bc10666020432781f703ea093436b8b3f1c7a391c11d8cc282b302cc037806d02b207d4040861282b317ec3f88159010202cc037806d0c250566035806f03ee093436b81570c9e2cfc67a875882af02cc19540c380de1c7c03585fb0eb21fdc18c80c303ea03ae1268b290dad030e42985108103167c66040478bfa011a03ec65f0c89011e2fc80470b721eea03cc7430f5e1dec36d8ca30d79011e02380ab001e3c8a023c5d703ee011c3dd4031801200c43e685fd0b761eec0f68046809702dc39f403580660cba018c0310bf21cfc2df80b5016602ac3f281ed1992168c01a8e8305cd00d6035806f03f20bb41268707167e3e82018c06f00da0c9c30e40098062002403c4031801202d4059807100de00c43f287e90e6a0cbc3a9831718a217f42b8803500f900c6018803385562d9a018c00911c602cc03c804b006202043ef8033066224d2019c0b3066600ca040c07100de14ea018c7e90e3602cc01081f1016a01c4035806100de01b42b9852500ea00c42d1840317820c443a9873506323e345d88bf318620644061825d1915012e059802103e202d4037806d18422fac025857300ea168c5e08c2506220be4391870d06321d0a025c0b3004207c40388c2700de012c03ec53b0fbd01e62fc87e480eb01c4037853c8067359405980b500de14942b98033006a1c6c3f4831b0e69012e6108527185500d6618852718b100ce059802103e201c46288bdb184e0b3c38d4009816601bc0368081001200cc2cf85c1178100ce0048081016601bc0368033008e012c28685a30069012e0408033016a02cc038806f0c55011e05a80b3019d00ce01980090626020447185fd0fee1e6424184810bc500d60f68bc08067020405a84d70066007c099403391c601c40358023001e01b45e68ba717c22f6c255840903360cfc01983c30cda19bc3328f7307060e0403e847907262ee45ef847506f100ce5f0807117b601b45e684ab00d62e9c1f38bdd006638ac3d64033816a02ac1f285fd0891002604088e3009601c4035806100de01b401a81bb1aca011c03b819900662f345d38bd317c22f6c2558409067e002434683c717ca1494714400984be12ac17c86710cde19cc7e48f730c4a05640ab80750012084a019c1bb1aca011c035806f00da01e45da8bf9186e0be412f80330cc63e3c6668c1c806701c4635833f080601b45fc806b176a012c0558023001e0e0c1c0847f07260b7c1bb837907ca11d45e48033036e318c606407989021e42023c07100d60184037806d176231445f98c3100ee2f5c0238c5680ef02d426b4047832e03ac19f8403090212ac0b3868b1aa2198c7b7866b02b205541e1820f042201dc03c804683af17f405980ab00d601bc10281bd84a20a5a0ddc5b905e217d201ac0b5016602ac01a85c105d500d60de80810fee238c38f875906320bd40388c51067e100c0378c3100d62ec438f82b71aca2f5c09683830cc619a430186071dce30940f98c17033e00d40dd81d6837b02043fb81bd0b8217d20dec71f0eb20c6461f408191c602042fd85f90fb61fc428d81bc8beb07b428985a305c506f661987eb0fb616f405a80b301561d6449a81bd05d707b428985a31d060baa0dec73f009601c4035806100de01b438f8d65062a2ec46288bf317ae30c4201833f01d608441c086630c0200d4695404984ba06f401a8048810330cc04085f90fd601c40378c2f188617d42938c4c8beb02040388c4300da2fc42fc85f51c5623d43d6464f80de01b432740818bf20202309c30f0655020661988e30fb61fac26e867b0a8215543f8851b0a5230cc3f5867b0bea38ac3d6806b08060cfc1c086630cd2184c3038bb71dce0f045d484ab176a30a40f98c1d010230ea5d4c06b00da2fac5d481f317d202045f74bb780e201bc0368bed186e12ac5fa467b80d601bc28881f3049a1b5c33d8bb70a4e2eb65d68c13047e30b25dbcbb7187a08fc60f467b80e201ac0378bb30cf630d2619c5bd09d232e25fac4bf0f59238e3e6806d17ea01bc619807118b602d405985f90bfa18ac26b84bf18ca14ec47185270f5138a605a80b30bf217f42b742b58052009c15a4df183fe379674b82528bb716f42ed426b84d602f26eec35f13613716015816114790ec60378071076136ee1288db581ae02526d9c3f70339364e0708252821b220c0868b069b032174085881e92eb042c4ba4d7f81ae063a6bac0d901a60ef26a9c5c105d5351e27485389a4b)) (q (ReplayFast.packedGroup 6 0x5c41b286e682e304641b2869e8253040c17b80eb003e003c0b68151023e0dac25483b1041206446c686c081d7030c00481bb0c9e03ac0b88199033e14640eb86b702a204a40818757041306a40bb4129818605c40cc81bb0c9e03ac004819f0a32075c35b815102ce04a40d48d8506720bb418a871c83af06ec0b38044833f37ec00441718186059c004806b00da374c03c8187033e075c28c81710d5d075e035806d00f2061c0b886b68377030c0ab80090e0a146437c419f80121e1c28c87848187059c6d0816702ae0024061819f035f1a4c6e981710dd5067e0b380c300f20024327819f035e06ec1768f5282e301e46e985c500d601b40b841bd8012059c32780790376374c393810903520bb468e41bb80f2374c2e2806b00da06ec0b88726837701e4059832b190e374c2e2806b00da0c543898171892e05c20d7c0c31ba61a8c00486950d49067e34d8c830c9e1c8c0378d8d0ea61b04545820d0ea906463aa87490e8a06bc39140c3833e06440dd81d70186363432786c10eaa1d243a287511b5a1c8a061c167033e06440dd81d70c9e01c40368d8d0416030c46b86d10d86082435f40c3818601bc03687710e4a06f40a881a91b85030e035806d00f6030c10787370352054465040c380d601bc06181a9196d083e03d807100d60f040d48cbe84171a9c34c86af0d421ad46d6868e841305440d483c11b9506be10681ae83af193c004807100de153c545853b0fd215042d585e10e6a0c5c3a941bb833e055c0b3801f001e01bc08e817515161bea0c8c19f02ae059c00f800f0762064408e817483230ec40cf8d8d0f461ab4365864f03761cbc1068190837b1c9410687788377193c3bb81af80e201ac037806d00f6335465283c102a21cda0bac6ed0d261ba437f83c102e9067e038806b033e0fe20b8c4a102e1067e21d819e82e31a1c0b8419f80121d9c28e87bb1f3a1eca0abc19f020e00240ab81af001e007c15b816d023a059c0ba86a91ba600246ee87a303220f043bb419180de1f0454587ba82eb01c4035806d06fe06446e58175195d067e0b38009033e368424886a4833f059c035806d0376067c0c38f9d0d6506ee0ab816700d601b40dd8187033f040c0cf41bb801201ac03786af11361fb434741af856e003c00f812302ce01ac03681871ba20af414e829b0d721c9c0198712832301c4035806d06fe345a0abc00902ae275c35481070d59055e00480b70012055c28c819109221e4a0c8c3650ebd055e004819102ce067c035806d0206061c0ab419f8d5200220cdc0090e0a146428f86f906c21b9a0ccc0090f5614643d2419189221e5a0abc1070d6d04a600487510a321d5a075c0090e66146439e40b78922125c3be40799ba6005c0358023003e003c010804b823e2e3c0914045802e01ac011800f00422e3a004c0090f9900d605a807100da2c6a004c009016a008c1c88009016a008c1c58035008a01ac00f80ab036e126c00b8023001e00845c7811f05e60b2a022c5b90ee500d601a85b9003e003c05b8dd3093617e42eb804506be275c08e84770b42143c0f980b3065e01ac037824f0d9604a403c82f10096066439140b7806a02dc075829d0de903ae36f872b1a661c9a05bc0ab036e01ac036800f003e048c0c38dd1057a1bd2022c0b5016601c403785f90bfa18aa01ac0b3002e008c007806d00663d8451e40318046003c05b4009806200243e682a305da02d405980ab0b7600d474182e4801302cc0188045004207c4004805509ce1f92022c0310012015402282f303ad012e0258d630e1d012e0cc83150e410116018864f00120154035806f0e7e012c38f80450a22209407586d702ae1d6418a819b0fd608340c88cd0833701c4037853e832300bc060807100de3a1c0d68e8481d701ac03782c303e60932022c00900aa00c4025864f00d601bc1288d650e3e1cfc02280b3015601c4035806f00da1b5c0ab8759062a03ac3f882970502376c73d8e9d19ba3a7c6c5820b0412100c19f80c1005e187a075c06f151615543f58e3b0fed012e176804783da0802018c06b00de00c43f680310322002407587070046003c02385c103da14447608555167e3e840254047801203ac3f24031832200240758055016602ac01882970fca07b40ff4031808e00c20cbc62b0a75064600480eb0e0e1c7c0c88df50d75064600480eb0321064e705813d1b1d0646383871f053636bc6f440eb81d606444eb80b3015606bc7b0800f003e0474098806d032604e40a18d5e832701c4035806100da065c63f8d171a26345468680c1005e097c0c9839f080619e20ccc31706321c320c8c05505e2075a075c9d701d5059e05581b681d702ac0d780b5016602ac0758dd11d06374c0c8849b02ce01c409c81430bde35c46b784ab0331064602a814715f103ae007801f023a01c4035806d032203ac1bf874f00d606a405c8c808323003c00f811d0d26064434c80331bda1a5a0c8c2f70166007c0cd8131065606420cdc06f05e200d469782f91a6d06661cf87628323065c17c8190832f01bc68d813d1a01064668f813d1a0900d605985f90069059e05a8dd309a1002600487ba82b30d8458540c38e5a08343d44047816602ac035806f03790026023880d0011011e0048f9d008e01ac0378251016602ac14b85fd0fc9011e02380c302ae) (ReplayFast.packedGroup 6 0x2a202bc6091926168402b47d18842135a02bc3d30a66015c25f46f189c6117c378802a8a9f138c1bb876502c2153a18fc4e3063d1f062ad86268f77156c61987b38c7e03b23d7c0870e851eb61108091068a138c5e1802b060a31c23d5c4e3022a27ea195c4e30e860894195853a8f5304641dd85a508ed01ce0248b21028201ca3d3c4a907b511fe23f8da48c6318c46cb47a59f121684304479788fe368a3c9c5a508be08ac1874791844a188c18685a305561834190478788ae190a3c2cab30a362e1225bc5370a7a09cc25b477d853e0a74485477b8352349a3bcc86f10c6131c44247779f16092a3b8c06d01791cfe39f895a8ec7018c0348cae8eb314dc3ac475f8c9e0cba37dc5ad0df511fe23f848108fa3b5a23fced908fe3b7a3adc38710491d667c5824e8eaf169c22fc45f08ba00aa387c5a10e1d1d562aa841b0641122e783848a8ea71294405475189e2088c29c474f828238da3a2c1411bf91d0e112824e8e2b01bc6ac470d8e2a1c3441e473f92da131c4a6426184c22dd239ec053085d010e02185a100e91cde072844a8e6b26c455946c38d862e82399c06700c6334a23cc47908fa367a396c59f0b46143a395ce0107f11c9e0a883fc8e4b055c508458d8a3a1632391c41b07b51c860a88fac8af315e419b471f827e2ee238ec279065d1c6e1038a8a8dcf187413a86e68e2b1c344104713878e3b32386c70d10920c6c411405987260162084cd810212041c4a4470f820213aa2c8c3170bc6164417e43fd862a0ff2386c317062a20ba383c29d1c1d15f62be8e050af238c22bec57d0aee3822109c5350b4d05be0b78f8c842308441094705862e3eaa37fc5a30b3e16940e38f8b188e143a0b4c0fd02d11bee2d785ab13991be648a85b513ed1bb62168ae086230394188448381ca120a33bc06b1fbd09be20d867680a30144137468b830a1a2a375c17f0d191ba603187d081b303646d942278562089a20cc41909a906b62dc850e819303240d6413b82762b8a0efc63f03be0fe2308c0d50c211b9e2ce8cb08b93045c08884ea8b1b17242c68e768db70c5436d4307860e1f9c4bd46df9ce60ef236dc29f1b8d1b46747861b08ed1b3e16d842e8d97128c3428efe8d5f1abc31d83088d872e742a18b9a8327064c61f4311882a0c42360c55b01d91afe27484ed04691af629e853704e615c235dc4990922125c54a401d803a2a5c2478af08d6f11d435041af80ce3e7a039c073035e325a35ac22b03951ace6fc8d83027a308a357c27503e11ab629985a10ec91aa618f853c8d4b0ee41b946a38a36146456746a1808228a41bc407380e606bc6bd823f1b0d0d2e1a5838a8d3f004c012811e8d3700940148b6b0a060de234cc115021e13aa213c041084d06660cc8109020e250a34bc31506362942349c18b007a0622347cffd15aa0c22346c0f102c91a2e06a8687807a025233dc63d0366384a33cc9dd0b4d19ce446899a8ce32b6c5c443c7878e317c338851d171919c662f8b9c8cdf13c4299466d844a0942335c11507050e3622c838c8cd332245458f1f1d5119962a686268aa3154c2a8466393ba0b22322c1a9067118962d68b268c07009c00a811c8a2b145430186248c5b125c580462b80e2106405e46258a2a2cca30fcd951a7a04e4622414785562f1a073c0e70c3e340c0a38bd48c3f050409d8bbe8c3b16742d282e48c273dfc25285bb05c917be1e084b084132bf410442a98552043c16445738c3a167430985730bde253408c861e8bdf17bc2ce88690c25187e31684768c3b18042b946138b52181e3c085cc8c07125c57842d585aa11f47a64601892213622fac3b508ed17be2e089c3092208622b9c5bd166a12442e08f0513c51556112853c8a9f00ac278822b0a6514fe08d83828a670f4c29e452782360b22273c1211745120e1368dd6878f2adc69d8ac115950f0e01f89bc876315a42b8841b0a790e0e15282c886570394195437f897a0f8a19fc30b04690cce2828986865709b47d343118b0e112a17cc1c704690bde27485330a1d0bae20f839085bf0384698404d809a037405e42db87e22bea167c087031d097e14f8d5682e705cc642425d9406290c18a89f0842727ac54283151475084610889a106362802108c319062e2632107ca0306320c5c4c7420b8416229c45b831b11a1082e45288b5062a22fa104ce13180205046b541d78ed22b4a0dec175133e0c6c4ff41bb8282051c0a48cfe835f06bc11e8239193106be64a823b1af9067e0cf87fb02161fe20cfc107021222720cdc54d0e29066642c810b1031064648588af03a627620bac3170632262a0b8c0df05b5055e18c89848253270450e831514bd03ae51289cd062a29a2061c0dd00f300ec02f404b802600a41bc4045823237a200bc1ed0405002600b80eb02ce002403c8f9d0f4d00260758d8d00120ec40b3804a8013005c0b380090c9e1cb40228699037a1c8a004c01702ae059c00486ed0dbe01e478881ae802f059c00f800f0952005c0618da10239005e00b80eb0c9e3e7439a40c382ce01ac036818701d60ec40618157033605d200bc167002e03ac1d88d8d00973e74035806d030e1acc3ef8ca70d9d005e061815702ce005c0358023001e0084094804b0e0a2e3c35b404b825203ac0ab81670012005c0358023003e003c010851f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c261877904f61504367858a888f210c0c8c1910032122422384e5146e26bc24889c289cb0a9426c863d06720c4c185814f02ee040c1c14489888e13944d7863d09120ce2272c447003219140ba89e289130c5451a44478032267c2d785cd0922298a1a6c20d1bfd0af62488a1e833f0a9c3c941919f3a17ec0c8819f057a227c4b3896d124238ec78a89110986014c217873e857b0064485419f857a067c43d88650ffd0af66fa819e85770aec27b88690b31067e00c89d90032118c4574191832224fc0c882bd067a064415e829b033d0af600c89b883230644427419f833e0af20c8c1910b5e3f0c1a641918032064422388291a5620aa223c1910032111c4b38d2b1219111e00c8b1d0912270a0c8c01903210f1e2e2800911421aec22383c70a3e05ec28085a309ca0b240818a091532125c236451f8a3e111c4508019110d111e2238ab08e4b1714392444791421aec55c800914ae111c45285010b46352a55cc019156f2d54148863b1be1271e2d685af138d06260ad88a7031a0c3c0c480871a0e1fc235dc6bb156322845564869889e21a235dc8a112ca147c45080190d76221e4f685af0b9a123459d46bb8d76111c2e289ba8d771aec52b88a1110e0dac551c29104a617ec55148878a3a00644f28df5110d295e22388a114ae2ac41d0887d11e60fbc5724ab191423c144cc4a5786d61aea4ccc01913b51aee35d8998937717ec0014999914200647828b63137522864cc85af1142295c2e64999914200644cc4a578b8a1cd251ccf0513bd28be1ae82a7141122867ce8446912b295c622839f1d6512ce2fd84de888f1264782851d003212ca123c01909bd041671d8a388033111c00c8365048e00642238f9d0b8a12941b8810513622254004817b0fd6228423b42478bf6091a223cc8d088d289651781fe888f171428a8a250b9a16b42234aaf8d8e047a4b9c4e11d820d0448f410586d6041244ac89512e52aa650885cc954f117c25d40f581ea302a163c0af01761122123c019058e0d9451285c50a2a091a551c0d915452a96488831712412a8e0ce80d7165d0b1e51289b1048d04160bd800905da0a8c28082c709ca28240824aa1835221f254bca4500a52a5606c858a8a070d6c281443f887e10dc05e4a259f3a0062223caf3088e2542510c4911441006651285fb00312a1640981fe94d30a443584a5198d21caa00cc01916fa00645284a5f86aa2122528c4d909222cb2130c5e304c22d22092c45702490b7616e82e694871fac2d3419f9d16074c0cf4a3d88ae169a51dc1070ef12876110824a85bb0a8c16e813301de0b123b7c8050edd282608d8a08920b0d0448248358b42172423b48339066131c41a49fb9b2a04f4622408587f212ec042845e8fd30aac3f4830a900b010423b469d8b163c640ff45f3900a124449e4019944a17ec00c8a630c021a7400cc01918ea00642f98b390a3a2a9a2f9c0191362102a00cc5c50be6171c28a8a371476006418989fb0c8a218a4fdcd11143900660f685c10032218c0d48f8d13f6287a00cc1ed0b8227ec50e8a1f0a82006251dc4910be527ae15589ea946f124459a45f389b217ca512c9cd0a323c2c5984a1d83da17040048a370a1e16842e483ab08ed28462488b309413044c0154a0385da2806173813301de3d4a4fdc2ab19fa0c2a4fcc3271ab5159e2b38565017927ae1858f7f1aa5277616b88f0939b3c2c59549bd81e2047a4d7c1a91c9126a60af82a5130526863928ab291ab219446a472593561cd478246a39552131c55046978122062a2bfc4c71e99157e2bf855f0d2e14643008aa48d2f15fc2af8601154515fe7ad857f135e157c70143e18a860f822afc57f15761a8c566455d8aba157c05e415782ae265c0ab869713f1105e2ae8617082e03b20abc725062a055c4d7499b838e08ca2bfc5fb0afd266678589a8931f1fac23b498d86da00aa4c3c289051e02f24c2c65d08ee116c40546498c9226146fb81411acd26163248bfc90173d740c64495901612524bdcab909222a8a4afc79506ed15fe2fc895f155615fc3c2495f8e6a173c559494983ce3a8a483c201120e07f24a0c2010187030c0fe490781ba017a47acf7f1295238e633894a856b0ad41a5438d8b420e323c9c69f0591138e27187928e2b138c38a477189c61dc23abc4e30ead117e271845e8e1f138c38745c989c61722183c4e3060d204e27188128d53138c354466389c6198a315c4e30c551a6e271869a89d7138c275469989c61a6233cc4e30cf11546271855091a7138c7bd43c389c60f0a135c4e304d523462718940917f138c6e248b589c62b9a14ac4e30529229e2718bc2914b138c504489d89c62aba438c4e31379212627188d2905f138c4ee482389c6257a410c4e3120d20662718998886b138c21a480d89c625ea3fdc4e31479140e27185028edf138c3b745eb89c617aa3fcc4e317891fde2718e5a8feb138c6a247f189c6339a3f7c4e31a451fb62718f8083b7138c0ed41a789c6069a05ec4e3017900ae271802a8fd7138c78147e99efe0b923f3c31f06410036274800c8aff146455843e187c215fa219c4330b951f966198f1f0d811f861ac854f86da153a1d9c4e30eca058430483d3060a1aa429d83b3087e1f7e04283f88fb708944388554815302a4182876481530f4c299853b09d2) (q (ReplayFast.packedGroup 6 0x8d629e82730a6d049609f8338813306a453e400d801a271201cc3551411003600682c307aa3ccc2cf8773065a13940048ead07e6075a006c00d0156193c3af88fd1aca06cc0c98d890e5d003600688690586167c15280390132175c2c64099893e00e601c82c3054a0f4415382cb001a06cc08d8a0907aa0d640928f270ed60a246da823504a100e67998099001a145c01c82c50b3e175c434858c8073119c01c86408b1b121c1968eab0ed219ea233c1b308cd145e24f80999e660cb4006886903660b2c161811b0b4a167c153899b07aa119c47e80dd015e026474b8f270e6a2c8444588ce88cf186c10443d588ea0b2a006c00d13890f4647e8e9701ba094a006c00d05860a9c165811b1592241c1e88de504090f461538289051e119c0f8415782ae3aaa0fdca8b191215345bf4165941614da092c02702621294104404d82ca260a006c9c505860b2c51782c305963ccc1538a09024a046c2d1859f0b4a013425b83d507a23c7c0068813013202bc2a98acb0a72191c0fd409983e2241a026c2c3059603cc79982a70236168c28b80af016208b40988ae702360264799822d065a06cc23a8209009a163479383b08b1b06cc4d087351642222c47c858d1191145e56582c305963ccc1538a09024a06cc30d84d30a2e0844233c55d15ca1cb21cdc39b08cd04961ec812495cf168c567882e816f02dc3e64ad3922a178a4f3c4d313cd2b3e1e8853c91df23bc25e49e78ce23b2a108c21116f923f602f80390595041647e89e7172e04145c94abf895631b2022c04515a5240e0228119120500362a6800c8e271c4c39acacf0e692a8e55f8aa2959320bc5644acf93622b3a572c55d03d603b41ea80bc87630ec429c427384e608b2571c5390a7601c418f4ae19c6a31e409e8dbe95b701041bc4ad5804e005408f4ac3854a0e0c46f804113790f1e08182c1078d0be632782a50ead0b7615185c105b9025604a80af05f11a8e3518ab4957f2b0c55f4acb80be046c1654895912a2b2a569c47512070d644814acf891e2cca566c36b08852b2e6258ec707323ae2564ca0905892b1e57b812d137d2afe55f8acc958304b44f04abd96622e1c2638b4e95773dd47624ab981c61122558cf351fc927164e282ca906f20dc27c4aa3957a2b22382c45715460d0c260416f8e0a05bc79b4aa981a23d6a552c0af067d28761488a1c9207240c1624aa388ae2b1c5e54a998016285252bc2071729290e0d48826944b06a44404a219e5a014a501c87111851e4e3c98ab694032a944b6426984d207c23c9c79305533634154829493e31fac1108ea28ed7092c129863b0ed5272643d81a914e9157e2e2855e8df316b437c469b80421a6a28fc0450a3d03d623980f48ec701943b142d58b620b52135c06b04d5089e01082268d37004c34d48bf926a22fa45ac9351169238e30d88e2938b01043204823808a208a4e0c4971429022e0458f8492ef094c4bb825093330ae44188977851208d24b7c62f129301041bd47cf8b7a25220bac8870b9d04a609481750f9d25262758a42832301140c8475f81661d7a486c0410595109e15284270705240e1b6882e8817170420548f383da2802452c0d11c05221e701826090d303441f9484f81a2173a205c1ed1405072e0f381ca878f25bc2d340d180320344427826116c6102c4db40d1878e00640688519109e27142d688690b99213e2d785cd01a2221c4274801880e2002443c887078f0d941e340d181a2006445248b989d628f2452c9df0b5e0344554426784ce223a0e5c2210395149e29387ea914300644f648878b8a1454782486989222712427c51903a120a62d685af139120862a18b908eef00242ce81cd0fd5149e1108948888f10542b740d1878e0024223852701a2064608c836706aa2082068c019078e064422380d106be1e02293c19101a20a4400c85c5105109762e186c681a30f1c068835f088d03460c88291088e149c54e877716aa097437f83bb01a11dde0c882910a4e00642e287768a4f0f1c22381910a4e1ffc1488009049608844344527878e06442238009109e2d5415285271cc208841aa802a90d30d5444e484f83220a4400c85c505ea2bd2415c5830a2120a65e8863b04951ffe0468a9c8f3f020c54e478185221e045aa47939f3a0d8455147778eee2f423c0c63b144909763bb81fe841f083c12e41918bf606423bcc5150b991aee4e385cc848f00244524191878e06441b282468b1f352c4524261892e26e2108cb41169506461e3819104c21aec3c08779048e002c108848506be163c3c9890284c31de4123801903222b5c1e3800b042212141af879f13321aec2c787ff1052040c32e82608b1f04642c7482992c63cdc51547ff91e621944b2479f8032083a3c9cb9110ca25da3bcc01903222b5c3bc8a370b991e0600c89f08ef306444cc8a7706321b3e55083388d77267422045c782c21e7a123c5c50a2a084600c89d5032317ec0c88447048e12143d483c7088e091c0c88365146e002c24285c70032296c35d8f371f42040c32e8477089e3ffc27b821104c11aee510898b10ca0a6c1058dc71171163e6b089848a3f046416284e586ce0d5441744478bf61e0400c844689130b0c1658115105d111e26c85cd1e0a163c23289c0832317ec0c88885088e17140c8801909b214544138f150ca6) (ReplayFast.packedGroup 6 0xe0c01c82a5033e1abc0ff809315aa013413689490876399436f404d80720a94327826d000605c402682e902f60aa2026c00305e60594136817100720a9432782a9033e0ccc0ff828d06a20724012804d0b8628f2199c63b0d490aa63578311150905c67b681710705059600182f300720a94327838302ca398408d8ae3063e08ac29b8a0904f3170c576416582ca0e0a113c68d11bd016e04c88468073000c152864504da0bcc01c886900b6089c14889a907760e0c12981830616128428a84d30ce20c4c6de8ad304f1089e02d80390015016e136803910d2000c17982a900b60a441c18253044e1504162c3d51711089e220858b08761a1a02dc2a904da3e7401c82a500060bcc28f82270ab2155c1a88207045e016c014835f07ba21a45b982c5085e31a423342c590d219c45c489150589089e01c82a904da0a9428f851107120e1c220864f0706016c7308a09023613ac11342c590d22e242f18353070a1ef4436405b87060a94327819f11be26f4409805a855309b4152864f05520b14148825307063a5c01e81ff0a160ccc2828527155d0b1615280390a3e09b4154855906a208bc01485310006247c2d48f9d040e1504434864505e61cd42528641058a21a424e83530bc10b164348b72855309b41548291152a094a154c2a50072147c154854704da1444152864f1cc20134217841d10261a72154c2a50072147c28882a50706067c56a8311071500e613682a50c9e000c1798a8b191208ac1c180390552282457683d90b522e243388a7d0bc60c644f042a9800600e41798515160e3cf4599403984da0aa4545822b0c9e0e0c01c86fb00060bcc3bc42a9858a000c179826d0a9a32242a381f3151608ac15484a7090e162c207838305d205944d486c3083215ac1a486710ca229f41508334858b000c179826d19122a2c11582a9090e137a154c3831cc2046c438409586c20aa4280817b06d216842cd8977012a0b12144c221054a0d44144824a8eb706a420346ff898615043d246c3854a193c08a810f0f560c7c36146f7854a0894358828906a10c061c184570a7e0a94327800305e6044c18046c38d6a08ac352c1e306a11a2624185cc8cf70a94089804c8ce722444d789ee8c8b319c4c141cb89da072a320c1b30c7a09e46b9405b80b607fa318c42f009916362c68149027e2f5a2c6cc03028235b228fc1eb089a0d4228bc83b0c8a281a272c1d70913122426f44b789d214e4323850e8913075c24880ea890728440e8846d8a320fca1f3c46d10ba26fc4d78a5c87a311d40b24301863e0c021c2c9b514aa0c645774353951a0c644f94311817600dc4444279968e04b44fb427788ee16743db426d80060bcc2ff4235894a1ea2116ccf11d11087e53a89dd16e1064e1dc826882cb2b5456d415786462942082cecd1c2e04fc6cd409782be11741ec84c0806f02ec198401d94ba2c9454d89be801b09e419840039e6600341368003001a007404b8037020a0a445aa8f8b03f9041600e85fd001a000c04b801d006e08d44348104806f110400a8027005215ac277853715c60f6401b82c30522087c3ad81f103f9025e00e8003001a025c0ab82c316aa1bfc55b4157801a00742fe8003012e21a41a08157020b0414520409789de025c29b82c307a22ada082c90117362e8471d89ee812f005401380290ad6059457183d9045a02bc01bc0970a2d00760148003001a00dc2b5819313320d6c4818353041e09dc0828aa3003a146c5cc88ff147e27b471d8b9e820b0c440824277865a3aba00ec277003a20da188c821171509de58c8b151625064e001834102af20941614037868200dc006800302ae09dc0c983110ee6167c1614311804e00a401b80230fee003413b851f0d4a09a20c9c0290a3e21a419681d70d8609a41dc819284ef00dc00182358eb60b0a01bc32d001a055c4348003068e09dc01b88230ec2075c361823484ef3f142ff4235894e121c77141938a2a3b8a0abc00309de04a61a18536800700341368341000502b61c38384808b01c41a484888007003400184e5008a17f42c183f900d6240c244835313423a5c25383a6808b0034136800d000613942ff80ad0ad23c9c0228353093d02b6486826d0052009c1a38353046a280c18888308007000c2fe800302ae1d84006851f09ca0cb472c8131121a0dec1a38345004600a416582c30206167c2eb8485077209a4100820504ee02b4147855d0ade341c0948192854f28d453f831513c502b625b80ad052d09b64eb848882af000c3b08037801a23dc1b9400380060b0c15385ff05222d546378688800709b4006858d02ae0cb42728003076e00dc3d482cb05860f9c08185a50b3e168c0fa84b710d204d428a86310c810596277816484db00342c681570006160c1de40038f52000c1b941578b1a13940ab8483006e01741db826d07cf00343d4851507ce07f43238b2084db09b414b43e7865a082c76d8edd19de0f9c46b4483877a120c1024157801a16343d484870886055c1d3837311fa0ba4056464188da26fa2c6c00d094a147c25044e5801a01c41a1848881d713940754157865a055a28bc1b70ded1396339831b111a27f2233c60d0e2a0c221eaca7d153627821c2c349070a1af21e8c34910490b166dd824a825311b40944273911e28fc5ae872113d909a610282690401))) (q (q (ReplayFast.packedGroup 6 0x14544274099936202620bbcd5d061505c600881171015046e4068849005611d40c4411584562272089cab5085a2baa05bc15112c102662e7809585d2034203dc35f16161faa00ec01d11f1016e2b18561017901162d1870e80730f4c3b284bf0b4217b47c4401d8922239a001c003008a0a94205801d0bf2000c00e85bd008a0a94327807b00721a6408a80b7012a1d5c0e5800a8073007403d80b7000616f408984a10072000c7ce85bd02261a7c56a80450082046c19488be807300e4001801d0b7a01ec05b81130d3e040c02282a500b6237c0a78883013205da02dc039000600742de807b016e044c28a84a103661a7c30d8045054a13a42ad82f90b4e3e2401e844f00b605c46b98465158d044e02282a50c9e000c29f8113117102de03d8103007202dc10f411b808a0a9416180030b7a193c213804112de26f4045830b0fde10d42b283890a2207dc1de40b78006011432782a5003a01ec08d81130f9e11cc2ed407b87060116001804505e616e42fc801d054623ca022c003008a0644022807b0546000c0f685bd016d01ee01c807a8323007415185c111e502de16e82e280f727845998a330db629f2022c04505da00e403d82c10322145405b894b029e11942288a6714460ff44e5407b859200e417680450322145405b89d7000600742de8699078d0116176801d0bf600e4176820f0089000e03d82f30466000a123c49b141d08ce2fc807a843f145411940b7843e2972028c7990f1602dc234404580a2011453e42358156017a119c39b160d000e6468002841f083c53e422d8aee14a210fc9bf15ee1b6c50d419185e6064411a407b80722dea02dc1b3119e211c4d38a5514ce016c03d8258842f0c5445e420f9466152c4f04051948e2a3c4fa86db168501160b88339080e22f418a88b2807300e4646801d10d23634107855b00a20b0c16580450ad601044174045807201446468869003a083c36085bd1b1a338c6198417008a2bd41478fdc80a300e46468869003a083c2ad875109d216f46c680510ad6338c0f98253011e198c363802a80a300e46468869003a083c36085bd1b1a338c61984170fca0d24028808383e6094a028c55b0ea213a42de8051058200f43ab40518ab6351c331808300a1083e646801d0bf6083c6468483191a1aea107cc8d041d00e66468039041f0ba443441d78b8207b40cd4039991a00e20eac1e9065d053601583d90d5100e60a68038839300642e54039991a00e20dec5ad166d067e21086bc809b0ff40268efe823f2a1c28c8a80807321a400e811f007221a208fc11f0b7a156c25b4039803a17ec01c414d8bf6007201cc0390705025610b815f09c6169a01cc039012a04647838a38812b11b40e8852e80730a9401c831306160c241158095033e0e0c15283130616053c0818a25142205dc0a6882d025a21aa0cfc2a500720c4c1858309045611b404a89c90706040c0a781771001025653d801d070629d404a82a50c9e03c408d87cf023f271c34440958bce34b201cc039012a047c5128338823f146419c8e03148502564e483388073267c2d7821f1c4e29ea00ec11f007209b41748f9d003a025455b411f80060bcc00e803905d221a40eb85010b4605ec1968233023e163c6a5824700d608b436b411f80060bcc01c817b003a0ba4119886903ae0cb408f833902e306a4441411f8366233c5468a0700b60d3201cc11f00060bcc00e803910d2075c5c08a3313c2097c2a588f8823f000c179801d007221a41368a8d134e2a4c503811f119e295c5aa411f83ae269c12f8a06807309b401c8b55040e000c179801d023e09b401c8b55040e00740b8819f146a3bfc4f1419f84da00e45aa820702e213640cf84911dfe270a0cfc01d057905c653f860114c505960de82a68073000c1798039003a09b45bd8a8b040e047e51989e11dfe29f201cc03900060bcc08f84850f52145208fc11f13a904be0ea8a6a823f00741368a8b1912191c10c82f6809b081c0a786ac8073000c179801d04da00e402681d70a2e278414f82fb040e2a2c0e4404d809a083c3678a76809b1224644804d0a9a2a2c32385111e3e0bdc2d481b3065a173424285150cba0eb430d858c809b07ec0e48ad713421a4415485cc8073000c1798039039200e4026835f02e1013600182f30e6a007400182f3009a00e419681d7094a06cc70d80939542016a026c00305e626840268c9f0a3a007401c800305e60cb410784a51dc10136154852e807309b400e8c890a9a18540fd83cd0876110409780bc803b09b401c801d0dee1e4c00e826d0522094c1c182a5009a060c4c1404d803a09b401c8781009a0d7c00e826d00722ada026c01d070609b41488253007a0a2437b803900060bcc56a811f09e6097200ec04d0016013415283bb00060bcc28a828d00060bcc04985411a920072049c04d0072000c152864f05e60e0c335810f0d860c7c13c8536809b00e40268093054a1a3c188841b08420094318819e8127059404942a9893225ea0b2c16507050a3601c89d48127000c179804d0a820b1401c8170809b013404982e906ca067c56140938072000c179809310d207265c48673151105c656b862d0b99024e001826d00720a941c18165033e024c35781f90d39059601c83010cf5024e1c1810300060bcc01c8093090a27541f38b888127) (ReplayFast.packedGroup 6 0xf440d98e97066a16ec01d87c906ee017c438862f18d210bc155816902e50aa60f68335141e0aa41c2860310050e160d987c902662e8a1a9c1ed0bf20cd2072c1ed066a283c0728e9706a60e0e35b83698f12063a1a9c1ed066a283c24f83590366039474b85bb03ca00ec78c846f00be00ac1fc8c6906360f4c108834d90fa06a453b4211842238521a4c31102e705cc43e40e583da0cd4507849f01ca0aa635b82a881cf23d40734335894a1c4a072ca0f07a20d640d98a0f0b7607b41c781e903ca081414b80e518d222541b6846f00560c6c16083338d4631246a081431c290c6e1578f4686230cbc309430780323b32180c4211ff10bee2be8e2f1c7215ec70342f98fa2064216cc1db04a50a9637382a4847b08f473e42d58352218a0eac2e11a12075428341cb85560b6416a8623064a0bdc0e5828f0f5d0bde0ad831f011a19b2179c1511f550bb60c0824e85870d641b68f3081f707b41618f7f11de16ec2d085a501f50b867bf82ac858707b442f885b05c21c7439642c188ae0b0c30487650b463dfc17282c11ea10b8e1ac836d10910b7615582d885ab0aac19382d88597287401542c38c123e242998c690e290ab622b88ee8553080410281e9052e3c846bf42a78b120fe2054c2230151006e110801a82e302340b842a5865e187214fc025055a079456e427386da0d6405b411f84e6047c28e835f0e490a26018880d022a0d4208fc2a5023d09ce2e285150966047a10fc15b061d067e0cf8536823f047c28c84f50511047e27a85cf110e0d7c24c855e807300e410f85a1023d00e60af80388153188405442678ad614e4115802a843f0f4c229411f9f121f4464940f79e6e12bc7d540b78586229a026c003009a10cc05b851914223c12026c8690866013405b80f70a32242c450825f0f8222c207bc433016e01344348525015603dc133811f043e146421e851904e6219436986d5053d09ce4328806823f099c07b84330a3202dc08f886884cf10cc05b8519009a21a4055890b04be087c458425f8a32074c154411f8a4a1c0c40e8701053e25fa07bc433016e013428c8869015624a44d28865043e233205bc5fb009a21a405580b70a9a13a4644866515163e2410380f70876162c13d811f04be099c329886511f5099e39f8f1512d9097e4858241115d047e43480b7009a19944cf811f10ca231a08fc2a7125903de43484330a3a1464292854703b203dc4d5811f07d6235208fc80f12661b84372829e81ef24744cb8865118102de026843310d2149405b89db10fa2df43dc85190f6a0a7a05bc8690156268c4928865043e232a026c0b704be10cc28c886905aa013407b8d25040e29ec77f8a3081ef146427a826701ee28fa026c2d5016e097c219851910d2149405582cb009a13a408f80f70a32292439c873b053d047e5028a910e420c6c53887110a65013616a825f0866146443480ab09ea047c51f804d04e50b5605b825f086614743928869015617ec21d82cb05aa15342748a8b0b163e24103827b05ba3bfc3298a3485bb219416e8a7f0e4229aa16ec291116d0b5605588690bf60b2c12f8a7705aa28b416e872716c10b763908b4a85ab0134516425f8866097c48542cb816e10cc12f85af0a3a1c9428c886901561c3416588991072211402688770c7221aa165c2cb10fa2a2c10388431dfe20f44198f1485970f4c644835f10b23efc433425f8a32097c2fd89de84bf1464413825f01ee264212fc0ab10d2097c1e989e302ca273c32d89c284bf21a464489da816f10cc28c886901562054485825f0bf602da12fc0ab0866146428e872512162054434825f059624a448b897f12c20c5432d8954859721a428e872504be24844b28a8b040e1cfc77f8f151235097e28c80b707a632241af89430d2a254205bc929122e013405b83fc843f0894358866d04be023c45a8037043d0966112825f05260b64186858504b10b1654d86ff1e290b0e11588b48583115c3f042738a3209cc5cf42bb8a82189a02bc3d30aaa1f6c2d0805685630cf44ed42a9867a277a055c003015600641fa82ba81570ac415d82c105860264055886913b20a6c1548b750fca2db2161c2c10576026405585450d2a173457f88ab13b10b0604c80ab08510aee04c80ab16550ac604c80ab14e909ae158826a8553136418c82d485470064146ca5b0b9d0a1e27488d0815702ac122c019086502ae055800308660a1c12285af0a3222047e1828d16090a1e28c89de848b146449840ab848a02ac2fd8aea8157000c2e289b314a624dc14d886511ae0a4405581d91e81091615282a9048a0a1c2d785cd0bf60a3431b428785361364432833d039e0a8c18c86531e822a6c19c80cd050d0a8e2d7828d0bcd091615482a310d2267c4ed8a8b040e209c0b7898b14d2091445742a990d2000c48582a70bf6000c4b642a78aea149449088150dde1bcc14f42a59eb6380c151c5fb13c50a7e7248319066e06940d58f5f1eae096c2068dd8851b0a6c15d424183a60902144c8290d1109e600c8f5a84db11dc402881a84d713c435a425f89de2b3a055c00317a10216055808484bb01bc3d640a99c561bc202bc3b30152015a12cc06d060d08ce4fc8592843f035c135420f8aaa1d541ed410f804e043c33141cb844a0c842ae83b0832321c45534099813206261b285c505d2)) (q (ReplayFast.packedGroup 6 0x10ec21b83790052064626b819084b708a42fd803500ae05cc01c844d04f60b2c21d869b04b60642165c3f90e563e9406b81fe84f71134009803b1aa908a6001814c808717ec01a83d300860fe4114843e84b7015c01c85fb02ad05ce01285c6829b17ec2968052810b17ec01a83d300861e941158583010a1542021c3d300861ab4337853b029a154c2a8843f0fbd023e0b989e880af17ec02b84d70522015c21084370b15015e7158057124e38ac25d845d0482023c165424187f20a9c17a843e80af015c001805283fb157431341ef8972190a01ec03d01e2060c08e41cf81220c1c15c40a994b2073c066824111ba02a44dc85fd05e22c1458085f91f3a07b45848aff07c207f4581827b0d021d2a054c0a910aa073c001893f03660484083877a81532bc45808f9d15fe16d412088dd039e03342fe85f9160a2c2418c86530bc609ec261887f07c202a458141cf819a0dbc0668a59039e0c4c18c8317137207bc50a41cf819a073c4dc82f1066e09ec60d8b00839f2c8c06685fd0af22c12066c2410efe1e0c583833b137216bc0e78b0906b62bfc52c8319066e3d6c2f085e30672096c20680cd032a14647b1435b839e2c1c04a8b5e839f090446e835b039e1f0458041cf86b61494583833b1372000c49f8241142a296470183151f420dcc19c833715fe033477f8519039e379a1b9c0951c050d6e583833b114a26e219dcb070032172c2d68af084832964106c35b041a26e41208a15062a0cdc140833a848309041adc003127e08345838869137221941ad424184820cee2fe8b0484830a0410689b9046e000c49f833b10ca2bfc174800b03522152106c20d142a09041b98b0505020cdc18981ef83de2c021b9c5fd04832c1c00c8f5b1612000c49f84fb15fe17ec5828c8f0a821db4580420d841a2c0c1208fa103a60d6e1748afe8483000c49f420d8a4a08341ad85fd041b0dcc1068b050502000c49f8241158a2bfa1b9c3730a4a17f41adcb0715520d6a1b9c525046e2a64582875b10a90dbe2fc8b0886d31d145ff4271860a09c21adc5fb16110d4e25483e286972034187434989523c5a199c5f312d5030e0fe80c3187237e2061c33318460d246c1813f01850d261998c231f8e34a40a280c39ce20ee4061433581de078a07cc0f902650cce02a81a30d66050c7e38d28834f18ac0d388c2862315a47694307831a081c4b8430382be1e420acc5f901f70bc407d40398072002a054c25304960234054404f809e1a5c03689d301e2140a027c2e9009e02440ac8d0706060c1c1ad83e302f6140c0ae8621031a17c461c81b701e62a9472f4307809e341c181835b060d0c0e46180e306050c1e02781590a06341c1f18d0709ae1882181c8c306c2112a0bec36f02f9043e335810e859f021c6c982ce85f30cdc690842a85eb08741274161886a0d8c501414d82c20532170c36513750b261f88442821304243cb41018b42168c08041e388ea302a0e1c1e303860d42039c073028d0b0e001828c8533004c56842898952134a119c02b10320a620f7c2f103c103b627487b31f890396178805e819316cc169402d9f3a059c22c84570b4a16842ce8d070366134423785f90bfa3c9c1b48985036e30e405782c30e8603b42a081ef07b614f408a802d06ce0b241a580e50d4603241788ab50466177c48481d3115108ce4d68a9b149d03267338e5d183a398c0648e5083df16742fc84590b420d7c1b682e3123e07bc14440ed88ae16847e2853901da08cc78f42c384a6002a11ac00f04690b0611283ce856b063c0c580f10f190aa65128a7a83371714219800901a2006428e84e915161534154819b0a1a07044d083670756297a154c5a908660aa42e64231801608c2154c48501a200645458c89023e0aa42f581c10ae6066a154c117100a19742ce866884670b8c0e0835f0a8d08466218c4909562fc2105c00305e907a609f8141181d075631185a30aa905ce0e9817283770ad41c541738006243a0b4c30319c104ee58681bb02d204ec0a28bce82d306ec38f8bbc828f1634587410988f211fa039c0730415039e61c818e81cb0e9c32c8093031d032e57683da8127341c7f2408b9d2e0da202fc94100be171425289b1060d017e02f85fb00be024c1488de50bfa129439a829113ce07b4065808b0ffe1a840f2845f046604442f581d505f21bf43ac40cb93ce197469f80e70211024e02f85fd0e6a12940f6809303ea3a5c58889008127017c2fe8735094a279c0f681e50126022c0728373094a115c3a982e1092a1304065820881cb197469f8975162d024e39a84a501160b8c58b89750d4234fa045c735094a06cc0498e1280bf07b419a805f0bf205a40f68335141e022c07286b7040a23d461c8ba281cb0cd4507849f07a206cc07282e11745039613f81b30886134c0728332811707b419a81e903ca283c0a3808b02d307d46f241478d6e024424f818d06b205cc0a3836d113a0c42045c1ed066a283c1e881ed066a283c24f835903ca05cc0b481ed071e22540f28335141e127c2dd81e9040a022c39b88d308de0e3c44a81b3093e0db4161881907ee0c6c195834882d306cc0b44173866a16ec1608457063626320b4c4d304221a8c62481431a8103962698c5d01ca28ec39f40e59576312202fc1ed066a07941a980e5141e0aa474b8383093e) (ReplayFast.packedGroup 6 0x1d5417b86e8833701841ef89870e85062e04d811502be0c0c0c58d07033617e4156419b80c2057c3b181af00060184319815f0ec628a4522819a835f17e41e584d70337057c0c584bd0b4a094c3f6830a82eb01a403383c4822b17e408a41718e8e1e6c18b8728813717e404d409f8c460acc02d409b8bfa019403387d3013605c43a6409b813605d404887a10336027c263878e8337024431181d504460acc1e1417580d2019c3e287d3022a0c0c30c87be822b1f4c050c74d00ca019c0b8409f80ca1dd43df85ef0f41026e2fe85f9022a17e40438091046e026c04f80a101460184032874d0eea1f4c0ba87a1035e06440fe87b882eb1d34032806702be05c63268190823f17f408ac06900ce1efc3e286190fa5025e4bc8f5c803b00742e28097134102d611287db0c1a14ea055c5a108b6115c22c8223041e05c401540978a3a0fca00ec097092200744a9409794c6007600e8f0b138500762d7804d10d202d408a809713ae047c1b3801d04460fec52f401d8156171400e85cc812f275c04b411583223c2c4e188690a4a02ac2d786ca816b05d428c80b50d2a02a205ac0b50156045450989b711b60c5400182f91279045605a88690b8a04545b1826109163bfc38d8b2c822b27045b140b581521a5443485c5016a2d8c2458665165902d605584cb16c502ae055827b023d02ae05a80aa812f0d9c04b815f022a0d2a05ac2c30562097c5be819b170e146405a42b18562000c0c88dd501850ac62d582b103920132158c00304be0b0c4918f5b0032146406181d30642066c1584321957a277c78a8a7a8587000c12f82c30c6e226c12f896d05871714161833309b10b0e13c886504c2136212fc003018617ec27d801904bd09ee00c80b589f60b0a059c27b018501be0378071016602d40cb43119a1e030a17fc34110050bf618f82c50686155217ac021003e0a32111c02909e2088a15dc06f0575088e11182ba858b00ac4068cba857b1fd40c542bb8a721c8c29e428d8056275c08e41e995c207a414642b58036002a151c9150df22d1a146cbe3029235da145c379007e094a141c27f074d09361268f8b03fd0746141809903a10a0e068843284f73cdc0c842278006030a0f7c025022203cc11341e18a322dea0e5c3691ad106fe608874f1af106e608586b8832b225c5bb415980060ad20a8c2f10006091c02f40fb8632194c19c828301f5010e0218a96821f007c087411580de045203dc07b08ed02b627780ac81f70a6c54d8f15067a3d042068195037103264ed8b7d063229da061c2f51242259406181910192349410380fb12d63bfc151890a81f717e4064c96d01f6242c06181910efa28044908525037e08dc77f8685019103ee4b6828b12ca13a407d854103da06b207dc0c3140225b47fd894c8187030c4b284e9037e1f041908555044a1d544b6854101f63d7c4b585b902a20aac31a8809069d05464b281bf12420b2c4b487c112da054448540fb92da248418c81e11215030e165896912ca030c7ce89630a3624bc1af80fa82a3342c54d82bb12cd03ee05480c3059625a44b28f9d12c614644b585f912da248407d890b141e0564242865681f70c642d985e10bc6150c4b382c50e7d030e13d892112da030c48583190b660b2c4b480fb1312259a07dc9650186242c4b68921037e03ec1038225057903ee4298d468187030c4b389651f3a39e44b140c392da25947ad896b018603ec4ad40c392da07847ad896b12ca13a416581bf0dea030c0c882ab0c6a188c2aa81cb03dd030e7ad896b0a4a05444b281bf046e1a1417880c282a324840df82ff029e054440a8b590d2d07860df831305ba28020dfc965037e0a344b585fd03c224844b682f5113e25a43ae807f1215078617a854d12d21504490896d051a25ac44f8a9b12160bc416b831303c2280217ac2cb12d2259c146896b05fa242c4908d0b05e90bf617e8964860f17e418842fd851a25ac165896912ce17e44b6854302b22534425895a837f0a340df42f58bf225b2165c939051b259404c8963051a242c02685af059625b47138969033602a424b84d8859717ec04c8963051a242c2d78e2712d10a36146801919d62562146c0d105190af65ca8190851709e44b5427b8bf20a344b541bf8bf225aa0d7c59105fa19342648597037e3c340d7425b85160bd2061c1ed018506460018911042e262c0c8822988f602a20c8c22906ca28ac0c8825b1465064610b80030322244212dc25b146234b410b800312220af40c88a3284b7085c12d8a2b0bfa28cc026827b145a066c4e0427b8bfa28cc10b8f051315085e13d8a330452091c0018911042e02a213dc01907ea287a114c22904b73e745164229941a08a451983af143d08a6001891103221cbc07242179a66287a0c8c98b143e04b44ff898b0bf218a451a41579a6602a20a6c5f902c9035e4598217119d016e02d87e6811f2b045994085811e22ca02bc1071105010e01a8a2080731e54401403580ae17ec01a804306b2115c1b5835f0a9e00e4001873d029a055a021c057007217ec06b83d3010a010c32c8a5081af17f42fd80350452096c06b803f07f20a9c21f8b690a1207ac4348b7a81af096c1148057007217ec13d83f90e56035c2c5899d0b2a015c114803904f61cac2fd803502e602c40c8427b8bf600d402b81730a06)))) (q (q (q (ReplayFast.packedGroup 6 0x7404a809a803b01340e982bf041a0cf44e7801d0f4605d2026c07f0bb22c9c04b804f009a275c00e815102ad026e593807f0bb2025e4e7812f0536371a027c8ed09ea025400e85fd009a013c062822906ca238c0358443012e007404d8b270dda04b46ca85d51b6d03164e78095812a026e00e85fd169d025604a804d1692026c476804f02d601ac37680c482d70d940dc80a8818b013402785750726110c5a98575003a0ba47ce82f10ad23b242a18b5a812b026c04a8b5305020cdc18b8313003a16ec17887e9042d025604a8b571f3a2d7204dc5f9003902562fe801d803a02545a4401d96a2007400c8b50813307b44f5409581322d42034c4db09f101860308f36809b01342fe8068809b000c5a880c310de0254026806b0c4a17342468b26809b0d9402640958152251c593404d803205ac02689d080d301a400180c310de041c0594069813601a45a78a6b0006030c003809480d301a44e7409b80d2273c5a8809902d501a61558019013621e42dd806902f205da034c09b169e01a45a98313018a21d42a185e10b622182062c313013621045a78069018a0b5c3fe40c5864a1a9c15586230582190c0088027050e21ca04dcb4f00d22d4c00c82ab013603145398749118a06841898325033629bc31182c10c860044013828714d9066e2a185e10b622982062c01905562d442dd819b169e01a404d88ed0f462d4c1558313064a03145a686230582190c0088027050e2d2a062c79d0a860ce440b83370bc206ac0d2827d0b62179420280c4834316ec155819a82ef05dc172419b8616357417882e483171214662409b8136101c5354069803201a20bcc2f110f105ae166804d10f6000c6fa80c2813f02a408580c280d72ab40358f9d155501ae3b3809f02d601ac0bac4f502a105c618b82f8813f05ac03582f100d6089c55680a9013e3c9a0b5ca4d02d626ac470822682d72ad42fc806a813f12147a1406b813e2acc03580191565027e04c8ab280d70074555405b844a09440358087011a027c0ad805a82b305ac0ac821882d716dc59980a908a211940acc5b70a29015e02b80c2824b3bcc77c84ab1be5047e0848b2c822b341c69840fb98c236ac09e8e2081a314042fe84e101322dea021c0350086014c1e484d08197007400cc0190b9e032c0e88ceb048a072404c81bc819700647ad8a370b9d001e00380fa818b001c0ee40a583660822051c03709ad028626389c2813706a45354097891e2c9a04ac5f916a501fe5a9807f0bf62d3a03fc07f013201fc5a485190c4a172a03fcb5300d317e45a84067856a229a031c23b047e3902030c103039d006e0df813f02922f92003c0070f72018c675801b00ce001e00d87170b5e172c04a8061000e006c3a687170b5e172c3dc851900d2018c36687c10c4e214c3ee40618e9a192c003c7170e9a018418c8a9b0e9a006c78280630a4a001c05280a30a921a0c7cc8ff7024a0b42030c7b9003601a403180610fe6000c3e089310daa219404c87d880c3018c00d80690cca17ec36c806110ca02643ee4069814201a43a0807f0bf61cea03fc01b014201a438585af0b9614643988f9d0f7101a6031801b0e9a01a42d784a303b2373c0308ce30f7101a60018dcf0db9019e13c81c90b5a1e6a032c2e704ea0b92031c01b01a207442e7401b80361d340328063035205e200dc01b0d550186001870880371f2c2fc801b0f42019403487d3096a1e3a00dc5f9022a006c00580670b760bc4030406780361d342fe87d30d921f1403f871680c30aac030806500d2018c3e3815f064a3784654830f07ae076c11585350d261d5a00dc5f9018a026c04b806300d2019c66a801b019633b453c87f0819701a404b80630136047c67d80cb035d047e04d806300d2025c00d87630e3a33b4062818b02d6326c0658cf902e2120423e8cf3034233da062c18b0036026c04b80cb0bf2018c03480bb0ec605ac64d8cf9065e33b4062841f023e33ca062c06900c6075204bc0cb0036062c04d8097018a17e403180670e3a334415c806700c61ba40b58c9719b23c7c399811f890205c2062c09b003617e40628fbd049d0316031809b00ce336c06585f919b2066c6684097812e16e43dc40978036062c06285f9098a047c67087d70426025a08fc0cb0bf2026c0328063196632d40cd8caa8197062c2fc84d28037062c04d80cb0bf217f408f84190136062c06585f90bfa047c032806300ce006c6528cb30d2e0634112821d04de3ce40208cb5195a09740ac83310c3632ac64885dd09021e6a0acc6351a0e257200dc0cb0136018c033801b060a397c6678c390e32175465b8c97027e335a00dc01b02b6026c0c580cb02b2280c020816981ce20c20acc5f90bfa0fc408fc04f00c201a4031806707f233543b1832b04420874138844719da33ec78e8cf90bba05d2065c5f902b2047c0c5809b03fa083c374816904460f7c06587430b76058a111c09b1995083e1828225030e341c1ef41fd8136062c0ac846b00c21d0c149841b130d056604d811f0bf2332c04d806300d21d8c0338cd5060a33b4112818b0bfa07f208fc11f02b107f6031806900ce33544be84d503ab33ec0d7ccf9033717743e9415981361d8c0c5815b00d2018c3b186eb197e04cc64d813f027a33dc5d9847502b1047e0c5809b033617e408f8061044a) (ReplayFast.packedGroup 6 0x26c0278081006a004401d8041002a02c409884a5036204ea00ac03506e20b441b68015009e026c2fd81bf088a0c8c3cf8003084a0a440be8177077e06941f480d4806b17ec01a809b064606fc3f18777009e036421280531f3a0b42029c00309ea1f242188871191205dc0d08a9d047d00d604080030bf606fc1b583f1086e0b4464481a109ba1f8c151877709ae05dc27e81a9006a014c04281af08aa025c06141af83a2251453141a98546030c0d7859908aa09c206bc1b30416082423a8ba2810306fc04d838d01ae020400481ed0fc614442ac843e810307b42e080090fc625cc04087c90ff1035e0f687e303b1013e04d81bf009e00541b681170ffe076c06b81ed0351076e16d829d03f6057c5a240d7809e1ffc0df8c890fc6076400580d683b314442c38b6881af013c0df85fb054632240d087ff0006076406b404f8012026c00181bf035207640f581ed03ce0acc2cf85a9009e0d0c64481a103b608bc2fd835101af079416884dd041e213406b42b3837e06a40f3809b00121f8c0278583068e14320d4c7e3105606fa04dc1bf00120ed41b383a90136297c0f3882a81370d941af81a9037e0d9c1d4877700060b4421c8355076a0edc2fd842500120a442fa82b305b6075c5dd81e7005603bc04d42918f4e32240d0823f89ba13f45b280d483530edc0df829103fe08140f6820a834b0df411f81a907de06920dfc1bf05610ace26b8176837f17f416b82cb059a0acc78d8a8705c217e416c82f7064606fa17bc2cb05660b5c5cf82c908de0c8c5968ba502ed0b861598a8705960c642fc8b9e85b30fb401b844a85af0b2c15983b706be0ed42fc82cd058e0cc409a8f95028e29ec18c8b8685a70d9456642cb85660b2c2fe89de85970024507849b0bfa110c1b5815085670acc1658a0f13b50b2e15985750012126c11d844306d605444f242b38aea0acc11d844306d62db2159cf1b076a17e41598b7c857f05f423b42b38bf215d4166835f058e0cc453b82cd06323c5426181bf965a1b44084401b803606fc6e0813d18f508f611e812d1b52095c5ef42a784ea3b1a14ec40f0f4d0a6e10b821e85030e4c140428587260e02109c393042501ae1cb806a85070e540354275873201aa137c39d00d5099e1d2806a84af0e7c035424f874201aa122c3a300d508f6247806a8477146c035423989521182111c4a91eb9007625e801c843f12fc00e42198982007210bc3d3003907be267801c82bf057c00e41c388ba007208acc41022905ce0b981ee838307040e141e58bfa0b820e1c1e5038501d603a826683b717ec062406383b6018c669823919bd018e031823c8393021c1ba41bd850601aa0d7c29d053606f206bc1c9053a06bc06b82d2841f085c10c81a91a72088a0edce41198e08ec72541d582622e8a06ac23f03a60912043c08716a90346159821e810f0a4411281a1060a081c06a85d901a20b44043801d093a08542a083bf163e162a043c225010e034416881a1040e1ef4114408781aa17641128305010e1a5c00180350186006605480190d7103562fd81ce810f0a4404385fb16dd021e06882d1010e1d0c12781a1040e13740db80e303a9021e06a8087036d03560da80e301aa093c3a182070342034416884dd03ab20fc29540cb84c2014c0e78271056216c42f18f15062602640ee405389861cf415f403581a2068416880c5006a134c02981d501b20a4426e858b0486092a062c0c50122032c01a84d300a6075615382528197032c062415d82ba0072065c19100c2030a062c0c50196098427280c302e20be40ea417191c20772065c0cb018a073c0ee88e10595032e06282a30342034416884dd0446083c531829b0196289c00e40cb82be1c12062c0c30342034416884dd018a05c40ea81db0522092c1038da7050a032c00e4171818a09840b88190818b03440d082d109ba0314491801d057e11547898228818b068411b81d104de03140b882750556248c00e82bf04ae369c24984b0821b353400e401980320432168c01916e5023e00c808e812f006404b42c38032215a02bc01900ad0a8e00c82a28583006418840858032021206bc01901ad014600c8050857f006433842bb80321e12158c01916f5095e00c8256855b00642e842818032148213ec0190f9909ee00c8af684f300645a142758032288a138c019166509be00c895684c3006453e425f80322b6212ec0191369091600c88d8847f006449d423780322b7a114c01915d1088e00c892a8433006448c42178032243a109c0190a45083e00c89a6841b006447c41fd80322e120eec01913c1076e00c8aee83ab006452541d180322d1a0e7c0191711072600c88bc837b00644c941af803222ca0d5c01913e906a600c88a2834b006440f41a180322e020cdc30509890626310801c82fb115c00e40cb829e1c1200cc0190312032c4e640ab88ae11642d082bb0155046e15c822106b2046a0bcc15b181505de25d801c82eb2f2c00e416b8fda0b620abc1a9020e05f2097c033055618bc08dc36d0235047e31788028033006450b40c594ce0064062811f14c903162e280c4823f285c4a783650c0d03160658a66814b0cb40b2811e8137082c0524097810a074c27b87c311d5025623180c280ff077c208860a809f1294424401d94d60074113404d85e2091c4eb805e803b)) (q (ReplayFast.packedGroup 6 0x16203ec26500fa084a047c5f9003101ce039808f1d7102566ce8ed108fa3b3a047c2671d65021e0bf81b280a715a405682ea80633ba477a826f18e500661618018803b18fc03140198032089c00e80528033021c11382b70032007401882b1011e075c062408f803a17fa00cc019010f083416880030129006600e81cf003a00640c886e304c2000c0b780c2803b0ac4018801d06be021c3dd81a0810f00742fd82d100620d7c15d8e78810b135c10b806382fa05da02bc217053608642d0819e806300c4113403381fe08e2018c03102161454662403184f634cc066401d8bf607f403180850006030c0188f37045200cc0d085fb09ba0aec0f085bd010e007438380a8803b040c13e817d057e0eac1aa836700ae073400e815d0055021e1e0822d16c9021601981a11cf2018e16182d08067098401882b10ab6351c1038eff19d60772018c0030062064401980c3041a1b8c0ab826080630644018808500c60ac2042c003058100c6018800300ad0056238817f002a05da040c21104ea3adc6ef84ab1d6101fe03f844280f72cb42638b7c80e701cc12b806b188901ce1538c4a80c70c9c04c401d8432291400e4019800600c406180190bfe018c00180ca80c717fc0438293044a1614125405b9b2a3b0c0a0813f188a199c70840519c5a38942558dcc8087009401484f1005608ac571853d08361e9a019c2270062002c17482d108c60832018c031008616fc15586c5044200cc1938051011a18bc45340518062010c2df82ab0c5e010c0198031064e1b1411088a7008600c440880510d8a081c03d85410f62057c02d814f0986026c08b80e704a5014601880430d8a088410e82071022056c15585bf00660c9c1618091025e058431780970515010e031804300a20c1415c4051808601444eb811a80a301cc0218091031a040c34b803100c60ca4028816a80e7010c6838696808700c403185f100b6149400180c3058601cc0af801d008606240e18071058a0f74683869280e70b4426e827108aa1f0c0ee4063926a01cc103821d00c6092404b808f010a020204dcd351226097a042c05b0062000c06182c305a202140af81ef0579023e0398207043a018c12480970586016c00180c30b3e0c2c047815e810300c404085f6812f00c449a82c305a2016c001811b02b2025c68c85f6812f025c34b8179031d025e07081a680c720c4039820700b6000c06182c305a2023c0af830b0b4a018a047c2d1040e021626e8215078209741ab823681030b0c168805b09ba090c039407b85860b4424e805a80e7092c18680d100e607cc0fa82b904a20234308818303a901ce01883090b46167c49a8987051e01cc2fb8567056101ce18082b080b700c402d81a080630b0c168807303421374018815f0bfe021c18585a504320efc25640738062057c112830d010e17fa018c5ff006208a404381cf00e606840e482dd00a6030a039c3c10ada09c2031c5e90431005600a8ebc8087057c10f4031812217ec2fe808704b600c412c82b50086043c335843f1405010e2fe808704b2010c2fd803101220902029c1cf02e20982026cc7d157e2fea024c0491c3e38bc12b8c088093012413a806b181d012660282671c4500d66ca81371c21005676284ab1bc5004600880150bfa0b4a00ac011006a0054177804c802b004401a801500a606fc78c80090fc6018c05d80b1082a3f1409a84eb0b9201142fa87c902b60fdc21b81b70d7e274c14b804880c7004401a801500a606fc004806309d617242fa87c907ee17f47f2818e809317d4068804900e6233445888bb0db623a2039c23b11e1018e0088035002a014c0df85b90012144c0e285fd00e50126024825700c501ce03d80730b4d01ee1aa8359088501ce015884901fa1b1c24d80930f920fdc0c34053837e00442dc80090fd61f8c0e64035802a06fc01a83a90eee00d40df8011002a0ed41d48f270bf216e42fe835f058e036478c80090bea3f1c7ca8053082a185c7e28511104a13b427580f1141e0a840f98983067e09340394053806a0ed400881bf0bea00541d485b90bfa0d7c1aa80d91e3200247e38053010213a403d40818cf2286203dc5f90542353c55c82c70012111c7e2882509da13ac07882530ff60cfc0394053802200d41da8a0e806b00d42098f2f002100d63f181b300a600d4027405380a63c640ba8349010201ec12b8e1d0956372203dcbe70956301a029c7e3002200d42218ab1002a014c449802501e201ec78c804f0baa383412b8c008103303412b8e2080a7004401a8787059205dc2fc8322809f272411d82a8806b17f4008401580220d9c1b685fd08850046008801505a60aec168401587520d9c0df8777002200541af8d4f07520d541b383b5076e06fc004803508ee014c16d804e80a730cc191817702ea1dbc004828703ce082c101404f82ee086426b80f10b7a0734015403586be11246ba8ab9084a00243d383ff006a06846198287039e0ab409a808f01f62f8464e80b91b6100d61af8b65045100560df8411082a14440f6841100220b4c1688f19002a11d430d8035047606ac11e8278806b0d5400a861b08ea010478c81bf08221054288800903ce212406b40159e3206fc20884150a22002400a803506ce04d409d8f3503ce297a01ac011037e110c0f3836d00f500561da84a48023) (ReplayFast.packedGroup 6 0xb54531400f8002001c00182351f3a017a000c001001a0164001800f066a23d40d9800303320072007c007001a00041dc80590006003c07a834500ae252c01982a4801f001c000800d0772000c0078c4100460abc0f18ba28047001c0338064801f001c00680010772016403584f500ce000c0118061099a003c1a1803f06c6206417385a705ca07144c0853504660344197403f86f600fc073820480c3000400683b900b2015e00181b309cd003e011800d00020ee44a5800f1a0e2e8a007c00d000201640018007099a0ed403380ad00d613d426b80bd02ee022472c8223001e0aac04b87e9038a18bc279819b032d008e003800d00020ee41d583b500ce02b402c806b09ea000c5148c0b01e203cc36389490636015c17382e505120cbc33a86230a6214d421183f90cee0812000c0ad0001003e003806715ba0aac53c8a828003022c000806b09ea001c0338003053e018402f807700da003c00f802300e208d474a8080811701ac27a80070006110c585805e80d72cb403580a9001a121479e406b96da0ba40068059015a15a40ca80b704fe3aec12b806b189a3c640004077801a127c003800302ea01b402f4061800e000c03b805e80a73b9477884ab1bd5001e09a80071f3a01840bd826900a62502030c0071f3a00340bd819280a707c40578078803b0d3468e4007811e027403080030186025402980071bda0274006800313b208ec35b8d42800f023c04e8061012a014c00180c30206001c4ec81070476209c6cd81390116312a003c08f013a018404a8053003a0a24003812d018e3662003c08f00c2000c061800714c5007600e80c1025a04dc7248a628183366c6c8801100d60002029c003018602b404789df1662014c6fa812d1e9a15fc4408d8f09860434196409d801a016404ac0a9000601ee04f80030186062c006c09d001900d60478060801b00340008f19006a04d4104405394f60c644ef400d819202b4047809d00f62de409a800d0146032c75685771d5d0036056807b018202740478b79165a0324069809500a6003408440d3806a15dc08240c9813a01ec04780c881973d3c45640c180f609fc060824f05063ae2060c07b04fe3ad40358ecc817f27c40054017802e00c406380ea810b0fb40db40359f2a01ec01a8075837a012e06d8078806b01ec0478d0709ae027409a80350dbe0eb40524035811e027401a859f009601d403d83090c761e241004075865a0fb401b87f102c6260c17681b4809731040568f210f120812010c00b0252229a00bc021002e09141418c4e8043314c76a826f1db9005e62a82751dad004e01480210026005a004c69b000601d415f808f053201d4025809d005202c41c580250266034c06e80af09ae0fb40868063017e00240428831046205940848b2911cd02fe17488e480eb05ec21880b10096037c1ff80290716034c01283f906a601d40478133017e02740fb826b014901d605880290096037c21880d307f20d4c1c5808f00260084012831f01620ffc057807b006a15c4033807502620292025c0cb037a0304012813302f6012c066c1bf03d1032e0588029071602fa018c031019631841418c768197091413a8eec818f131c03040c181c6036c0588029071606f405fc05b039902ee77a813f1b7100660d68018816f0c1c00c40a7829a0062016c02d003102765078018812f18d400c407b9e4e0062039c5d30031019e2dd801880b716e400c40598936006201ac5d7003100be2ea8018802f02dc15a4015816e019a004c803057d00160768018800300d46228001000a18fc0394005800a38440008009006a187c02d849f0366341c238801502fe0ffc10c4009800a384401a8c45000204cc0138d07071601ca002c003006a31140a4814313f600147614001806a31147638009000200bc00b8d9502820eac761401780323104683813505be16ec00b80f902a500be00c8003006a3114708814313f602ec69e8f7f048e03bc0748120800b0cd469e4001803200d41de849b00f63acc7638009188a00bc27a8361050219f432f86610c1e00041428005012e016467480bf018e384414a8501022a1a2c0c08100800300647638035077a126c03d802f09ea0a0432f860f0cfe3dbc1b0816d1d6617e462280a7013a102420180591d8a3af4000828904aa05546f1407b800600d462281b3024238440a18d3c805f006401a83bd00063b1c00485f9188a00bc6ca83351a7a050c7088d071882135c09a813305be3b140c4801700f500be00c816d006a0ef424d8003188a049c09e861f1c2206145148e9119d20f94060802f1bde025a01ac0cb0772032c3c480cd006a181469e40cd80063f1c69e809f00323dfc0658fc70f12384424d82351d2e04d40a881871f3a0d32065c0190f123844761813f028a365469e8a0f0c3502ee02a814313f6186c69e401d84c60072030c0190bfa000c05d80cb16ea2e1c11d80c3018a01840898f8311f603340468fc10b0103360658b75170e08ec06180bb018a01847c188fb08621f241bb8871068e03340c885551cf22e0a066c0cb00322cd453f87d50db603944f140618faa13fc0e988fb023601840c840cb9f3a2df2062c0a90372030a05dc88501862df400c87d51bea278c7ce80e481730bc400c40ad8bfa006204dc1d311fd02667e68994806700cc0af40978182))) (q (q (ReplayFast.packedGroup 5 0x1c3688f19002207a2002c005001e3c64004400f800a3a5c000802304fe077c7ce82ff04ed002600280271d2e094c11a8001000e008c368808f005202b403c803b015e02c41f68c6900121fac18e800f014a005c009835d05d208bc45a401780460d641fc876f0ff5004e01180ad000a01e4004823500761fac003808f07da009c74b825300060ddc13683470041001600380230da20014001808f005202b40178f9d002600c401a8049027607a401c811f009e20943e8808f015a008c0868017006500d600380230da2001401182ff027500ce595823b166100c600380230da20014001808f06b20db4018865503be00dc09d8147007a1fec0b2403180260db40568b0b00460d640178f9d000a00a402481cd05c600ac4c789c9009e01a43634013805e00a4056807f039a02b42218b0b00460d64047832300fe0db400883f10056263c03180f1002500be00380230da2001406681bc800b02b40118005012601d2016c02d1f2a1e241de402d86aa00146838390800307dc000402980e60002013c1f90001008e0178000802f031c0184013824a01341378052801f016c0674005800200bc02d81b313ae341c6208005015a023c0078835002611dc0168459011a024442480ab03ce2142009c00f000606cc0028185022e0444009801717b20a3200bc013001e016c0d98111022e021c0028f9d0006275c003802906b2297c17e895e802706cc0078185011e341c4eb883518820014056856f002d003e0028f9d0006023c0038085001e004c5148948802f000402d80830a1d004e6208d0703660014003808f010a04d41678771031a02344eb804500260054001809f0165004e02d80050006341c00380ad011e00a401383c30f2a0d0405a8a9e801f31040d9809102d2000c02082b91452275c02d8123002a1afc3634005800202e4002400d820602ca002c00f0366003408c808f1a0e135c0028012801b023c00780851a0e135c00981b302ce11dc0068359005a0d7c1b6838b002a3a5c32c801680270afc0438174800b023c02d80ad001e021468384d70366059c0098093009600cc005827300b6003c05681b3011e341c26b80850126012c019800b000a008c0068103120a00c40508ded018500ce0dd80168027003c047808502ce06cc1af800d06ce040c52f80130165008e00781b30f5202b400781b318823c8401a816706be0d9c52f81e7011e0214009800d03fe015408181a30296026479b80c2801f02b400381a30152000c061800f08f6267a007c0c308f6277c20388ae801b11dc5a281810059001e05c8001811e00340008047000d00360068003001e016403d80a8803b) (ReplayFast.packedGroup 3 0x2fc004c009000a008c016800306ca02b40098b710186026c1be4013869a0bea005c02901ea0a3408e81c70496002a008c005001e0174013836706be008c012801f131e297c0b9819d04a5003e004800506aa0d9c011802d000e1b44001808f005202b41de800f006e028c739801108ee0bd440687f90b4e04ac200811101e213a40ba837f03d2192400d80150aee0144009863d098e007200ac2a900fa072a009c0bb00a100460118009000a0ef40478007001e00dc739835506ce0d7c05685a10b4a116c0be8b670056010c0e08b3d0031003e002835506ce000c0118935002a1fec10d878708ed00260028023005a)) (q (ReplayFast.packedGroup 2 0xc01680010012003415f4009811e030c053819101ee0bcc442865b10c500060078001004e00141aa83670046023c01480ad001601bc358826b101a263c0158a5f0fd6169c07884e9061e14c4004400b800a003c1d68001004e0d541b38003011e00a405680230022002c23b85a10b4a144c5b3856913e2) (ReplayFast.packedGroup 0 0x603140118007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26206 : (runProg 6 (evenMask 217) (s26206,get4 s26206 0) p26206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h51 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26206 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4931,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5515 u96 96),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6783 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,Z7428,Z3319,Z3319⟩⟩,⟨⟨Z270,(R (R Z5039 u48 48) u112 112),Z270,Z270⟩,⟨Z1197,(R (R Z5638 u51 51) u96 96),Z1197,Z1197⟩,⟨Z2207,Z6886,Z2207,Z2207⟩,⟨Z3800,Z7639,Z3800,Z3800⟩⟩,⟨⟨Z436,(R Z5305 u51 51),Z436,Z436⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5769 u48 48) u51 51) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7041,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z4301⟩,⟨⟨Z680,Z5417,Z680,Z680⟩,⟨(R Z1788 u51 51),(R (R Z5848 u48 48) u112 112),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7211 u82 82),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4952,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5553 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6806,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7471,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z308 7),Z5204,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6917,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z4080,Z7718,Z4080,Z4080⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5345 u48 48) u96 96) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1578,Z5786,Z1578,Z1578⟩,⟨(R (R Z2690 u20 20) u51 51),Z7075,(R (R Z2690 u20 20) u51 51),(R (R Z2690 u20 20) u51 51)⟩,Z4368⟩,⟨⟨(R u7 Z725 7),(R Z5437 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,(R Z5868 u51 51),Z1835,Z1835⟩,⟨(R u121 Z2961 121),Z7259,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4623 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4983 u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5579 u51 51),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2075,(R Z6841 u28 28),Z2075,Z2075⟩,⟨Z3503,(R Z7505 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),(R Z5235 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1317,(R Z5700 u51 51),Z1317,Z1317⟩,⟨(R (R Z2346 u110 110) u125 125),Z6942,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z4204 u96 96),(R Z7758 u28 28),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨(R u12 Z555 12),Z5376,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5813 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩,Z4419⟩,⟨⟨(R u65 Z849 65),Z5472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6741,Z1879,Z1879⟩,⟨(R u121 Z3059 121),Z7289,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5021 u107 107),Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z6866,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3642,(R Z7553 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z368 71),(R Z5272 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R (R Z5725 u48 48) u112 112),Z1388,Z1388⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4265,(R Z7792 u116 116),Z4265,Z4265⟩⟩,⟨⟨Z644,Z5394,Z644,Z644⟩,⟨(R u98 Z1750 98),(R Z5831 u51 51),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2865,Z7179,Z2865,Z2865⟩,Z4482⟩,⟨⟨(R Z943 u51 51),(R (R Z5492 u48 48) u112 112),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1922,Z6761,Z1922,Z1922⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7356 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,(R Z4700 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R Z5523 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6788,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z7443,Z3351,Z3351⟩⟩,⟨⟨Z288,Z5043,Z288,Z288⟩,⟨(R u84 Z1209 84),(R (R Z5645 u51 51) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,Z6894,Z2245,Z2245⟩,⟨Z3854,(R Z7658 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z453 12),Z5315,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5773 u48 48) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2656,Z7049,Z2656,Z2656⟩,Z4311⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5423,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1797,(R (R Z5852 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u128 Z2924 128),Z7232,(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,Z5562,Z1064,Z1064⟩,⟨Z2033,Z6815,Z2033,Z2033⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z317 7),Z5210,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R (R Z5680 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6922 u28 28),Z2295,Z2295⟩,⟨(R (R Z4094 u48 48) u112 112),(R Z7735 u28 28),(R (R Z4094 u48 48) u112 112),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z496 12),(R Z5349 u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1594,(R Z5794 u107 107),Z1594,Z1594⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7097 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u12 Z770 12),(R Z5445 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u98 Z1845 98),Z6715,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3018,Z7274,Z3018,Z3018⟩,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4990 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5585,Z1105,Z1105⟩,⟨(R Z2080 u112 112),(R Z6845 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3519,(R Z7513 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),(R Z5241 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5704,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2415,(R Z6953 u82 82),Z2415,Z2415⟩,⟨(R (R Z4227 u48 48) u112 112),(R Z7762 u28 28),(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z564 12),Z5380,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1698 65),(R (R Z5817 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u51 51),Z7153,(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z4440 u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5478 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z6745,Z1898,Z1898⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7300,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5025 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5624 u96 96) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z6870,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,⟨Z3649,Z7572,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z392 1),(R Z5282 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5736 u48 48) u112 112),Z1392,Z1392⟩,⟨(R u121 Z2544 121),(R Z6996 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4272,Z7824,Z4272,Z4272⟩⟩,⟨⟨Z650,(R (R Z5400 u48 48) u112 112),Z650,Z650⟩,⟨(R u98 Z1754 98),Z5836,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2872,Z7189,Z2872,Z2872⟩,Z4490⟩,⟨⟨(R u84 Z948 84),Z5497,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z6765 u82 82),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3242 128),Z7367,(R u128 Z3242 128),(R u128 Z3242 128)⟩,(R Z4708 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4941,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z5531,Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z6792,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z293,(R Z5049 u51 51),Z293,Z293⟩,⟨(R u84 Z1221 84),(R Z5651 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u12 Z2252 12),Z6901,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z4058,Z7674,Z4058,Z4058⟩⟩,⟨⟨Z473,(R (R Z5333 u48 48) u112 112),Z473,Z473⟩,⟨(R Z1499 u125 125),Z5778,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2662 u116 116),(R Z7058 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4330⟩,⟨⟨(R u7 Z707 7),Z5428,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),(R Z5856 u51 51),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),(R Z7250 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4596 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4966 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1073,(R (R Z5569 u48 48) u112 112),Z1073,Z1073⟩,⟨Z2053,Z6820,Z2053,Z2053⟩,⟨Z3445,Z7482,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z322 71),Z5219,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6928,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R Z4102 u51 51),(R Z7748 u28 28),(R Z4102 u51 51),(R Z4102 u51 51)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5358 u51 51),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5799 u48 48) u107 107) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2758,Z7112,Z2758,Z2758⟩,Z4399⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5454,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1851,Z6722,Z1851,Z1851⟩,⟨(R u57 Z3030 57),Z7280,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5597 u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3545,(R Z7519 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z344 7),(R Z5246 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z5710 u48 48) u112 112),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6973,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z4240,(R Z7767 u28 28),Z4240,Z4240⟩⟩,⟨⟨Z609,(R (R Z5385 u51 51) u107 107),Z609,Z609⟩,⟨(R u65 Z1704 65),(R (R Z5821 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2854,Z7159,Z2854,Z2854⟩,(R Z4448 u96 96)⟩,⟨⟨Z881,Z5482,Z881,Z881⟩,⟨Z1903,(R Z6750 u82 82),Z1903,Z1903⟩,⟨(R u128 Z3103 128),(R Z7308 u82 82),(R u128 Z3103 128),(R u128 Z3103 128)⟩,(R (R Z4670 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5629 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6874,Z2166,Z2166⟩,⟨Z3668,(R Z7593 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5292 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2551 121),(R Z7007 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R Z4286 u48 48) u112 112),(R Z7830 u116 116),(R (R Z4286 u48 48) u112 112),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨Z654,Z5406,Z654,Z654⟩,⟨(R u98 Z1758 98),(R (R Z5840 u48 48) u112 112),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2876,Z7196,Z2876,Z2876⟩,Z4524⟩,⟨⟨Z969,(R Z5502 u51 51),Z969,Z969⟩,⟨(R u98 Z1951 98),(R Z6769 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u128 Z3247 128),Z7392,(R u128 Z3247 128),(R u128 Z3247 128)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4947 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z5547,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z6800 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,Z7455,Z3378,Z3378⟩⟩,⟨⟨Z298,Z5055,Z298,Z298⟩,⟨Z1235,(R Z5667 u51 51),Z1235,Z1235⟩,⟨(R u12 Z2262 12),Z6906,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z4068,Z7682,Z4068,Z4068⟩⟩,⟨⟨Z485,Z5338,Z485,Z485⟩,⟨Z1560,(R Z5782 u51 51),Z1560,Z1560⟩,⟨Z2677,Z7064,Z2677,Z2677⟩,(R Z4350 u51 51)⟩,⟨⟨(R u7 Z719 7),(R Z5433 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5863 u51 51),Z1825,Z1825⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7254 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4976,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z5574,Z1077,Z1077⟩,⟨Z2062,Z6833,Z2062,Z2062⟩,⟨Z3491,(R Z7488 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z329 71),(R Z5226 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,Z5696,Z1296,Z1296⟩,⟨Z2339,(R Z6936 u28 28),Z2339,Z2339⟩,⟨Z4114,(R (R Z7752 u28 28) u116 116),Z4114,Z4114⟩⟩,⟨⟨(R u12 Z548 12),Z5369,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5806 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4409⟩,⟨⟨(R u1 Z814 1),(R (R Z5466 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1859 98),Z6731,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z3046 121),Z7284,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4655 u48 48) u51 51) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5016 u51 51),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3609,(R Z7533 u82 82),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z364 71),Z5266,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,Z5715,Z1368,Z1368⟩,⟨(R (R Z2453 u79 79) u107 107),Z6979,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z4251,Z7779,Z4251,Z4251⟩⟩,⟨⟨Z625,(R Z5389 u107 107),Z625,Z625⟩,⟨(R u98 Z1743 98),Z5827,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2858,(R Z7165 u116 116),Z2858,Z2858⟩,(R Z4464 u96 96)⟩,⟨⟨Z917,(R (R Z5488 u48 48) u112 112),Z917,Z917⟩,⟨Z1914,Z6757,Z1914,Z1914⟩,⟨Z3211,Z7337,Z3211,Z3211⟩,Z4683⟩⟩,⟨⟨⟨Z265,Z5034,Z265,Z265⟩,⟨(R u71 Z1175 71),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z6879 u116 116),Z2194,Z2194⟩,⟨Z3754,Z7622,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5296 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5761 u48 48) u112 112),Z1461,Z1461⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z7024,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4292,(R Z7849 u116 116),Z4292,Z4292⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5413,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1762 98),(R (R (R Z5844 u48 48) u51 51) u112 112),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2885,Z7201,Z2885,Z2885⟩,Z4540⟩,⟨⟨(R u84 Z1013 84),(R Z5509 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6776,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7413 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4932 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5516 u51 51) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,Z7438,Z3323,Z3323⟩⟩,⟨⟨Z285,(R (R Z5040 u48 48) u112 112),Z285,Z285⟩,⟨Z1202,(R Z5641 u96 96),Z1202,Z1202⟩,⟨Z2209,Z6889,Z2209,Z2209⟩,⟨Z3821,(R Z7646 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z440,(R Z5306 u51 51),Z440,Z440⟩,⟨Z1485,(R (R Z5770 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2651,(R Z7043 u28 28),Z2651,Z2651⟩,Z4303⟩,⟨⟨Z683,(R Z5418 u96 96),Z683,Z683⟩,⟨(R Z1791 u51 51),(R (R Z5849 u48 48) u112 112),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u128 Z2912 128),(R Z7217 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R Z4563 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4953 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R Z5557 u107 107),Z1056,Z1056⟩,⟨Z2024,(R Z6808 u28 28),Z2024,Z2024⟩,⟨Z3388,(R Z7472 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z309 7),Z5206,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),(R Z5674 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6918 u82 82),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z4084,Z7722,Z4084,Z4084⟩⟩,⟨⟨(R Z490 u76 76),(R Z5346 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1579,Z5787,Z1579,Z1579⟩,⟨(R (R Z2691 u20 20) u51 51),Z7076,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,(R Z4372 u96 96)⟩,⟨⟨Z758,(R (R Z5438 u51 51) u96 96),Z758,Z758⟩,⟨Z1836,Z5869,Z1836,Z1836⟩,⟨(R u121 Z2962 121),Z7261,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4984 u48 48) u96 96) u112 112),Z88,Z88⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5580 u51 51),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2077 u112 112),(R Z6842 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3505,(R Z7506 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z336 7),(R Z5237 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5701 u51 51),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2401,(R (R Z6949 u28 28) u82 82),Z2401,Z2401⟩,⟨Z4224,(R Z7759 u28 28),Z4224,Z4224⟩⟩,⟨⟨(R u12 Z557 12),(R Z5377 u51 51),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5814 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2827,(R (R Z7135 u28 28) u116 116),Z2827,Z2827⟩,Z4420⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6742,Z1893,Z1893⟩,⟨(R Z3069 u107 107),Z7295,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4662 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R Z6867 u116 116),Z2140,Z2140⟩,⟨Z3644,(R Z7554 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z369 71),Z5273,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,(R (R Z5732 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z6988,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4266,Z7793,Z4266,Z4266⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z5397 u48 48) u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u98 Z1751 98),Z5833,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2866,Z7182,Z2866,Z2866⟩,Z4484⟩,⟨⟨(R u84 Z944 84),(R (R Z5493 u48 48) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1923,(R Z6762 u116 116),Z1923,Z1923⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7357 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,(R Z4702 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4936,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,Z5524,Z1028,Z1028⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7444 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z289,Z5045,Z289,Z289⟩,⟨Z1212,(R (R Z5646 u51 51) u96 96),Z1212,Z1212⟩,⟨(R u12 Z2246 12),Z6895,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3866,Z7659,Z3866,Z3866⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5320 u48 48) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5774 u51 51),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2657,(R Z7051 u116 116),Z2657,Z2657⟩,Z4315⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5424 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z5853 u51 51),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7239,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4962,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R (R Z5566 u48 48) u112 112),Z1067,Z1067⟩,⟨Z2036,Z6817,Z2036,Z2036⟩,⟨Z3428,Z7478,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z318 71),Z5212,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R (R Z5687 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7737 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z499 12),(R Z5350 u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5796 u48 48) u107 107) u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7101,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4388 u107 107)⟩,⟨⟨Z772,(R (R Z5447 u48 48) u112 112),Z772,Z772⟩,⟨(R u98 Z1846 98),(R Z6717 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z3019 57),Z7275,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4995 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5586,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z2081 u112 112),(R (R Z6846 u28 28) u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3521,(R Z7515 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5242 u51 51) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5705,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2417,(R Z6955 u82 82),Z2417,Z2417⟩,⟨(R (R Z4228 u48 48) u112 112),(R Z7763 u28 28),(R (R Z4228 u48 48) u112 112),(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨(R (R (R u12 Z567 12) u28 28) u140 140),Z5381,(R (R (R u12 Z567 12) u28 28) u140 140),(R (R (R u12 Z567 12) u28 28) u140 140)⟩,⟨(R u65 Z1700 65),(R (R (R Z5818 u48 48) u51 51) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2850 u51 51),Z7155,(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R (R (R Z4442 u48 48) u96 96) u112 112)⟩,⟨⟨(R Z859 u82 82),(R Z5479 u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1899,(R Z6746 u116 116),Z1899,Z1899⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7301,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5026 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6871,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3663,Z7582,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z398 1),(R Z5283 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5737 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u121 Z2547 121),(R Z6997 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4276,(R Z7825 u116 116),Z4276,Z4276⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5401 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u98 Z1755 98),Z5837,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2873,(R Z7192 u28 28),Z2873,Z2873⟩,(R Z4494 u51 51)⟩,⟨⟨(R u84 Z950 84),Z5498,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6766,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3244 128),(R Z7381 u116 116),(R u128 Z3244 128),(R u128 Z3244 128)⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4942,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5542 u107 107),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z6794 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,(R Z7449 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z294,Z5052,Z294,Z294⟩,⟨Z1224,(R Z5652 u96 96),Z1224,Z1224⟩,⟨Z2256,Z6902,Z2256,Z2256⟩,⟨Z4060,Z7675,Z4060,Z4060⟩⟩,⟨⟨Z476,Z5334,Z476,Z476⟩,⟨Z1553,(R Z5779 u51 51),Z1553,Z1553⟩,⟨(R Z2663 u116 116),Z7059,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4332⟩,⟨⟨(R u7 Z713 7),Z5429,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R u57 Z2945 57),(R Z7251 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4970 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,(R (R Z5570 u48 48) u112 112),Z1074,Z1074⟩,⟨(R Z2056 u48 48),Z6822,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3446,Z7483,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z325 71),Z5220,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6929,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z4104 u51 51),(R Z7749 u28 28),(R Z4104 u51 51),(R Z4104 u51 51)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5362,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1605 u79 79),(R (R (R Z5800 u48 48) u107 107) u112 112),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2761,(R Z7116 u116 116),Z2761,Z2761⟩,Z4400⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z5457 u48 48) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1853,Z6725,Z1853,Z1853⟩,⟨(R u57 Z3031 57),(R Z7281 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6851,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3546,(R (R Z7522 u28 28) u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5251 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5711,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6975,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z4241,(R (R Z7768 u28 28) u116 116),Z4241,Z4241⟩⟩,⟨⟨Z620,(R Z5386 u107 107),Z620,Z620⟩,⟨(R u98 Z1739 98),(R (R Z5822 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2855,Z7160,Z2855,Z2855⟩,(R (R Z4452 u51 51) u96 96)⟩,⟨⟨Z882,Z5485,Z882,Z882⟩,⟨Z1905,Z6752,Z1905,Z1905⟩,⟨(R u128 Z3104 128),(R Z7309 u82 82),(R u128 Z3104 128),(R u128 Z3104 128)⟩,(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5031 u51 51),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5630 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),Z6875,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3670,Z7599,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5293 u48 48) u51 51) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),(R (R Z5756 u51 51) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2556,Z7016,Z2556,Z2556⟩,⟨(R (R Z4287 u48 48) u112 112),(R Z7838 u116 116),(R (R Z4287 u48 48) u112 112),(R (R Z4287 u48 48) u112 112)⟩⟩,⟨⟨Z657,(R Z5409 u51 51),Z657,Z657⟩,⟨(R u98 Z1759 98),(R (R Z5841 u48 48) u112 112),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2877,Z7198,Z2877,Z2877⟩,(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u84 Z1001 84),Z5504,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1954,Z6770,Z1954,Z1954⟩,⟨Z3256,(R Z7393 u116 116),Z3256,Z3256⟩,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4948,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,Z5549,Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R Z6802 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,Z7457,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z302 7),Z5056,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5668,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2282,Z6911,Z2282,Z2282⟩,⟨(R Z4072 u96 96),(R Z7693 u28 28),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨Z486,Z5339,Z486,Z486⟩,⟨Z1566,Z5783,Z1566,Z1566⟩,⟨Z2678,Z7070,Z2678,Z2678⟩,(R Z4352 u51 51)⟩,⟨⟨(R u7 Z720 7),(R (R Z5434 u96 96) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,(R Z5864 u51 51),Z1826,Z1826⟩,⟨(R u121 Z2955 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4977,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1079,Z5576,Z1079,Z1079⟩,⟨Z2068,Z6836,Z2068,Z2068⟩,⟨Z3498,(R Z7495 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z332 71),Z5232,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5697,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6937,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z4116,(R Z7753 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R u12 Z550 12),Z5371,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5808 u51 51) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7131 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4411⟩,⟨⟨(R u1 Z817 1),(R Z5468 u51 51),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1862,Z6732,Z1862,Z1862⟩,⟨(R u121 Z3048 121),(R Z7285 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4656 u48 48) u51 51) u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5017,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1139 7),(R Z5611 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6863,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3610,(R (R Z7537 u82 82) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z365 71),(R Z5268 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,Z5716,Z1372,Z1372⟩,⟨Z2507,Z6981,Z2507,Z2507⟩,⟨Z4252,Z7783,Z4252,Z4252⟩⟩,⟨⟨Z631,(R (R Z5390 u48 48) u112 112),Z631,Z631⟩,⟨(R u98 Z1744 98),(R Z5828 u51 51),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2862,(R Z7170 u116 116),Z2862,Z2862⟩,(R Z4468 u96 96)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5489 u48 48) u51 51) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z6758,Z1919,Z1919⟩,⟨Z3228,Z7344,Z3228,Z3228⟩,Z4688⟩⟩,⟨⟨⟨Z267,(R (R Z5036 u48 48) u112 112),Z267,Z267⟩,⟨Z1182,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1182,Z1182⟩,⟨Z2195,Z6880,Z2195,Z2195⟩,⟨Z3756,Z7634,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5297 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5762,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7026,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4296 u51 51)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5414,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1763 98),(R (R (R Z5845 u48 48) u51 51) u112 112),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2888,(R Z7203 u82 82),Z2888,Z2888⟩,Z4552⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R Z5511 u96 96),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1977,(R Z6777 u116 116),Z1977,Z1977⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7417,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4933,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5518 u96 96),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6786,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,Z7439,Z3325,Z3325⟩⟩,⟨⟨Z286,(R (R Z5041 u48 48) u112 112),Z286,Z286⟩,⟨(R Z1203 u20 20),(R Z5642 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,(R Z6891 u28 28),Z2242,Z2242⟩,⟨Z3823,Z7653,Z3823,Z3823⟩⟩,⟨⟨Z450,Z5308,Z450,Z450⟩,⟨Z1487,(R (R Z5771 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2652,Z7044,Z2652,Z2652⟩,Z4304⟩,⟨⟨Z689,Z5419,Z689,Z689⟩,⟨Z1792,(R (R Z5850 u48 48) u112 112),Z1792,Z1792⟩,⟨(R u128 Z2913 128),Z7221,(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4956,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R Z5558 u107 107),Z1058,Z1058⟩,⟨Z2030,Z6809,Z2030,Z2030⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z310 7),Z5208,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1268 121),(R Z5677 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6920,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨(R Z4088 u107 107),Z7727,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5347 u51 51) u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1590,Z5788,Z1590,Z1590⟩,⟨Z2719,Z7078,Z2719,Z2719⟩,Z4380⟩,⟨⟨Z761,(R Z5440 u96 96),Z761,Z761⟩,⟨Z1837,Z5871,Z1837,Z1837⟩,⟨(R u121 Z2963 121),Z7262,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4988 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5582,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2078 u112 112),(R Z6843 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3506,(R Z7508 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z337 7),(R Z5239 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5702,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2412,(R Z6950 u82 82),Z2412,Z2412⟩,⟨(R (R Z4225 u48 48) u112 112),(R Z7760 u28 28),(R (R Z4225 u48 48) u112 112),(R (R Z4225 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z559 12),Z5378,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5815 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2829,Z7139,Z2829,Z2829⟩,(R Z4428 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5475 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6743,Z1894,Z1894⟩,⟨Z3071,(R Z7297 u28 28),Z3071,Z3071⟩,(R (R Z4663 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6868,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3645,(R (R Z7555 u82 82) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z370 71),Z5276,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R (R (R Z5733 u48 48) u51 51) u112 112),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R Z6992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4267,(R Z7821 u116 116),Z4267,Z4267⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5398 u48 48) u51 51) u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u98 Z1752 98),Z5834,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2868,Z7185,Z2868,Z2868⟩,(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u84 Z945 84),(R Z5494 u51 51),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z6763,Z1924,Z1924⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7358 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,(R Z4704 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4937,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5525 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7446 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z290,(R Z5047 u51 51),Z290,Z290⟩,⟨(R u84 Z1215 84),(R Z5648 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,⟨Z3868,Z7667,Z3868,Z3868⟩⟩,⟨⟨Z459,Z5321,Z459,Z459⟩,⟨(R (R Z1497 u94 94) u125 125),Z5775,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2660 u116 116),Z7053,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4316⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5425,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1814,(R Z5854 u51 51),Z1814,Z1814⟩,⟨(R u57 Z2939 57),Z7242,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨Z35,Z4963,Z35,Z35⟩,⟨Z1070,(R (R (R Z5567 u48 48) u51 51) u112 112),Z1070,Z1070⟩,⟨Z2042,Z6818,Z2042,Z2042⟩,⟨Z3441,Z7480,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z319 71),Z5214,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5688 u48 48) u51 51) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6925,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R (R Z4096 u48 48) u112 112),(R (R Z7739 u28 28) u116 116),(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5351 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R (R Z5797 u48 48) u51 51) u107 107) u112 112),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7105 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4392⟩,⟨⟨(R u12 Z775 12),Z5448,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u98 Z1848 98),Z6719,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z3021 57),Z7278,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R Z2082 u112 112),(R Z6847 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3522,(R Z7516 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z342 7),(R Z5244 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5706,Z1341,Z1341⟩,⟨(R Z2423 u48 48),Z6965,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z4231,(R (R Z7764 u28 28) u116 116),Z4231,Z4231⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R Z5383 u48 48) u107 107) u112 112),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u65 Z1701 65),(R (R Z5819 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2852,(R Z7156 u116 116),Z2852,Z2852⟩,(R (R (R Z4443 u48 48) u96 96) u112 112)⟩,⟨⟨Z869,(R Z5480 u107 107),Z869,Z869⟩,⟨Z1900,Z6748,Z1900,Z1900⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7302,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5627 u51 51) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z6872 u116 116),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5285 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1422 84),Z5748,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4284,Z7827,Z4284,Z4284⟩⟩,⟨⟨Z652,(R (R Z5402 u48 48) u112 112),Z652,Z652⟩,⟨(R u98 Z1756 98),(R (R (R Z5838 u48 48) u51 51) u112 112),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2874,Z7193,Z2874,Z2874⟩,Z4498⟩,⟨⟨(R u84 Z952 84),(R Z5500 u51 51),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6767,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3245 128),Z7383,(R u128 Z3245 128),(R u128 Z3245 128)⟩,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4945 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5544 u48 48) u112 112),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z6795 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,(R Z7450 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z295,Z5053,Z295,Z295⟩,⟨(R u84 Z1227 84),(R Z5663 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u12 Z2257 12),(R Z6903 u82 82),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z4062,(R Z7676 u116 116),Z4062,Z4062⟩⟩,⟨⟨Z483,Z5336,Z483,Z483⟩,⟨Z1554,(R Z5780 u51 51),Z1554,Z1554⟩,⟨(R Z2664 u116 116),Z7061,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R u7 Z714 7),Z5430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,Z5858,Z1823,Z1823⟩,⟨(R u57 Z2946 57),(R Z7252 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4602 u51 51) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4971,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5571 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2057,Z6823,Z2057,Z2057⟩,⟨Z3447,(R Z7484 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z326 71),Z5221,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1282,(R (R Z5692 u48 48) u112 112),Z1282,Z1282⟩,⟨(R (R Z2321 u61 61) u173 173),Z6931,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z4108,(R Z7750 u28 28),Z4108,Z4108⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5363,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1614,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1614,Z1614⟩,⟨Z2764,Z7122,Z2764,Z2764⟩,(R Z4404 u51 51)⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5462,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u98 Z1855 98),Z6728,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z3034 57),Z7282,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4653 u48 48) u51 51) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5014 u48 48) u112 112),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5606 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3547,(R (R Z7525 u28 28) u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z362 71),Z5257,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5712 u51 51),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6976,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z4243,Z7777,Z4243,Z4243⟩⟩,⟨⟨Z621,(R Z5387 u107 107),Z621,Z621⟩,⟨(R u98 Z1740 98),(R Z5823 u51 51),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2856,(R Z7161 u116 116),Z2856,Z2856⟩,(R Z4456 u96 96)⟩,⟨⟨Z883,Z5486,Z883,Z883⟩,⟨Z1909,(R Z6754 u28 28),Z1909,Z1909⟩,⟨(R u128 Z3116 128),(R Z7314 u82 82),(R u128 Z3116 128),(R u128 Z3116 128)⟩,(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨Z261,Z5032,Z261,Z261⟩,⟨(R u71 Z1172 71),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2177 98),(R Z6876 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5294 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5758 u107 107),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2560,Z7022,Z2560,Z2560⟩,⟨(R (R Z4288 u48 48) u112 112),Z7843,(R (R Z4288 u48 48) u112 112),(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨Z663,(R Z5410 u51 51),Z663,Z663⟩,⟨(R u98 Z1760 98),(R (R Z5842 u48 48) u112 112),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2878,Z7199,Z2878,Z2878⟩,(R (R Z4527 u48 48) u112 112)⟩,⟨⟨(R u84 Z1002 84),Z5506,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 Z1957 98),Z6772,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3257,(R Z7405 u82 82),Z3257,Z3257⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4949,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z5550,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z6803 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7468,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z306 7),Z5198,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5669,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6914,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z4074,Z7698,Z4074,Z4074⟩⟩,⟨⟨(R Z487 u76 76),(R Z5340 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1574,Z5784,Z1574,Z1574⟩,⟨Z2680,(R Z7072 u28 28),Z2680,Z2680⟩,Z4360⟩,⟨⟨(R u7 Z722 7),(R Z5435 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z5866 u51 51),Z1827,Z1827⟩,⟨(R u121 Z2956 121),(R Z7256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4621 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5577 u51 51),Z1082,Z1082⟩,⟨Z2069,Z6838,Z2069,Z2069⟩,⟨Z3500,(R (R Z7502 u28 28) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5233,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5698 u51 51),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6939,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z4120,(R Z7754 u28 28),Z4120,Z4120⟩⟩,⟨⟨(R u12 Z551 12),(R Z5373 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1659,(R (R Z5810 u51 51) u107 107),Z1659,Z1659⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7132 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4412⟩,⟨⟨(R u1 Z823 1),Z5469,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1869 u116 116),Z6733,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3055 121),Z7287,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4658 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5019,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1141 7),(R Z5615 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6864,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3611,(R Z7549 u82 82),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5270 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1373,Z1373⟩,⟨(R u57 Z2512 57),Z6983,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4255,Z7787,Z4255,Z4255⟩⟩,⟨⟨Z632,Z5391,Z632,Z632⟩,⟨(R u98 Z1746 98),(R Z5829 u51 51),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2863,(R Z7172 u116 116),Z2863,Z2863⟩,Z4474⟩,⟨⟨(R (R Z940 u20 20) u51 51),(R (R Z5490 u48 48) u112 112),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1920,Z6759,Z1920,Z1920⟩,⟨Z3231,Z7347,Z3231,Z3231⟩,Z4691⟩⟩,⟨⟨⟨Z268,(R (R (R Z5037 u48 48) u51 51) u112 112),Z268,Z268⟩,⟨Z1191,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1191,Z1191⟩,⟨Z2196,(R Z6881 u116 116),Z2196,Z2196⟩,⟨Z3793,Z7636,Z3793,Z3793⟩⟩,⟨⟨(R u65 Z430 65),Z5300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5764,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z7031,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,Z4298⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5415,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1764 98),(R (R (R Z5846 u48 48) u51 51) u112 112),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2897,(R Z7204 u82 82),Z2897,Z2897⟩,(R Z4556 u107 107)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z5512 u96 96) u107 107),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z6779 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7419,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4934,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5519 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6787,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7442 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z287,(R Z5042 u51 51),Z287,Z287⟩,⟨(R Z1205 u20 20),(R (R Z5644 u51 51) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2244,Z6892,Z2244,Z2244⟩,⟨Z3824,Z7654,Z3824,Z3824⟩⟩,⟨⟨(R u12 Z452 12),Z5311,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1490,(R (R Z5772 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2655,Z7047,Z2655,Z2655⟩,Z4308⟩,⟨⟨(R Z700 u110 110),(R Z5422 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1794,(R (R Z5851 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2914,Z7227,Z2914,Z2914⟩,Z4580⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4959 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z5560,Z1060,Z1060⟩,⟨Z2031,Z6812,Z2031,Z2031⟩,⟨Z3425,Z7475,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z315 7),(R Z5209 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5679 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6921,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z4092,(R Z7734 u28 28),Z4092,Z4092⟩⟩,⟨⟨Z493,(R Z5348 u96 96),Z493,Z493⟩,⟨Z1592,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1592,Z1592⟩,⟨Z2735,(R Z7080 u116 116),Z2735,Z2735⟩,Z4384⟩,⟨⟨(R u12 Z769 12),(R Z5441 u96 96),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1838,Z6714,Z1838,Z1838⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7272,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4632 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4989 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2079,(R Z6844 u28 28),Z2079,Z2079⟩,⟨Z3517,(R (R Z7512 u28 28) u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1338 u82 82) u122 122),Z5703,(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2413,(R Z6952 u82 82),Z2413,Z2413⟩,⟨(R (R Z4226 u48 48) u112 112),(R (R Z7761 u28 28) u116 116),(R (R Z4226 u48 48) u112 112),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z561 12),Z5379,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5816 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2839,Z7152,Z2839,Z2839⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5476 u51 51) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z6744,Z1897,Z1897⟩,⟨Z3079,Z7298,Z3079,Z3079⟩,(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5024 u51 51) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5623 u96 96) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6869,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3647,(R (R Z7564 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z387,(R (R (R Z5278 u48 48) u107 107) u112 112),Z387,Z387⟩,⟨Z1391,(R (R Z5735 u48 48) u112 112),Z1391,Z1391⟩,⟨(R u121 Z2542 121),(R Z6995 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4268,Z7823,Z4268,Z4268⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5399 u48 48) u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u98 Z1753 98),Z5835,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2869,(R Z7188 u82 82),Z2869,Z2869⟩,(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u84 Z947 84),Z5496,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6764,Z1928,Z1928⟩,⟨(R (R Z3237 u61 61) u191 191),Z7364,(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩,(R Z4706 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4940,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5528,Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z6791 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,(R Z7447 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z292,(R Z5048 u51 51),Z292,Z292⟩,⟨(R u84 Z1220 84),(R Z5650 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u12 Z2251 12),(R Z6899 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z4056,Z7673,Z4056,Z4056⟩⟩,⟨⟨Z472,Z5325,Z472,Z472⟩,⟨(R (R Z1498 u94 94) u125 125),Z5777,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2661 u116 116),Z7056,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4320 u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5426 u51 51),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1815 u107 107),(R Z5855 u51 51),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R Z5568 u48 48) u112 112),Z1072,Z1072⟩,⟨(R Z2052 u48 48),(R Z6819 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3443,(R Z7481 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5215 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5689 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6926,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4100,(R Z7740 u28 28),Z4100,Z4100⟩⟩,⟨⟨Z519,(R (R Z5356 u48 48) u112 112),Z519,Z519⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z5798 u48 48) u107 107) u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7108 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5453,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1849,Z6720,Z1849,Z1849⟩,⟨(R u57 Z3022 57),Z7279,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4648⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5592 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨Z3524,(R Z7518 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z343 7),(R Z5245 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5707,Z1358,Z1358⟩,⟨Z2441,(R Z6972 u28 28),Z2441,Z2441⟩,⟨(R Z4236 u51 51),(R Z7765 u28 28),(R Z4236 u51 51),(R Z4236 u51 51)⟩⟩,⟨⟨Z599,(R Z5384 u107 107),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5820 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2853,Z7158,Z2853,Z2853⟩,(R (R (R Z4444 u48 48) u96 96) u112 112)⟩,⟨⟨Z873,(R (R Z5481 u48 48) u112 112),Z873,Z873⟩,⟨Z1902,Z6749,Z1902,Z1902⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7303,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4669 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5029 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5628 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2164 98),Z6873,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3666,(R Z7591 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z415 65),Z5290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1424,Z5752,Z1424,Z1424⟩,⟨(R u121 Z2550 121),Z7005,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R Z4285 u48 48) u112 112),(R Z7828 u116 116),(R (R Z4285 u48 48) u112 112),(R (R Z4285 u48 48) u112 112)⟩⟩,⟨⟨Z653,(R Z5403 u51 51),Z653,Z653⟩,⟨(R u98 Z1757 98),(R (R Z5839 u48 48) u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2875,Z7195,Z2875,Z2875⟩,Z4506⟩,⟨⟨Z958,(R Z5501 u51 51),Z958,Z958⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6768,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u128 Z3246 128),(R Z7386 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4946,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,Z5545,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R Z6797 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R (R Z7451 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z296,Z5054,Z296,Z296⟩,⟨(R Z1232 u96 96),(R (R Z5665 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u12 Z2258 12),Z6905,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z4064,Z7677,Z4064,Z4064⟩⟩,⟨⟨Z484,Z5337,Z484,Z484⟩,⟨Z1557,(R Z5781 u51 51),Z1557,Z1557⟩,⟨Z2665,Z7062,Z2665,Z2665⟩,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z5431 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z5861,Z1824,Z1824⟩,⟨(R u57 Z2947 57),(R Z7253 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4972 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5572 u51 51),Z1076,Z1076⟩,⟨Z2059,Z6826,Z2059,Z2059⟩,⟨Z3489,Z7485,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z328 71),(R Z5222 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z5693 u51 51),Z1288,Z1288⟩,⟨Z2336,Z6934,Z2336,Z2336⟩,⟨Z4112,(R Z7751 u28 28),Z4112,Z4112⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5366 u48 48) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5802 u51 51) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7128 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4408⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5464 u107 107),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u98 Z1857 98),Z6730,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z3045 121),Z7283,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4654 u48 48) u51 51) u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5015,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1135 7),(R (R Z5608 u96 96) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6853,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3608,(R (R Z7527 u28 28) u82 82),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5261 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5713,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6978,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z4248,Z7778,Z4248,Z4248⟩⟩,⟨⟨Z623,(R Z5388 u107 107),Z623,Z623⟩,⟨(R u98 Z1741 98),Z5825,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2857,Z7162,Z2857,Z2857⟩,(R Z4460 u96 96)⟩,⟨⟨(R Z885 u20 20),Z5487,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1911,Z6755,Z1911,Z1911⟩,⟨(R (R Z3121 u116 116) u122 122),Z7326,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4674 u51 51)⟩⟩,⟨⟨⟨Z262,Z5033,Z262,Z262⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5633 u48 48) u51 51) u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6878,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3696,(R Z7621 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5295 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5759 u107 107),Z1447,Z1447⟩,⟨Z2564,Z7023,Z2564,Z2564⟩,⟨Z4290,(R Z7844 u116 116),Z4290,Z4290⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5411 u51 51),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1761 98),(R (R (R Z5843 u48 48) u51 51) u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2884,(R Z7200 u116 116),Z2884,Z2884⟩,(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u84 Z1004 84),Z5508,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1963 98),Z6773,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z3263 u125 125),(R Z7407 u82 82),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z6805 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,Z7469,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z5201 u48 48) u112 112),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1248 57),Z5671,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6915 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z4076,Z7699,Z4076,Z4076⟩⟩,⟨⟨(R Z488 u76 76),(R Z5342 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1577,Z5785,Z1577,Z1577⟩,⟨Z2683,Z7073,Z2683,Z2683⟩,Z4364⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z5867 u51 51),Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4622 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4981 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1088,(R Z5578 u51 51),Z1088,Z1088⟩,⟨Z2072,(R Z6839 u28 28),Z2072,Z2072⟩,⟨Z3501,(R Z7503 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z334,Z5234,Z334,Z334⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5699 u51 51),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6940,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z4200,(R Z7755 u28 28),Z4200,Z4200⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5375 u48 48) u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1672 1),(R Z5812 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),(R Z7133 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4416⟩,⟨⟨(R u1 Z828 1),Z5471,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z6738 u28 28),Z1871,Z1871⟩,⟨(R u121 Z3057 121),(R Z7288 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5020,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5616 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3613,(R Z7552 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z367 71),Z5271,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,(R Z5723 u107 107),Z1374,Z1374⟩,⟨(R u57 Z2524 57),Z6985,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4260,Z7791,Z4260,Z4260⟩⟩,⟨⟨Z635,Z5393,Z635,Z635⟩,⟨(R u98 Z1749 98),(R Z5830 u51 51),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2864,Z7173,Z2864,Z2864⟩,(R Z4480 u107 107)⟩,⟨⟨(R (R Z942 u20 20) u51 51),(R (R Z5491 u48 48) u112 112),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1921,Z6760,Z1921,Z1921⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7355 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,(R Z4696 u51 51)⟩⟩,⟨⟨⟨Z269,(R (R Z5038 u48 48) u112 112),Z269,Z269⟩,⟨Z1196,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1196,Z1196⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,⟨Z3794,Z7637,Z3794,Z3794⟩⟩,⟨⟨(R u65 Z431 65),(R Z5304 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5768 u48 48) u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z7038,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,Z4300⟩,⟨⟨Z679,Z5416,Z679,Z679⟩,⟨Z1776,(R (R Z5847 u48 48) u112 112),Z1776,Z1776⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7209 u82 82),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6780,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7425,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,(R (R Z4930 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26206 ok26206)
