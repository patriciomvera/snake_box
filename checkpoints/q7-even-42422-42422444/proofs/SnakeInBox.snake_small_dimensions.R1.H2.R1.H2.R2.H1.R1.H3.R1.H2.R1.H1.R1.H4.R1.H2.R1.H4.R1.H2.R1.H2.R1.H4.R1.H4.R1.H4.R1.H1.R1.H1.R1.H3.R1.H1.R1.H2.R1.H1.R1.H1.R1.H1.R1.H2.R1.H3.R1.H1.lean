import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053936880133685292) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 116560312827956) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 137998104789004) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 999900281473581064) (lf 16040911047) (lf 16040911047))) (node (node (lf 221195) (lf 1053968763756265479) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 12482953274) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 138000520839200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974385) (lf 101165136429078) (lf 1974385) (lf 1974385))) (node (node (lf 1728659) (lf 125354526933016) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 131954818023496) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 134704670638122) (lf 1744981) (lf 1744981)) (node (lf 17248952513) (lf 8781505953182282924068) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738707987) (lf 100067101294636) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935505438) (lf 125358956118106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126021967331803290) (lf 1103512765085892696) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211583) (lf 999907981276201030) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 1035930177937129530) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 128654940913716) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 1130514566540247052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131956832239816) (lf 6051207673089068548108) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 112711552835717) (lf 7379472332187444281368) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 8412634137495366893632) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1103473179177041956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 8191237156723686408214) (lf 974931) (lf 974931))) (node (node (lf 14295441541) (lf 8486313007608072929308) (lf 14295441541) (lf 14295441541)) (node (lf 30239992635415) (lf 1026932873280389196) (lf 30239992635415) (lf 30239992635415)) (node (lf 4353854988144777773078) (lf 1103503966308384816) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3227913) (lf 7231979452087373643814) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 954857684774584364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 15033368672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 6051207670890045292552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 7969903274725300846660) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 109960223457352) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 8486457137089800208438) (lf 15503646887) (lf 15503646887)) (node (lf 1646791) (lf 134702523662358) (lf 1646791) (lf 1646791)) (node (lf 16175177963) (lf 7305658327697637818380) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 7084387477402337886232) (lf 1433745) (lf 1433745)) (node (lf 62125695672337) (lf 125357211287616) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 1103500666968145956) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 999890383049900064) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 8634031075386093895708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 119860995244116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 138004682702958) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 999903577189629994) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1008900882584829996) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 891787497707929608) (lf 15772459235) (lf 15772459235)) (lf 1105931))) (node (node (node (lf 1368199) (lf 1106006) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 128655075131446) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 1130500273828397082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 101165136347158) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 8486457120597125791768) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 981894675970048072) (lf 12953460881) (lf 12953460881)) (node (lf 1080987069697327304) (lf 1130514568285077542) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16577781943) (lf 999906875724562464) (lf 16577781943) (lf 16577781943))) (node (node (lf 48380659310600) (lf 125354795368476) (lf 48380659310600) (lf 48380659310600)) (node (lf 34638576115739) (lf 1026943867054456918) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311240331416) (lf 1130525565414785092) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162407) (lf 7969885249331675054128) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 864790092555223092) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1130507969201946632) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 7305658325498614562824) (lf 15906676933) (lf 15906676933)) (lf 900805696441352220)))) (node (node (node (node (lf 286727) (lf 98965375615028) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 8265123228703135580212) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 134699569987596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 7969849198544423469064) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 15436177510) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 123157785346106) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 138001460477984) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 8191147084731138834454) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 1053925883742339096) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8634031101774372962380) (lf 1482805) (lf 1482805)) (node (lf 5704925252) (lf 134706147213354) (lf 5704925252) (lf 5704925252)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 102266124582956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 8855491117547673960538) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 630578716770140168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 1071975470918910040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 837769594302578742) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1103512759985618956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 774702706844860440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 954868679890862144) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1103478676735262756) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987))) (node (node (lf 14295670941) (lf 819740902141902876) (lf 14295670941) (lf 14295670941)) (node (lf 531458844581576726) (lf 126457528238156) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426882133) (lf 134702926594110) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765))) (node (node (lf 17594132414476) (lf 954857687056285740) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738289045536) (lf 128658162139236) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690018337) (lf 7010438362724686807048) (lf 53332690018337) (lf 53332690018337)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 116557561380948) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 1008906378532274230) (lf 11208532105) (lf 11208532105)) (node (lf 14564270277) (lf 1130511268676403222) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 7969786150348663422988) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 864774697110732824) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 128655746220096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174932173) (lf 1130534359360454692) (lf 16174932173) (lf 16174932173)) (node (lf 1728691) (lf 972874282441244704) (lf 1728691) (lf 1728691))) (node (node (lf 100615985504407) (lf 1026906483659030556) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 1026937271326900308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 1130512370872401982) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 1071965570347876394) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 137997836353544) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (lf 954846692946640920))) (node (node (node (lf 40133852209157) (lf 1053962166686400519) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450121) (lf 8043645209526441345082) (lf 1450121) (lf 1450121)) (node (lf 113813212455107) (lf 1130511268944838682) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 999881586956828694) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 1026904284635775000) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1080973869248593992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069697294480) (lf 1130525563401519142) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8121139288) (lf 999910174259494944) (lf 8121139288) (lf 8121139288))) (node (node (lf 101715094462601) (lf 128653330300956) (lf 101715094462601) (lf 101715094462601)) (node (lf 34088820293658) (lf 15033172054) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909905995) (lf 1103500669249847366) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 8781650074967428808752) (lf 3309863) (lf 3309863))) (node (node (lf 87045020344130017658339344) (lf 8633977045384704884788) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 1130512367248523272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 101164196904968) (lf 1892455) (lf 1892455)) (lf 810742499986800684)))) (node (node (node (node (lf 548899) (lf 100064886964278) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 8634085131775761973300) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 134702523580428) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892581) (lf 7969876220142187741192) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 1106040) (lf 42334217805837) (lf 42334217805837)) (node (lf 129754184655012) (lf 126456320278586) (lf 129754184655012) (lf 129754184655012)) (node (lf 5167939596) (lf 138001997414432) (lf 5167939596) (lf 5167939596)) (node (lf 16175194289) (lf 972878684648833046) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295441555) (lf 7527046286976412385308) (lf 14295441555) (lf 14295441555)) (node (lf 434212) (lf 112158239801420) (lf 434212) (lf 434212)) (node (lf 14564368581) (lf 1103486374122078256) (lf 14564368581) (lf 14564368581)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 14630715482) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 6493884492663606050824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 7969885257028256448574) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 1053947874981527616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 900819986804178998) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 137998775877654) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830449360938) (lf 828747003226963980) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 385041) (lf 8412526029114077249560) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 12885606464) (lf 12819243183) (lf 12819243183)) (node (lf 1695947) (lf 1103486373316771876) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 882806692369694746) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273106) (lf 102265050841116) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015777091735) (lf 13691191372) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 138001998348358) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 891809487940616234) (lf 3293453) (lf 3293453))) (node (node (lf 10537353356) (lf 94566053756972) (lf 10537353356) (lf 10537353356)) (node (lf 141300197744817) (lf 128658296356966) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321433) (lf 8191029983444245594120) (lf 15101321433) (lf 15101321433)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 119855827861590) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 1008906380142968886) (lf 1450151) (lf 1450151)) (node (lf 1777865) (lf 1130522263792844822) (lf 1777865) (lf 1777865)) (node (lf 15906676909) (lf 7969849200743446724620) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 8265042148516679974936) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 112163608428616) (lf 16174686383) (lf 16174686383)) (node (lf 16174915785) (lf 134702523793446) (lf 16174915785) (lf 16174915785)) (node (lf 2007221) (lf 111063023042592) (lf 2007221) (lf 2007221))) (node (node (lf 819742003801809030) (lf 8486484144393913319452) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106115288719513) (lf 126458065109076) (lf 106115288719513) (lf 106115288719513)) (node (lf 103972048137830297584074776) (lf 1130522266477199422) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178785) (lf 972878686393663536) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 11543707692) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1130494775062216712) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 1053925884748972056))) (node (node (node (lf 9740205138888510980100) (lf 14630469643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58826892337187) (lf 109963645616186) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 1130525562596212762) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 7231862349700968775702) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1450129) (lf 10201251864) (lf 1450129) (lf 1450129)) (node (lf 3557187603) (lf 1008916275747618888) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 16443179050) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 101166075953188) (lf 2056379) (lf 2056379))) (node (node (lf 14563877001) (lf 8264952087519248678956) (lf 14563877001) (lf 14563877001)) (node (lf 137451705688218) (lf 1053968763756265558) (lf 137451705688218) (lf 137451705688218)) (node (lf 51683154083914) (lf 1130534361642156102) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244331) (lf 1071961177267748926) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972785569808) (lf 8412634130898297126964) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 1130522262853320712) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 7305703361494888349704) (lf 65428391780423) (lf 65428391780423)) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1026919679140855860) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 1103489670241091596) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175112393) (lf 8191246156226359771144) (lf 16175112393) (lf 16175112393))) (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 138003205521440) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105585) (lf 7969849206241004863510) (lf 2105585) (lf 2105585))) (node (node (lf 10537345157) (lf 8633850931400998748188) (lf 10537345157) (lf 10537345157)) (node (lf 1098979476296319140) (lf 8634085144969901506636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 1103490772168654896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 109962706092076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 126458870415456) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 7453115184498247565320) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 8781623061066245931070) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 918834387595395126) (lf 12282290339) (lf 12282290339)) (node (lf 48383411142724) (lf 1130494776001740822) (lf 48383411142724) (lf 48383411142724)) (node (lf 1126030764565946594) (lf 999876089398689804) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 81605370723245044590002182) (lf 7822239225953552613400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1008911877701107776) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1103490771363348516) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 999889283538255904) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 900805695434719260) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1053958868151484500) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 138003206307928) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 118759604551722) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 981879284820557868) (lf 4228128799) (lf 4228128799)) (node (lf 140750441922744) (lf 15704457322) (lf 140750441922744) (lf 140750441922744)) (node (lf 6913040483) (lf 747672307484590088) (lf 6913040483) (lf 6913040483)) (lf 3219847))) (node (node (node (lf 319495) (lf 126452897726550) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 125356540198966) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 137999044313114) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8191237151226128269324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 918817894920978456) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 8634031099575349706824) (lf 16174686381) (lf 16174686381)) (node (lf 16174915729) (lf 1103489671985922086) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 999903577189629984) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 123155772080156) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416622745) (lf 131955623329876) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 1130534361105285182) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178789) (lf 8781505959779352690736) (lf 3178789) (lf 3178789))) (node (node (lf 35736342749213) (lf 100067638165556) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 1130500272620437512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531914428452) (lf 747672307753074696) (lf 55531914428452) (lf 55531914428452)) (lf 10201653272))) (node (node (node (lf 10268844169) (lf 123154631426144) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 116560715481146) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 134701314785312) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7231871356900223533078) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570224147) (lf 8486511163792654336024) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 126457259802696) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 138001863180330) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 972878685588357156) (lf 2105581) (lf 2105581))) (node (node (lf 32437539397651) (lf 98967589650476) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 15704342614) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1130525565817438282) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 999906881764573252) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 954862082821095476) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 1130534357481406472) (lf 125907840344261) (lf 125907840344261)) (node (lf 531485236082262054) (lf 882806691161735176) (lf 531485236082262054) (lf 531485236082262054)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 155653) (lf 94567329103916) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1026919677798563892) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1103472078054785036) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 1071957875511640072) (lf 16040911015) (lf 16040911015))) (node (node (lf 352267) (lf 1053968763756265483) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8634058113476532584506) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 16443179040) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 925806) (lf 7231916392896497319958) (lf 925806) (lf 925806))) (node (node (lf 10403111059) (lf 8634112137980363456536) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 13422755912) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 138003205521450) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248821441) (lf 7969876235535350530084) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 7084387488397454164012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893667069982) (lf 8634112174264247173210) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1126020317460381850) (lf 1103512765488545886) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 1053944576715079738) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 131953475846196) (lf 15369281669) (lf 15369281669)) (node (lf 113812943986883) (lf 1103500665357533196) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 675616912738271244) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 7822194189957278826520) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8633995066380284166208) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1130494776941264932) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7453376400973216923670) (lf 974899) (lf 974899))) (node (node (lf 14295670937) (lf 8633886960198017777692) (lf 14295670937) (lf 14295670937)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1130525564072607792) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7969849215037097885734) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 35738289045536) (lf 8634112179761805312100) (lf 35738289045536) (lf 35738289045536)) (node (lf 123160269275294) (lf 6124994647185017716744) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178841) (lf 8191327254005001420868) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122437) (lf 112159515148364) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 8634031089679745056822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 138001058545686) (lf 13490512009) (lf 13490512009)) (node (lf 15906726117) (lf 7453232280287582666764) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 837753101628162072) (lf 1695889) (lf 1695889)) (node (lf 62126769446929) (lf 8634112159970596012096) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 104457765732384) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279848181766) (lf 954848890963263516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 1103489673596534846) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 1071961172301299754) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 909801896485847048) (lf 15369789635) (lf 15369789635)) (lf 774702707851493400))) (node (node (node (lf 1630343) (lf 704523) (lf 1630343) (lf 1630343)) (node (lf 1351817) (lf 131953610063926) (lf 1351817) (lf 1351817)) (node (lf 99740291179273090748661770) (lf 138001058578458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 882787994900365334) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 954846691940007960) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 1008916274136924232) (lf 16174817457) (lf 16174817457)) (node (lf 1008919579920498832) (lf 1103500667102363686) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16577773750) (lf 909835981346619424) (lf 16577773750) (lf 16577773750))) (node (node (lf 10268893321) (lf 8634112140179386712092) (lf 10268893321) (lf 10268893321)) (node (lf 34638576050203) (lf 1035951066443415638) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866572952) (lf 1103512763743715396) (lf 123159866572952) (lf 123159866572952)) (node (lf 3211559) (lf 8191246178216592326704) (lf 3211559) (lf 3211559))) (node (node (lf 35736342700049) (lf 105565196386356) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505183301) (lf 1103489669972656136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 7969741112153366380552) (lf 15906676901) (lf 15906676901)) (lf 981870490002604060)))) (node (node (node (node (lf 286731) (lf 12080021511) (lf 286731) (lf 286731)) (node (lf 55528357404677) (lf 981883682867068980) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670170696942895236) (lf 137998104870924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 8781505937789120135176) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 1080992560946429959) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1026922977675739194) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167988804) (lf 134703328296992) (lf 5167988804) (lf 5167988804)) (node (lf 17248952559) (lf 855785094336987158) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161240211) (lf 1080947481506611224) (lf 14161240211) (lf 14161240211)) (node (lf 3557179428) (lf 954875279242330188) (lf 3557179428) (lf 3557179428)) (node (lf 5906276420) (lf 138004682096682) (lf 5906276420) (lf 5906276420)) (node (lf 3195139) (lf 101166210170918) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 7527136367765052981292) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 1053962167626055770) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 6051162634893771505672) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195205) (lf 1071978769453793374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 105562176667712) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 102266795671606) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177416278150) (lf 1130534357749841932) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 58830516477995) (lf 7305586270103599759372) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980976582794) (lf 94568200896536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 954868682172563520) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1130500274499485732) (lf 6375989319) (lf 6375989319)) (node (lf 64877763379250) (lf 999883785980084250) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14295670917) (lf 100066027552796) (lf 14295670917) (lf 14295670917)) (node (lf 531454995955236886) (lf 1053954471044661324) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48934106603545) (lf 138001461477438) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149))) (node (node (lf 1946370060) (lf 116559775957036) (lf 1946370060) (lf 1946370060)) (node (lf 4362469408) (lf 1080989262948466788) (lf 4362469408) (lf 4362469408)) (node (lf 6510329944) (lf 7231799291609604079624) (lf 6510329944) (lf 6510329944)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 1008922874092453972) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 100063611895862) (lf 1368229) (lf 1368229)) (node (lf 1646789) (lf 1103490770423824406) (lf 1646789) (lf 1646789)) (node (lf 16175177933) (lf 972878683977744396) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 864774699392434200) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 131954281152576) (lf 11879702701) (lf 11879702701)) (node (lf 15101190345) (lf 137999849701414) (lf 15101190345) (lf 15101190345)) (node (lf 9224480056518695862450) (lf 104465953177632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6715326495144419672198) (lf 1053928081825906716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 125358553464916) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426767385) (lf 1103492972131467326) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 999917870841004074) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 738665108498317320) (lf 15504007331) (lf 15504007331)) (lf 83571944112152))) (node (node (node (lf 40133852274697) (lf 1053962168632688730) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515657) (lf 8633941019886220738618) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 1130512368456482842) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090855) (lf 738672805079711766) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187981) (lf 1035911484024733720) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 109959216545864) (lf 1466419) (lf 1466419)) (node (lf 1080987069563076752) (lf 1103512761730449446) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 991320) (lf 999917870841004064) (lf 991320) (lf 991320))) (node (node (lf 119307280507017) (lf 10469965852) (lf 119307280507017) (lf 119307280507017)) (node (lf 32438948806682) (lf 1053967664244621398) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909905947) (lf 1103503967784779846) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247))) (node (node (lf 87046200935750735069642768) (lf 900818889574252596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 1103492968507588616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 891787497708011528) (lf 61029808365639) (lf 61029808365639)) (lf 819749699241558060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884783653765174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1008905280631341108) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 138001058463756) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128777) (lf 8191237149027105013768) (lf 16175128777) (lf 16175128777))) (node (node (lf 80999653353768227677749252) (lf 983051) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 1053944575440011322) (lf 129754184654988) (lf 129754184654988)) (node (lf 13758980293) (lf 134703730999328) (lf 13758980293) (lf 13758980293)) (node (lf 1974509) (lf 999900282413105174) (lf 1974509) (lf 1974509))) (node (node (lf 12147990675) (lf 7822194192156302082076) (lf 12147990675) (lf 12147990675)) (node (lf 12416622771) (lf 13690912844) (lf 12416622771) (lf 12416622771)) (node (lf 1098997070630109380) (lf 1130507971886301232) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260675) (lf 855785095410728998) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 7822320301741961707564) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 8634103170363527299168) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393756454942) (lf 828739306377019400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 8191246185913173721150) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 8265042165009354391606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1103472078725873686) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245347) (lf 738667307118886924) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647175) (lf 810731503863889944) (lf 647175) (lf 647175)) (node (lf 16040468655) (lf 8634058116775067467840) (lf 16040468655) (lf 16040468655)) (node (lf 1695943) (lf 1130507971080994852) (lf 1695943) (lf 1695943)) (node (lf 2007251) (lf 972878684917268506) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250788484) (lf 8043645193033766928412) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 135802505339063) (lf 1008922871206690900) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 134703731900490) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 972874282441244714) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 11543429164) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1080990362460094566) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 7305604282303086018568) (lf 17248821471) (lf 17248821471)) (lf 3285391))) (node (node (node (lf 1105927) (lf 119856096297046) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 123157516910646) (lf 12416508041) (lf 12416508041)) (node (lf 14564270217) (lf 1103503964563554326) (lf 14564270217) (lf 14564270217)) (node (lf 15906480301) (lf 8191210129628363997196) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 8412616101106624823320) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 954873077937373256) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758963857) (lf 138001058676774) (lf 13758963857) (lf 13758963857)) (node (lf 2023543) (lf 118759604551712) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 119857237147676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639129) (lf 1053958869091172436) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493385) (lf 1103503967247908926) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 1071957878195994672) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 8264961099116549947444) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 134699301552136) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 7453223270889304653832) (lf 55531981545509) (lf 55531981545509)) (lf 1053925885017407512))) (node (node (node (lf 9740205143286557491204) (lf 14630871130) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 8633995063081749282874) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 1130534358689366042) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 7305649325995941199894) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 981868289704280088) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 123158724870216) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 16845832234) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 891802890870800420) (lf 2105595) (lf 2105595))) (node (node (lf 14564139161) (lf 8412526040109193527340) (lf 14564139161) (lf 14564139161)) (node (lf 137451504287898) (lf 126451891093590) (lf 137451504287898) (lf 137451504287898)) (node (lf 51683154083866) (lf 1103500669518282826) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309867) (lf 891820490707484740) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 8633995059783214399540) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1103503963624030216) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391780391) (lf 7969786148149640167432) (lf 65428391780391) (lf 65428391780391)) (lf 94567060389932)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 125356405981236) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 1130511268005314572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 7969903241739952013320) (lf 1974501) (lf 1974501))) (node (node (lf 112710479126669) (lf 8412417942723020161048) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 12483231802) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 134705073340448) (lf 15906480325) (lf 15906480325)) (node (lf 1974449) (lf 8191210135125922136086) (lf 1974449) (lf 1974449))) (node (node (lf 12147990681) (lf 8855211860285916020764) (lf 12147990681) (lf 12147990681)) (node (lf 1499191) (lf 1008918474770874444) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1130512369932877872) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 8633995055385167888428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 1053965466160939104) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 7969624018563054534664) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342663) (lf 7453376426261984362564) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 109960223178824) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 112162400469046) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 137998775959574) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565946570) (lf 7969732107153134878732) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1187979) (lf 819738700836945944) (lf 1187979) (lf 1187979)) (node (lf 1071961176731410598) (lf 123158187999296) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972619) (lf 1130512369127571492) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 101166210138144) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 8633995046589074866204) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 1080980466318360660) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 134705074077790) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 130854232637482) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 119858310889516) (lf 6375612447) (lf 6375612447)) (node (lf 140750441922736) (lf 16107110512) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181475939) (lf 792708304429383688) (lf 7181475939) (lf 7181475939)) (lf 94567060045835))) (node (node (node (lf 581639) (lf 131950455947350) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 8634112154473037873206) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 1130493676758532122) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 8191327223218675843084) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 112160387203096) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8855392028460266979400) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079625) (lf 1130511269750145062) (lf 16175079625) (lf 16175079625)) (node (lf 7986798679) (lf 891820483057057824) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 8486529180390187106332) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526425) (lf 14228062292) (lf 12953526425) (lf 12953526425)) (node (lf 123159866671304) (lf 1103490773510832196) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749209) (lf 7084387492795500675124) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 134702523547656) (lf 1613893) (lf 1613893)) (node (lf 6778552356) (lf 6494001586253917896712) (lf 6778552356) (lf 6778552356)) (lf 10201686040))) (node (node (node (lf 13490135177) (lf 15033524320) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 981886979388653626) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 137999849668640) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913600174) (lf 7305658333195195957270) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1237139) (lf 1008889887468552216) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 1053952272021405768) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 134703462531114) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1071957877390688292) (lf 2007277) (lf 2007277))) (node (node (lf 50029725442067) (lf 8264961094718503436332) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 131949449314390) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245001371) (lf 1103512764146368586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 1071964475802632260) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 8265096207105371308084) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 1130485979237498892) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 891813890416492552) (lf 16040911075) (lf 16040911075)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (node (lf 1017911383462019235) (lf 98964100268084) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412670172896167502018) (lf 1130493675819008012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 7231979435594699227144) (lf 16577781959) (lf 16577781959))) (node (node (lf 614411) (lf 126452897874022) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 16845832224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584202800) (lf 7305703369191469744150) (lf 7584202800) (lf 7584202800))) (node (node (lf 12013723795) (lf 1035911485232824344) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 954875276960628812) (lf 12550824099) (lf 12550824099)) (node (lf 48384216547396) (lf 134705073340458) (lf 48384216547396) (lf 48384216547396)) (node (lf 141303352131776) (lf 8191237164420267802660) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 85232590831888008332066826) (lf 8043618180232095678508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 1035947769116541018) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956382669815962) (lf 1130534363252768862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277119) (lf 972888582535184458) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 102263910498362) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 12080578612) (lf 125906229502117) (lf 125906229502117)) (node (lf 927851487757353094) (lf 1103503963892465676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076801099) (lf 6493929530858903093260) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 774702704563159064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 918839885153534016) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 134701180600356) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 7969885235038023893014) (lf 811091) (lf 811091))) (node (node (lf 12147990661) (lf 810733702887145500) (lf 12147990661) (lf 12147990661)) (node (lf 65425170161703) (lf 8634112166567665778764) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 1103512762401538096) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 8781505954281794551846) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 8412670155297269645356) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 1035953266674679908) (lf 4362584112) (lf 4362584112)) (node (lf 122610177917086) (lf 6493929528659879837704) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277145) (lf 8191327257303536304202) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 954863184614424630) (lf 11879637157) (lf 11879637157)) (node (lf 14564270279) (lf 1103486372377247766) (lf 14564270279) (lf 14564270279)) (node (lf 15906726093) (lf 909804095509184524) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302667) (lf 102264782405656) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893214409) (lf 1130525563267301412) (lf 13893214409) (lf 13893214409)) (node (lf 1859795) (lf 882802288551657504) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1008922872817385556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 1130511271360757822) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 891820483057057834) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8634103141776224976940) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 972852292208558088) (lf 15369789603) (lf 15369789603)) (lf 774702708119928856))) (node (node (node (lf 1122313) (lf 1138774) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 12214796342) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385855918090) (lf 1103486372645683226) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 891795194289324054) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 116558433779736) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 1026930672914841672) (lf 16174686353) (lf 16174686353)) (node (lf 1080977173958426768) (lf 1130522264866586662) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8121139288) (lf 972886377069330464) (lf 8121139288) (lf 8121139288))) (node (node (lf 12416393367) (lf 126454307012636) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 1053965465221333078) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008925627771322520) (lf 1130534361507938372) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227943) (lf 8191327243009885143088) (lf 3227943) (lf 3227943))) (node (node (lf 53328528744465) (lf 7822320306140008218676) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042054213) (lf 1130511267736879112) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 8191102041038283653128) (lf 15369543845) (lf 15369543845)) (lf 85771236081692)))) (node (node (node (node (lf 286739) (lf 918834388870463542) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 119858847760436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167501956) (lf 1103478675124649996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175128805) (lf 7305793433487435923464) (lf 16175128805) (lf 16175128805))) (node (node (lf 1155085) (lf 128651921129578) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167988748) (lf 138001863180320) (lf 5167988748) (lf 5167988748)) (node (lf 1974511) (lf 882806692101259286) (lf 1974511) (lf 1974511))) (node (node (lf 10537345171) (lf 10201530392) (lf 10537345171) (lf 10537345171)) (node (lf 434226) (lf 116561923440716) (lf 434226) (lf 434226)) (node (lf 14564368595) (lf 134702523875376) (lf 14564368595) (lf 14564368595)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 8412580083304722071596) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 128657491050586) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001951) (lf 6124949611188743929864) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227973) (lf 7305793463174249873470) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 981890277923356679) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 105565330604086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1130488178931875862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 60480320979018) (lf 7969669056758351577100) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7527046286980775231620) (lf 7822230218754297856024) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 134702523777060) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669))) (node (node (lf 810733705035399300) (lf 8043618171436002656284) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105015777091763) (lf 128656551526476) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 134703329247300) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301))) (node (node (lf 2147721228) (lf 1026915279752052780) (lf 2147721228) (lf 2147721228)) (node (lf 106115691389105) (lf 15301804132) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332622901280) (lf 7305586267904576503816) (lf 53332622901280) (lf 53332622901280)) (lf 3318163))) (node (node (node (lf 1351813) (lf 116557561659476) (lf 1351813) (lf 1351813)) (node (lf 12416589991) (lf 12214517814) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 1130512368188047382) (lf 13490495625) (lf 13490495625)) (node (lf 16175177901) (lf 1071957875780075532) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 12885884992) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079631) (lf 1103478676869480486) (lf 16175079631) (lf 16175079631)) (node (lf 2007269) (lf 107764488110112) (lf 2007269) (lf 2007269))) (node (node (lf 711652314142883974) (lf 85769960734748) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416639157) (lf 8634112170965712289876) (lf 12416639157) (lf 12416639157)) (node (lf 103971162662587912732344344) (lf 1130514569895690302) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244315) (lf 1071978764487606314) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 1053936878858616876) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1130493675550572552) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 6493992579054663139336) (lf 15772442819) (lf 15772442819)) (lf 83572212547608))) (node (node (node (lf 9739988966106397196292) (lf 1053962168901124186) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 864793391090106426) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206509478091) (lf 1130514567479771162) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090831) (lf 6493992586751244533782) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456905) (lf 1053925882802651160) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 13422477384) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 828753601907441700) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007063) (lf 7084360466799689891884) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911276699) (lf 125352379449430) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130525565549002822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 972881985465417790) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919820304) (lf 109963242962996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342723) (lf 1130514566271811592) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365607) (lf 999873890375516168) (lf 61029808365607) (lf 61029808365607)) (lf 819749699509993516)))) (node (node (node (node (lf 1106053) (lf 1008906381418037302) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 1103486371706159116) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 7453376393276635529224) (lf 1974503) (lf 1974503))) (node (node (lf 81000833945388945089052676) (lf 1138808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 128655343566906) (lf 129753983254668) (lf 129753983254668)) (node (lf 15906480331) (lf 138002265882656) (lf 15906480331) (lf 15906480331)) (node (lf 16175177905) (lf 7231979443291280621590) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295474323) (lf 8412490002516081475612) (lf 14295474323) (lf 14295474323)) (node (lf 12148170917) (lf 981896877006602316) (lf 12148170917) (lf 12148170917)) (node (lf 52232775721031) (lf 1103489672657010736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3285391) (lf 882806693175001126) (lf 3285391) (lf 3285391))) (node (node (lf 120409073901723) (lf 8265042159511796252716) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299327662) (lf 1026943868396666976) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12913148743045081579550) (lf 7231754255613330292744) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227975) (lf 7969903271426765963326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 900819989085880374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1130493676490096662) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245323) (lf 101164465258508) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385055) (lf 98966247473176) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 1103489671851704356) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 8191327230915257237530) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519223940) (lf 864776898415689756) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 101717107859607) (lf 1026937269984608340) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 138002266783818) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 999895880608120874) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 8265123224305089069100) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 15436021862) (lf 106115624272048) (lf 106115624272048)) (node (lf 17248821465) (lf 7969687068957837836296) (lf 17248821465) (lf 17248821465)) (lf 3252619))) (node (node (node (lf 73735) (lf 123154362794070) (lf 73735) (lf 73735)) (node (lf 1515687) (lf 8486529194683838267446) (lf 1515687) (lf 1515687)) (node (lf 1646729) (lf 1130525562327777302) (lf 1646729) (lf 1646729)) (node (lf 8855504637150434525356) (lf 7305793435686459179020) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695919) (lf 900803496411463704) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8265096218100487585864) (lf 12953460909) (lf 12953460909)) (node (lf 16175079629) (lf 1103486373450989606) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 122058139484192) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 8412724189696705167388) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 128657088397396) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 1130525565012131902) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244321) (lf 7231979457584931782704) (lf 3244321) (lf 3244321))) (node (node (lf 999903581552459926) (lf 8633895980591412068404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 137997836435464) (lf 14161633475) (lf 14161633475)) (node (lf 6778798148) (lf 7969732104954111623176) (lf 6778798148) (lf 6778798148)) (lf 83571944390680))) (node (node (node (lf 9740205143287027277830) (lf 1035951068658057312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747488291) (lf 8412670162993851039802) (lf 32438747488291) (lf 32438747488291)) (node (lf 120410416439491) (lf 134701180551200) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913796814) (lf 7969732112650693017622) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 92484965266054652776169490) (lf 1026930674257133640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698586323) (lf 138001460477994) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 972867685371428900) (lf 2056429) (lf 2056429))) (node (node (lf 972878684850667656) (lf 8633886968994110799916) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078618) (lf 15435874390) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51683154018330) (lf 1130522267282505802) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178801) (lf 909834889216999492) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 918833288083767348) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1130525561388253192) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8191147077034557440008) (lf 61029808136231) (lf 61029808136231)) (lf 94567328825388)))) (node (node (node (node (lf 1597573) (lf 864793387331960839) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 126455917625396) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 1103490769752735756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 8191264170624869285896) (lf 1876169) (lf 1876169))) (node (node (lf 112711552868493) (lf 702645112806801432) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 900825486644019264) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 138003608223776) (lf 13758931085) (lf 13758931085)) (node (lf 17248952497) (lf 7305793441184017317910) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295474329) (lf 774704905868115996) (lf 14295474329) (lf 14295474329)) (node (lf 34638307680295) (lf 123158993305676) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907527) (lf 1130514568956166192) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 918828890037256236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 128657893703776) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 8190984947447971807240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 109960491614280) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 954863182332723254) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1103478675795738646) (lf 13490512069) (lf 13490512069)) (node (lf 1126029664987136202) (lf 747674506776330252) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1187975) (lf 819738703118647320) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8634103152771341254720) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103492970386636836) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 882796790993436704) (lf 2023603) (lf 2023603))) (node (node (lf 47832446984211) (lf 918820093944234012) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322647) (lf 116556286312532) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 138003608961118) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 882809985133166634) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 140750441873584) (lf 1103458883646619656) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778806339) (lf 101164196823048) (lf 6778806339) (lf 6778806339)) (lf 9060401163))) (node (node (node (lf 1122439) (lf 9060679766) (lf 1122439) (lf 1122439)) (node (lf 1450149) (lf 126456051843126) (lf 1450149) (lf 1450149)) (node (lf 58829979623499) (lf 1130494776270176282) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 8781650055176219508748) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 954846689658306584) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 954873080219074632) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141137) (lf 1103490771497566246) (lf 15101141137) (lf 15101141137)) (node (lf 7986798647) (lf 909834881834975264) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 8634103132980131954716) (lf 48930482233353) (lf 48930482233353)) (node (lf 864792845495992472) (lf 119854821228630) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627771322520) (lf 1103500669115629636) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227941) (lf 7969876242132420296752) (lf 3227941) (lf 3227941))) (node (node (lf 35736342732825) (lf 837768494790950964) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 138001058430984) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789637) (lf 828753600028393480) (lf 15369789637) (lf 15369789637)) (lf 774704907143184412))) (node (node (node (lf 7379382255801213173892) (lf 125353386246244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 1026922976333447226) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 16844668960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 7969741119849947774998) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 128656283091016) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 138001997414442) (lf 14698569875) (lf 14698569875)) (node (lf 140754267570412) (lf 7231979450987862016036) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 50031738724379) (lf 8633895976193365557292) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 983126) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021967331868874) (lf 1130534361910591562) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 909835988728627270) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 8634031088580233429044) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1130488178260787212) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007367) (lf 909828288926007304) (lf 15504007367) (lf 15504007367)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 12080300084) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1130494775330652172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7305766411889671651336) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 15435874315) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1008908579166224442) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 134702925594656) (lf 1679437) (lf 1679437)) (node (lf 925744) (lf 7969786155846221561878) (lf 925744) (lf 925744))) (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8265096220299510841420) (lf 12550824083) (lf 12550824083)) (node (lf 5906276434) (lf 138003608223786) (lf 5906276434) (lf 5906276434)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 837764096744439852) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405495) (lf 126458467762266) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 5534653800828964536328) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 999917876880851032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 8633913996089433210934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1130525561656688652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076801067) (lf 828744804203675660) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7526974222789667537028) (lf 8264916047727113371672) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 112163071557696) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 137999715483684) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 8191246163922941165590) (lf 811059) (lf 811059))) (node (node (lf 14295474309) (lf 98966515908636) (lf 14295474309) (lf 14295474309)) (node (lf 65424633159703) (lf 1035940072535146572) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1130534360165761072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 2147721242) (lf 8634031084182186917932) (lf 2147721242) (lf 2147721242)) (node (lf 4362584096) (lf 1053967665184194660) (lf 4362584096) (lf 4362584096)) (node (lf 1843297) (lf 828744803935240200) (lf 1843297) (lf 1843297)) (node (lf 3342681) (lf 8781650096957661364312) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 116557292945492) (lf 1155205) (lf 1155205)) (node (lf 12416508069) (lf 116560447045686) (lf 12416508069) (lf 12416508069)) (node (lf 13490512009) (lf 1130507970141470742) (lf 13490512009) (lf 13490512009)) (node (lf 15906726061) (lf 972854491231895564) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 7822284261949826400280) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 1053947873974894656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101190349) (lf 1103512761596231716) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 891809487940616224) (lf 1859763) (lf 1859763))) (node (node (lf 100615582834835) (lf 1008892084881113116) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1103490773108179006) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293463) (lf 972885277557686314) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1026915281094344748) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 134699301470216) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 999873890375434248) (lf 15772475619) (lf 15772475619)) (lf 900803497686532120))) (node (node (node (lf 13745036271621) (lf 1035947770391609434) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515697) (lf 7527136375461634375738) (lf 1515697) (lf 1515697)) (node (lf 99740291233317385788735498) (lf 1130507970409906202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143398363182) (lf 972859988789952534) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9731940489) (lf 1008889885857857560) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 1053952271081717832) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069697327248) (lf 1103503965637296166) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 991350) (lf 999907975236206624) (lf 991350) (lf 991350))) (node (node (lf 14563877015) (lf 1053928082765594652) (lf 14563877015) (lf 14563877015)) (node (lf 34088820293674) (lf 123153356161110) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794139) (lf 1130514570432561222) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 8781623053369664536624) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293657) (lf 8265042163909842763828) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 1103490769484300296) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 792708304429465608) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 10470121500)))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 8412724202890844700724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1130500272888872972) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 7453367386077380771848) (lf 15504023753) (lf 15504023753))) (node (node (lf 42333143932933) (lf 128652189565034) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768634421388) (lf 8634112156672061128762) (lf 96768634421388) (lf 96768634421388)) (node (lf 42336164282380) (lf 134703462531104) (lf 42336164282380) (lf 42336164282380)) (node (lf 17248952559) (lf 891813891356016662) (lf 17248952559) (lf 17248952559))) (node (node (lf 12147957907) (lf 6641602571436743295004) (lf 12147957907) (lf 12147957907)) (node (lf 3557179428) (lf 1008918473160179788) (lf 3557179428) (lf 3557179428)) (node (lf 14295916741) (lf 138001058758704) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 7010555472807673069606) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 864785694508711980) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 1080983765390327898) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909938767) (lf 630578717441228808) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342661) (lf 7969876249829001691198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 1053947873035026439) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 7822320307239519846454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 134700240994326) (lf 1646665) (lf 1646665)) (node (lf 60480320978986) (lf 693631311247785996) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 253969) (lf 810731501582188568) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 105561170034752) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 138001058660388) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 101165404864538) (lf 2056437) (lf 2056437))) (node (node (lf 954848893111255172) (lf 837755300651417628) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091751) (lf 1080976068808933452) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 134703463465030) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 1053936877918928940) (lf 10537361549) (lf 10537361549)) (node (lf 141300197744825) (lf 1053968764695822438) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510280736) (lf 7969669054559328321544) (lf 6510280736) (lf 6510280736)) (lf 3211631))) (node (node (node (lf 1613957) (lf 14228217940) (lf 1613957) (lf 1613957)) (node (lf 11879637129) (lf 119858981978166) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 1130514567211335702) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 7231979437793722482700) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 900803494129762328) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 918844283200045128) (lf 12953460911) (lf 12953460911)) (node (lf 15101173961) (lf 1130500274633703462) (lf 15101173961) (lf 15101173961)) (node (lf 2007253) (lf 108863999754272) (lf 2007253) (lf 2007253))) (node (node (lf 819738705199775878) (lf 10469687324) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526455) (lf 1035944470581657684) (lf 12953526455) (lf 12953526455)) (node (lf 103972048106303450790821912) (lf 1103500668712976446) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293467) (lf 882806693846089776) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 128654404042796) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1103473177297993736) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7231862342004387381256) (lf 15772442787) (lf 15772442787)) (lf 1026904286984699928))) (node (node (node (lf 79791760533807327459983364) (lf 119856096542810) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026571307) (lf 105565599039546) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 1130522264061280282) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090799) (lf 828752501456273430) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187977) (lf 83570937479192) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 138000520839210) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 7305658340891777351716) (lf 2056411) (lf 2056411))) (node (node (lf 12416393353) (lf 7527082324569524437036) (lf 12416393353) (lf 12416393353)) (node (lf 137451705688242) (lf 15301640278) (lf 137451705688242) (lf 137451705688242)) (node (lf 50033349713947) (lf 1103512763877933126) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 999903583229689918) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972919787536) (lf 8265060178308352278580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853827) (lf 1103500665089097736) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 7231916385199915925512) (lf 56631493189671) (lf 56631493189671)) (lf 900814492802809900)))) (node (node (node (node (lf 1138821) (lf 1053942377691824182) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8634103146174271488052) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1130507969470382092) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892553) (lf 7969885227341442498568) (lf 1892553) (lf 1892553))) (node (node (lf 81000834017446539126980612) (lf 7822122132363240767512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1080966173204283450) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980237) (lf 134704670638112) (lf 13758980237) (lf 13758980237)) (node (lf 16175177905) (lf 7305766419586253045782) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295670931) (lf 8486276978811053899804) (lf 14295670931) (lf 14295670931)) (node (lf 12416622757) (lf 8412724216084984234060) (lf 12416622757) (lf 12416622757)) (node (lf 52232775720983) (lf 1130511270421233712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 891813892429758502) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868947) (lf 900814491527741484) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327646) (lf 125359358771296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 7305541231908302716936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 8191327250706466537534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 8486421108292781178934) (lf 11745419427) (lf 11745419427)) (node (lf 48933166948361) (lf 1103473178237517846) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234498250) (lf 972854491231813644) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647199) (lf 7084369463003828371480) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8634085138372831739968) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 1130511269615927332) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 972867685371379744) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273092) (lf 105563585773596) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015642841239) (lf 1035944469373567060) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 134704671424600) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 108863999754282) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 8634058105779951190060) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119024) (lf 1080992561483350122) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668568) (lf 738665108095631368) (lf 140752589668568) (lf 140752589668568)) (lf 3187075))) (node (node (node (lf 188423) (lf 123154631229526) (lf 188423) (lf 188423)) (node (lf 1368201) (lf 1026920778652483638) (lf 1368201) (lf 1368201)) (node (lf 14564270217) (lf 1130534358420930582) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 7969876222341210996748) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 109961363914776) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 8412670170690432434248) (lf 11879686289) (lf 11879686289)) (node (lf 15101173905) (lf 1130507971215212582) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 972881979022753824) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 1008892086491807772) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 1080980466855444564) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307448473) (lf 1103512763341062206) (lf 119311307448473) (lf 119311307448473)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 18144022470681) (lf 819754096281436212) (lf 18144022470681) (lf 18144022470681)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 6778798116) (lf 8781388844198808289288) (lf 6778798116) (lf 6778798116)) (lf 83572212826136))) (node (node (node (lf 13490004101) (lf 123154362990688) (lf 13490004101) (lf 13490004101)) (node (lf 58827831894059) (lf 954865383637680186) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 137999715434528) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796782) (lf 828753600967917590) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3422740499) (lf 8412724187497681911832) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 8634112164368642523208) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 134703328297002) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7969786163542802956324) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 810742498980167724) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 128650914381910) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 1103503968053215306) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211569) (lf 972885284000301124) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 112162266251316) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 1103512759717183496) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427854647335) (lf 855785093397463048) (lf 65427854647335) (lf 65427854647335)) (lf 981879286095626284)))) (node (node (node (node (lf 1138823) (lf 981886982677020730) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 1053941276905127988) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 1130512367516958732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974473) (lf 8191327221019652587528) (lf 1974473) (lf 1974473))) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 109964048269376) (lf 4228259887) (lf 4228259887)) (node (lf 15906480269) (lf 138004682096672) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947))) (node (node (lf 12147957893) (lf 94568469331996) (lf 12147957893) (lf 12147957893)) (node (lf 34638307680279) (lf 8634103159368411021388) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 1103500667773452336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 112161729380396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 675614713043927048) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195211) (lf 8781541999571487998020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 1035937874518523976) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 8265096208204882935862) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 1130500273559961622) (lf 14564270279) (lf 14564270279)) (node (lf 1126030764498763978) (lf 828753600296828940) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 1026926276210622528) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1130514568150859812) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 891803990382395424) (lf 2056419) (lf 2056419))) (node (node (lf 84022336846697872777953286) (lf 112160655638556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 14227783764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 134706147819630) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 972881979022753834) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 8634085127377715462188) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1130480481410842632) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 882780298318970888) (lf 7181492323) (lf 7181492323)) (lf 9060679691))) (node (node (node (lf 1237127) (lf 9329115222) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 1053942376416755766) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 137999044395034) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897103) (lf 828747003898052630) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473613) (lf 8265096191712208519192) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 116561655005256) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079569) (lf 1130512369261789222) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 972885277557686304) (lf 7986667575) (lf 7986667575))) (node (node (lf 48380659310614) (lf 1026906485001322524) (lf 48380659310614) (lf 48380659310614)) (node (lf 1531963) (lf 14630469718) (lf 1531963) (lf 1531963)) (node (lf 123159866671256) (lf 1103503967650562116) (lf 123159866671256) (lf 123159866671256)) (node (lf 3309861) (lf 7453376415266868084784) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 7527136372163099492404) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 1103486371437723656) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789605) (lf 7231871349203642138632) (lf 15369789605) (lf 15369789605)) (lf 819740903416971292))) (node (node (node (lf 106507) (lf 125353654681700) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 102262635151418) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 134701985955872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 792716001010860054) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1466515) (lf 1026904285978066968) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 1080973869785677896) (lf 12550856883) (lf 12550856883)) (node (lf 981901281160872082) (lf 138002265882666) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17248952545) (lf 7969849213937586257956) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738740763) (lf 819749698234925100) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 123159932829786) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126021967331868826) (lf 1103503968992739416) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277107) (lf 972886383511928902) (lf 3277107) (lf 3277107))) (node (node (lf 12013838499) (lf 954862085102796852) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 134699569905676) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 972878683709308936) (lf 16577847527) (lf 16577847527)) (lf 1035922481624170540))))))
set_option maxRecDepth 524288 in
private def p33927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c600f906f1a4e327c37880e117f241c40e7907320a7414c1ca50738d861adc1328344a0e30ac437882d5073141be0bc801f0dea416e15e8290a02b0a7402c86f1017240dc39c839f0e220e543b2831b045905e612d801f04fe1bc41448d0b1a4e020c14d81790366074c0e78d8518ae327c815805701ca02e439c87110eca40546769037209b40f41cf831b072940560bc81b304b6007c68580830512349c14d81d31b0a40ac0e78c5700ae327c07280b90e6a1c243ba827f058a1bc41cf9015072905e612d801f05121bcc3788179056a40ee1ce8399065e0ef20bccc9f04b6007c1448d2720de2fe40718d0b19da07dc02c904d034640bc639804920ce021c053829b010609fc378903b072a0e7c16287750e12127424b87070eda35946be827900720f0c0bc80128e2b1c543b05055837a04fa826cc9f209a41bc5fc504d84b6007c685904d056a33b40fb80cd0512349c14d80830de240ec1ca839f20b540ee12d801f0512349c68581f705360c6c82a903aa0df097c6a0506d8f6e1d82826c25b003e0a2481fc6f30de20e74826839884b730ac00f9069193e037403f86f51a160a5483681d3039e072c6c28c5718e6069481f815704b540fe02b902b207e417c05c82a3048a33b2836c01f20d20ac4378906c84b7096c5fc506da0a60e62835c7b90e9541a637a8292a0cf007c37a86f1017e03041cc82db01d60a4a832c4bb0b4941863db8790803f007c6a0505f81ea015c8305057817240cc3a8502f8de21bbc0cec089033940a681781a5010e30aa13bc6c30d6e017c03083452051007e68586f104ee007c010805d017a032c066901f17f20e6463983ad193e40bc82f8d2684ef342c3788c9f04ee349c1d6839506360cc41978c5719da015c0fb82a304b209941168cc917f21d8401b80e102ae4146384871d00d909de6858277050233241418c2b0092021c14d90570de21bbc64f903f04be2fe482f81a3014a02fc813819d06360cc41978c7318ae33b407a81f720a1417e02a80e5207e0a6c041905f03a6073c0e58d8518ae31cc815815720c703d405c90618e6a1cdc39c87090e1a1c443a8874b0e8607ac0c285890281417e14d80830de20e741cc8331065e0e7c62b8ced02ae07dc82c505d8396407a82bc2771a16020c37880c1018e034414c82b5056233b469381f705020a0c6648c2b009202940d19057072a0e7c64f905b04be2fe282dd05902aa055c62b80fb02954166072903f00b207a43a887550e121c4439a87610e4202e4117807500da17a420a80391ae2167c6b250579a1609dc1588d270502332415a8ced03ee0a6418d833118ae097c5fc8c9f20ab016411687610e121c74071903f20a2055c001806ca0a301640ab813f045a412e3a290218f661d9a403c13f00da20163a087158f6e1c7213bc6ef04ee26ea1cbc48708c109de8208d0b01061bc43768805100e26244e7827720960e5c1cf9051018203541588d270e2a327a1cbc6f1072a0e5c3788d0b20960e6415a839520821b0c35b8c57068a40841a989d11f6e22aa825c6ef0dda074c0e781cb1b0a315c639856d1afa3fdc8258d70a0a34144829c3ad1a8141461cf8d0b0de2262437689cf04ee201482080831a4e41440e98d85193e40ac0729036a0a31bc4827c6f3073a41361a783bca097147c4d95049892e1202810d04901e603d4810504980ae1bc41ca839906360a6415a814519da1d1c0fb822d208f1c643b450458b7618b2821c76901721c6439e50398de21bbc81c5041993e40fe0d986f10dde06d40db8c7318ae022481c503d83ee08b281dc39718ad40e608181a0a06f0b1481ac0b90eea40ce3db87348e2b1bc437780e5058a1dd43bd87090e2a1cd43ab80b9205636142d085a703da068c817819d18e540c612e83bca05f068c0d28c2b205b011c052502b8dde1bb425584a71ae23fdc6be50298de2032c066839ca04f1bc405f902581820e72811c3bd07314086639901f8de21bbc80ec0890341406e4e590198daa1b9a80bc533136540561978d40872f0cc46a04395872e03441ca50138de21bb415c867f01a60e62808c6cf07ee144a807c2e1077940360ef85aca0171b54372500982fa069a803c2bd07491ba629786e8a00b13bc283500383ce16b2800cfe300613ffe0f383a68d1307841d343718de20dc2169c2e705a6035a290c6890df913ae36f853102761482270c4e1018613aa7fec52709de14127fdc019005a101a7fcc1ff06e53f4e1e78fd29fef022c25c83cf09093fd6368835506313fce07d812c9fe31d847f7c7b70ee90dce37883729fdb02fc061859c9fd7018c2124fe98f661d127f3c2f906313f9606480cf00613f8e0ff82010d953f8603184b908493f7e229807c9fbb130c06b4fdb820213fa7ecc0fb025d3f5e37686f115293f56159867c9fa7022c25c847c9fa316cc37e4fcf97da15b45fa4fcd8e061bf27e3c08b07923f1a2cfc4b300c610ec1e384268b37167c069859a9f8b12cc7e24fcb896a16827e4c05d01de113403e4fc7892612c423e4fc5888613a27e1c6b30df93f0622e85709f7f194c37e4fbd8d921aec0e481cb06853eee22e85769f73132c26e80d69f6f1b5c29b86e89f6b042c0cd4fb38db21ba27d8c4f709f200c27d7c6e90d460c2a32ec65b0cba02e27d6c2bf0d0d3eae179837906cd3ea62c484f30ae1) (ReplayFast.packedGroup 6 0x87485b80830e32002485686b70d7e182c00f80b305424124854896319c207dc85587630e1a1dbc13c86ef170e098c0bf8bed01c640524b1c6f10dde1bb43148af7151e2e0c5d1817d0bb6258c1f180a31649272e00486b70d7e182c4e550b792a2002485686b70d7e182c0e7904f003e02cc1509069216e42fc0418c0717fa300485580e5036a410a85bc4ad217e307a4a8c009215a1adc35f860b039e413c00f80b305421bbc8618ccb19fa2f5425680e3216e302c01a90bd086633e47e38cff1816317c83186ef0dda06c463e81a5218e258c22e8950a18f06d40d280b9012a431639a87b70e5142de86290c317aa33f404390b7086633e4075849d009602a2862d0c317aa33f438c86f520d20a4410e90b7009210d42198d0319f21274288840ca1871c6407790ba92b7037c14382c69243021c02080a4922f245c490820912b543063788a90a177017c021816300f91c6600490ad003e02cc150842f0e3242ec6058ccb19fa037c25690bd08aa2f5285ec035210201c4117871d00221c243c8841ca1771c64834842f00121adc35f860b003e02cc15090bb08aa42f485fc283139542f68568c07183e2efc85584ad210142ee07280df18011c6621780090d6e1afc30581cf209e02cc00f845520c642dc38c90498962412238cc2a121521c6485cc0e501c62f22854c4a9095a359a38cd0ad0de21bbc376871919be31ac6b390ab0c521d945478b830e2205fc8594719a17242ac3b490810e322fb43cc90a8a1731bc437786ed18ba338431483c5151e2e0c20e817f0e371e6c05c871b0e7d42063b087690e121c6438e8799210142de0048087215a007c05982a1199633f45ea84ad01c603ac85b80d5209233fc1e2841d0f221e6438487190e3a1da40388005045d42de0e7904f18be418c02f86f1073a035c18d84b50466341c3b281c1216b1c44859c739017142068408070a1631ed43ca50af8ed21eb43cc50ad80b2016c66f50ab83ee08ba854c3c50839429622a807ca14311042155049810e1bbc3769048816702cc8508bd92147038464050a184d6343a84fc6f30de21b0c35b834520730ef41ca4179878a147c21040b3803e41cc0048ccf055602cc0d981cf039631840408178816702cc0048ccf003e428467790a301aa429481c909ea14b07dc15580590dde1bb48278c61214a08bc2fa8d1b1fee3474314903b1a46429e2b68b8ca14b413c6309073055601643b287110e7202e40e0903b1a45428e0048ccf003e02cc67781f7010e428483982ab00b21bc437786ed0d861afc35b8399073a0d3c18d8277196e0d1411680d7209e1d9463087110e7202e40e08d23097e12ec3058d1b1a3a17d43148a8f02fe2e0a850c08319dd427e83982ab02f3343c130826b02f140e604390388167007c8398009199e0aac02c86f1181e01fc67780b3213e428c85080b9073a031c81ccc81036a06dc6309039187d428e0fb807f0556016437786ed0e6e1ce438687110ede1d9411785f51a363fdc68e862904f60a1465582611a1d427e84f8c0e816700246678cef03ee303c00f90730556016418d822d0eca1c4439c80b3214301fc0d990a08167333c67781f70556016418d822d0eca1c4439c8c0f00fe41cc05990a18172427e06e8c80a0e71bbc37684a9095a34747fb8d1a816702cc8278c61036a3202827c089207140ee37785a4816730fc0db8c8080131bc415a80090366413c1cc4009803e41c481d82b50de61bc400483bd072a0e6418d833903a6072c68780831886095c8394009854e020c15a86f1048e0cbc1298395073a0e7c0e981cf016605e40048c0117f6301483b8bbe82f332046558bd920ee30fa004c0830506037c00440b38dde1bb405984a9095e12b40bc909d9fee35b284dc743027d426607980f520ba317a84bcc6b1fee31b284ac06d000604fa849c09321230b14847c72b0f721dda846c08b211712c406b5089a10a02e2843c7b50e8542163a190838f6a1ce2839cbdd00ae0a840718c8518c641cc0ab80f50e763fa409f503b849640ea3bec7190ef94206003841c80130a8437786ed058a40dc3ba800900ae016c3848c3b189a1db47fb827b0c52313a831c0810106317a81dc2b50de61bc4831903aa0ff317c0de8c3aa0fb32bc1408cf2a0f71e7c231506f8f6e1d02831c6f50522007c05f81b303a6073c0e5907101060a9c8378cab186a316c63b8cc501ca12bc83c906302ae32bc1298bcca0f3021c0d1902ca0df007c83882a70106073c0e981b320de320461f8d23095e41dc83c8bd8a0c7015c831507984a6343a83bc057006e03840ab903380da02e4819871ca0df007c83881f50396073c0e981b301a61bd4148828104aa41ba83ac51f028941ce6218d3d00ae12bc05c506f810e1bbc3768c4300ae41bc8248d34a0e30954679506f854e020c37786ed095218a44db827b0ede1c3439b80b901ca31642b68c9c996f1bcc37880bf2045096e65b8bcd086632ea0bcc2a70106347465f8c951af20a0407284af206d007e37a801f02f20a4412d90531a81419e2f48420a0a71bc41d69041865e0e5212dd04102f2332467681f300b2096c04390670de241bc69382b11a16020c151907120a60e741cc831b075a08b43b287b504ee1ce406b84a30171414e68582a30106016437881d31b0a40ac05c87390e221d9481e831b20a5)) (q (ReplayFast.packedGroup 6 0x199400483210dde1bb4045870d0bea12c4330848500fe0a1c01685f320ba15ba386c0b30f6207cc02c801f054208bc3b087090e3a1c345f4803700da055c64847b181c6037c8248bbe8e1b007c25687610e121ca404580b30dde1bb43d8904909623f1c5df848117ca01fc143803d0e191ec63b087090e5200dc840843301161bbc376904909623f1c60d848100fe0a1c386c487012d199602c82a10dde313c61a8bc3189a07cc07184ad0bea08bc84084331f8e3122190c0090d6e02cc2f886f10e1a0e5436182c1068a0c8461d8cff00ae1bc41ca831b003e0a8437786ed0d7e1adc0458ff70c16240c06a8485199633f401684ad0bea41745618883046641fc3b287110e721ec405c82c30cc9240e37686ef1fee1bc41cc81d312c6332a386c2c10e1a30ec38685f10166002400f86ef0dda1afc35b8cff1fee182c4818cca94b7034c1ce490399e61bb43778ff70116015c1509015069e2dc406a848519fa31f401683bf095a17d407281b720ba296c481813b08421e5483190b496e31bb43778ff70de20e740e9896399fa341c2fa851f16e11c362f883211a6a0024190801f0166334c35b86bf0dda1bbc7fb860b054234c42fa896312a1198637786ed01163fdc2408497183d0c8604185f10582007c05982a100121bbc376832119c230e463d8ff70bda12b466f4321816609ac85c8261010617c4160801f05421bbc376870d050230d465f904d1fee06dc65d84ad064117c60598bb1204e007c81a86290be22ec433084a9010a02cc1508321036e1c34140904ca0d31bb4564504d84c231da386c1f700b21bc413d876d0ede1c2438687750ec6413416250158de20d6c1a98394864307dc02c82a10de21bb480a80b905021ce43888765207a0c6c190839506aa0c2c51050358be22ec400f84a9010a02cc1508c7d206a09ac5ea5035836e41dc1308ca6a04f0394071826b1791359e0db81bd18b117c65d8801f058202cc61d86f50dda18a41308c35052217c25d8c0090582427a38cc281180919860048cd3003e00240598ccb0c521bd437682610522328c2f8c281139d17b60db826b04c22f4483b8ca286cb33842fa8d6685830b040e7904f003e02cc15080090dde1bb4831871906ca17b4670808b0cc217c432c904909623f1c603848119b60a0c01e8487058e423c04b49b78f721caa334d035058d17c600485f10165198606f9049180d17c6376904920d2301c14189ce8bdb007c00481cf209e0b041b2856f0e32418c05986ef0dda17b47fb8669050232fc1308d348bdb007c2fa81f700b202cc15086f11ace17c42f9827b0eda1dbc384870d0eea1d8c81e831b072a0e7c16280df0bd917ce00f85f501661bc43778661209241a460f89bb1312037c0bf90148be3007c2fa80b3050617b68248c1e8bd70c6c81e456f8dde1bb462e8c6d0bea3fdc6354365839e413c16085e90012007c1b28c5d0bea31ac02f84410bd90d9600f8719039e0b04004856f0c5226dc6748ba319be17c42f5862906c917b6259842a8adf007c38c8629058217cc2f68365976215bc35583651fad2ec637786ed171926de37786ed214d1c660e7904f20c60b0400f80b30542002437886ef0dda332c62f80590bea33f47fb8ba3136e33fc68384a9038215b405c87350e6e1ce4384870d0e221dd43a5879f0eca1c645d8822d06360e541cf82c90cb22e325d8c27f0dda1bbc2fa8cfd1fee33fc254800d002207cc0c28461194e068c048887318162e2607588698092029238cc05909520a8405c87370e1a1e7c39a87090eea405416380110cb2119a160c1cf209e007c05982a100121bbc37687191fee2e8c1608ccb1a0e317c67f84af010a26dc02c81cf1746341c37881c110d202e481b8739073e1c441ca8765063608ca4dbc0e518f921a60e78ba31a0e15b40e0808500b221a405c80d901c62f5422190ba90d309fc04280590de21cdc39c870d0e221d2c3cf8765046608bc18d800d0022409c1ce818508c2031c0d18487012202ac60542c1839e1c645d1904f003e02cc1508009058219a4314895118ba21a46744951810601640fb90ab04f61d8c440c7b90edd21a600f800901661c640e782c10cd218a4254808305421bd437786ed038215b443489b705220984131888101721ce43888cd30eca42aa440c0e317b919a604181cf17461bb43778ff7209e31b46708d79038207dc257895120290b060418ba30dda1bbc7fb904f054209fc140828311020afc160866918da33846bc81c100b242ac25790429397420c3b246698dde1bb42548629139619a402c8bb110d119a6254862913961bcc37786ed0cd21c443b290ab18ba328c2b68261077a2aca334c7b10cd1272e0418c27198a33a4043804900b203ac05490ab090e12743b18d610e1a0f0c83d48819746413c15089cb095218a433287b10e221d944408ce91117016485548818dde1bb44458615110242b45c1488b8dde1bb44458b89215b42ac5d8c56d18b9272e04186ed0dde3fdc1508ce100b242ac3b287110e72272a5d1c4bf2075272e37686ef1fee413c63682a1096640ec6bc84af038202e44a8c0e519291c6600486bf0d6e182c4a8871912c71bb4860827317611c6685b89510106002485681cf209e007c05982a10e3231740fb90ab0ec61c343b7827b0c52412463647198dea25444e58291040e) (ReplayFast.packedGroup 6 0x449488c881914560b6433d8a63193e196432e89cb939608ca515c6f1145626041398c7ca24b20dc82781cb0d861adc11483492241448e41b904f03961b0c35b82290692073402a86ef215a32246aa80e102ae01b439187b32232293a890c6ef149d44663ab87450366031402a86ef0de2055c09f814301e616240cf81a303d5445e39d91158f661e125fdc1b3018a015437786f102ae04fc0f480f3223120de88b81772026072c82780550de630c462380e105522fec1dd9115074220dc8278c310396311c1d081cd18aa44740d986f1206e30ec1398a6e97f7413c0e68c55223a072c62382a9186203840bb90130366034c06880c500aa1bbc37686f1223e02e439a87b70e52429c5fd803501fa067c0d18095090e12046278c3b0c52436c62b5051a0a21cd288fc0831875447637786ed094e12ac6278ff71899445e0e58055064642b464480e102ae01b438e871f0f6e1ee439a872b222e446e1518cf4a233068c0cf51178396322407081cd1aaa06cc06980c500aa1bbc37890a701fa305c0cf807f034602e425384ab1106353288acd13064630fa84fc6f10562427a889d0870e9944467f78a6aa21f341c886c0fb2211441e8838c72a2170354274510980be07440a6510786c6342a3c6c7b50f192dc607d8b708f371e1c3cd51058dda128c2f68ced22070acc86d50c5a18a02e2880c737017143fe0708c7aa1fb33bc1b18d12a0831bc48204c13834606944348c1299331c240f44c519932314287cc05501b643e287dc0e101b6320463b8869180143e6049806f21ef199439650f581ea04fa879c36304f143c627985890ae543be37881cb21db0ac41cc50eb810609e2398c73d0e6202e425384ab11063252874c05501c206dc0f4813f21cf421c3aa50e581fa407a871c5230b6d1dce3b987ad0e6121a604380e9051221a2870c77300261eb438b50df8f661cea64ccc99186205745e14c9982b605645e44c5198a232640ab8bf0a1b71a4433d50d38de20eb41ca50cf88821392861c73d017142ee8278c62a09b0bbc1865013a02642ec82690cf209e430c6898c4700ae32240db90d301a2034c0e68d5519ea039437680830536436c6ac867b0cfe1a042f4866912a212ac66b86091a91436e25790daa1a7434c37786f121bb03f40d050db8536020c07280b90e6e34ac3dc876f04aa09ec0fb8cd6a1b312dc83f50d784aa34aa866cd2b04d62f82864c2471a55430e82786f3218643241dd90d4a1931b0c35b86f506920d0c12382912191430e36186b70dea43247f78349219a0d0a7f7c39f21863f5a3b6c76d1fde0b1286ac6ed0de243521b5c2ef06d5433e82690bb0de60eec86750d5a18629aa869c6f50dda021c1498800a19f433c62c50d180b240f462f50cfa17631848268c670dda0e84564504da176413460d8c60a19b091c148504da1321b0c35b904f216e072c2f9904d068942ee80990baa1830eb463150bba176426436186b70dda1bc44e782d5072a0e640e7826704a20d1285dcfd70d861adc8608c6721920b5486182672175432e1338340a1931bb44e750c38dda430c1bc8ac8a1871bb453050c184ce413c37690c105aa273a860c6ed15921b0c35b83431fae1bb4695837914c1404e8098fd6a17f073c1a250bd9a56091c1268cb30502344a330c6611a9942de3789099213f072c1ce5013a0260ddc85b836b05e6317c827909ea17709441a050b7a16e42ec1308c62a177316c1408c6104ce318a85bc3770dda42dc1bc8ac921761bcc13383baa1771bcc1dc50b7a09e0ddc84fc6c30d6e1bb4530834304aa0d22809c6af0d861adc376836905e60bbc5308a21069a0c648099027209e0d0a809c6c30d6e1bc46339099213e0e640e7834520260914004504f8392413a853c0890dde1bc485350ad81121bbc3788035182e429e07e81af033d427e3768c63069e0d544ea50998572420e15880b2a0bb1bb415c84b7179940e662f862918d9408e27886aa9f9f3f3c5e24c1b98360af437986f12072306c82e82bd01660ae436186b70de61bc41a281cf204541fe3768bcca0f712dc06b507585360a74665505d857a413605986f3077a404a81ac0571a0e33f484c81c520e9404e37883950482404a190c4ab094e0c82816c6f1039e0cc41ce492181ce2482813c0fd20b9359e05f80c52059306e5d882b90dda17cc0698bcd8cfe185433d45f38de217ca5b8c05f039e2dc25d8c2bd01652dc6198814a9587359c61681b518611c663db876c8e1b1c3438c8c0a92c7055c03649038dde1bb467f8ff719f9220e37786ed0902198424387b1806a0252388c7b50ec91c361438283194d1c263aa86658f6a1c822f8c083199517b637786ed095212b4190cce11fee337a160c057017242140a240b3864200242f88ce1003e02cc160909f1996020c37686ef1fee337c2568c39054217b463d43218582002484f8261064117ce1cc834f07390c8602c83210be20b0400f80b305421bbc376826b0be63fdc6278cbf17da07cc07180370cca1c3416386590e111c3602c87790e221c843864665850233fa2f9c26b0be2007c05982a10be632fc65d87b1095a17d45e68cbb00b21bbc8248fc7180a096c85e45f3803e02cc16085f10cca0164150800903e617cc5f6836501c600dc384c22f0ec21c2438e870d80da055c64a45f383e6007c05982c10be2))) (q (q (ReplayFast.packedGroup 6 0x69460b8047197712740534a8981a6032c377859b0b62354428c8cbb1a91182609f86f106360e541918c6701ea04e40ea815701c206cc06980cb00aa1bbc0d1860903d61d543da87210e862a240a0842f0b3616c46a88519086e35246a28cbb878e1092304c13f0de20c6c1ca813903aa1bbc3044a8982ae038402a80748e9b1bbc3a587b90ea607ac304c5a70b350dee1cf86f104520c6c1ca815701c204fc0d9805518ba335c04080f506f2334c462837b0346060c08e81730e9a1d2c53c8ce50f6a1ee43a18753028214940f5437b827e317405f80c50de224c40d281e1180e2a240238173014e339424e84cf19b610dc538422982ae038409f81b300aa08a41268c5d010243d43a087450f6e1ecc38e873b06f602e43048ca3100f00dc036460981c201540368035180e21a483a8cce86f70c8467481d319ae0e848828cce84df055c070829d145508a6114824d80aa055c0d9824d21ea1d043db871d0e8a1ecc3b3815701c206cc06980d100aa1bb4515806d05460aac00282310bd219fc685424d82ae038409f81b314560a8c62f4229827e06c40d1815701c204e40d9805518ba020407a90f50e8a1d0c3d987b50e761d340c18185045241246704229810206cc36186b70ada33a40e9834919ae3fbc1bd845f017104fe0e68229027e32ec674413f849a09bc4b1813e84df020c03f8085181607f68248cfe827f07f488c81cb0366015409f8cf518fa03840ab860901721ce413787b50006426a304c0d301a21bb4156829f1a16107e86d8cee84df446463e815701c2182209fd119039606cc06280550dde1bc420f813f02ae32146448819054a00d407e80b9033e1cd40d187b70e52024c1419066827f107c0fe9119039606cc02a826f000642b409f82a5211109be20f81fd223206cc06280550dde1bc4137819f01e6201a20fc06501c242e406d841f190109be032826f212a072c137879103662fee02a90328f230a9414d8d1284df072c0d980d301a20154376826f083e182405c82a5054e436c6ac460980aa414220fc1772026034c06886ed01c230048248cc9192909be0d18177202606cc02a80db083e09bc819441f81b609340fe9119039606cc06980cb00aa024c87c872d0e5610bc3da87b90e861cdc0a180b90a3e0a941538d491ab21824215424d83fa44640e681cb036601546aa8c9d1a0e038404182a5083e02e439a87390f6e1ed43a8874317f60e8469e824d1a45107e0e68d070106446464e815701a6034406286ef0dda1bc487f8d791fee12146b6802d079212b40cf8d611b0a068c01c8433209219ec613869121f20a0c69141fda23208a40e681cb0366034c06880cb018a015437786ed063607f46748d55193a03840ab8d071a7a020c1528247198a00dc0fa907700da1c743db87910e0e43fc6bc8ff7090a35b401783bf0792090c0098d610bd204f4219841ea1ff034c06886ed094a12a46b68d85197f182433f41fd845207f465dcccb045232ec190911918f6055c0e58cd721fe06cc02a8083054a40ca65dc035214e301a190c6ef0dda0c820fec1fd12c712bc41b902a83fb44640e5805503fa1e443db871d197600dc65f8963191132fe65d803703fa1e443db871d2232015465f8c7d12c703844b15123855a342a65fc1fd0f2a1ed439c81b300aa019404182a5197e02e407090b920cf09346404cc98c52436c64f4cbb83fa1e543da8739039606cc02a8cc9048e419c6598c7701060a9465d4cc983fa1e543da8739039606cc679824b010632cc65fc055054a321465dc0e10171096e1d082c883fb44640fe8cc90496034c062805500ca1bbc3768cbf1fee121465d83bf0792147c12d841aa0cf33cc1238ca69993446402a81cb063607f48338cc920e1419e06980d10196031437786ed1a9a3fdc2428d49005e0efc28f906704853326041911903660a9483b8255190907f688c81772026072c0d9808503fa18a467a8c7d055a33cc1239077194d07f618d911900aa448c0fe85e902f233243048cbb048e34c2664ccc9048e35020fec0d301a2032c37682430cfe07f46645123810a44640e581b301a6034437691250cfe021402a85e902f218246a48c91224633f2892cd59193e342c891c2a520ed44661148177202607340e5904f0366015461c8c31188e3154070911d1876020c15280b90e721ed43ca91190636448c6278629106e315a891c0d301a2032c06280550dde1bb47fb8485189a00bc1df83c9048631242f4911f8866107288cd04f039a315488e81cb188e08a461c8c3b054a30c407081b300aa020c05c873b0f661e141c183a11886093461f483781a6034437687318c0619fa114c1cd0396413c0d98055106e08a46188c4718aa0384154911d223e02e439c87b50eca40f461d422980ca08a4398909581c242e46404731906e07340d980d3018a015437786f122460aa45158157193a429c07e8c01033e01fc0d18a630ed21eb43984a63a07a31f2515c05514c61eb43b4822d001a00144034229906e07340d9805522460aa45158229193a055c53187ad0ed240f46834a6380aa1c943a390949457038406d8819a14e3002114d123055220dc0d980d301a2015437682290f661cec3b3822d0466002c2f480b90cfe1976257902a8453448c1548837209e072c36186b704520d240bb90130366034c06880550dda) (ReplayFast.packedGroup 6 0x322464e8c9f1802412463e8139992a0d8c314856d15050006000813918750c7e821822e827300040338c55223a30e409c813f185a02040d980d301a2015437682a3063e315c33f867b0bd208bc3b487ad0e7a02e40718691187d0c7e0008c390546019c62a911d027e30b437786ed063e313c1c1c56d064318a45c6431f827e30b404081b301a6031402a86ef0dda3fdc2428c4d077e0f242fa8c49086610743ca87b50e7202e40708c30849b1bb486d4067800207440e98c471862019c62183a104ce30fa033c00103a230e409c813f185a02040e98c47055230c407081b301a6034402a86ef0dda019c11785e90cfe315c2fa8c4d1fee313c25480b90e6e1ee43b78c3b06c618a413e413983ee30ea033c1d1000204fc6168c3903a6311c15481b30eca1ed43c18c3b06c60e02000c001049a0c840338377027204fc0ea8323063e0e0a32fd11701710e0e154813f036643443b287b50f060e0a033c067000232222f8c0d30dda034486d44258c5233d21d1c2ab00aa038c05c87350e721edc3da87750eca0b24117865920d1019e00085f1193a0c84126813f18b2019c21280d301a201543768c85075a320407183a3193e19fc33d85e90d020b243bc87b50eca42ac63e43a38cae02ca190c001027e0c842f883a318b117c60e98c88874700041908c9d073e0934033911b1aa201542f8822f0ed21eb43cc865f1a9a129c1d1465f81a6031437786ed1fee12146a483bf0a3e12ac21045f181a6034406586ed0bd219fc6ac85f5214235221d1c0810366015439e80b901c60e8a033c24d00021bc41ca831b00ce10961518c7c80cf015407a85f1192a15b42538081027206cc06980cb00ca298c3b487ad0e7a1c5c3a3874f017243d40a281852172019c628851f0346324487d843f03e610941df80128be306cc37786ed1fee324428f814518fa1d14151902120790c861268001027204fc1bb8c5903aa0c7e19182a9027206cc02a8065063e314487a87450f661d9c531431f8dde2a22126c00118f508a637786f122420de454240758dde2ad2000c229063e000403a824d0636434c669424d80ea08a418f800103a633a419085f1027e31740ab80e10366034c06880550dda43d43a287b30e7602e466582a721b633b203ac31f20ba02ca000c1d302ae038402a8807049a1d543ab87b50f661c843a187650e761dec036815703660154001814102ae038406980cb00aa01d4217800119de348c15190ab0a3e17a42158d1a800300d40028001006603840d980d301a20154376829d13b60b2405c822f03461a0432f867b20b10936403815701c206cc02a81e9034609343a087450f6e1ecc38e87750e761d9c03680330002001401a80391182276e0d980d3017e034406286ed053a0b1416480b9045e09fc340865f014a19ec61548c1817e03146078cbb1a2d09360d980e102ae07a40d181ef18261bcc378824d06360e5440383bd03a604fc05f80c500aa31bc07a81a513b605043bc88c10f6a309c66287210092029c0368039093a3582637cc5b18e216a44608c6f028203cc026831702e604b2609c6f30de2093418d8395100e0ef40ab80e1027e06cc02a86090e3a1c843db87b50e821d543bc81ef03d2276c630829d058a0a0462f49db8346074c0d980f5034a05044608d23184e0a74162827f1acd23063778589202a23d2403c24d0636074c0ab80e1027e06cc06980cb00aa434c6318d3d010203d44038caf006e07cc304871d0f6e1c1c3a0801302820efc28f85171a6234e421f8424900f04fc631808102ae03840d980d3018a01546098cf303d2417c151875701721ecc25384ab0e5e220c69a460980aa201a18fc22902ae038409f81b300aa0c7c304826f1182319c68980f521ea43a43a081a3034a1edc3d88c170e3a01bc4348037196523060d9831f0c12055c07082a91455182618f813f0452055c0d9805518ba335c87a87430f6a1e0c66582a506f70d8c1bf431f827204fc0ea822902ae03840d980550de20dec62e8cd7010203d418f8cd31fde301c66481a31ace09fc66582a506c6276c30488691182328c0b9803703ea339413c87710ede1ed43dc87210e861d4c03781410a5a07ba4edc13f18ba335c665836319a61bcc37a86f107760a4418b830d13b5332609f8c5d02ae03840d98cc89fdf04fc62e815701c206cc0d28cc988261d361b18cca8c1302040d980d301a21bb44348ccb19460a941b181f51ace09fc16e82790cf61dbc67687b90bda4402209c0f501021d340c1437b827e055c07081b301a6032c02a86f30646319c6958d51010203d41bd81a30c1207a41dd87550eae1ed43d98cf50e1e1c843a1873b0546050405c8cc900de004c2178413077e10946a44cc9806e0964659437b86463322114c6f1073e08a418d839506f60c8c3048cc99aa21ec409f8c6701ea020409c81d502ae038406980c500aa1bbc3768fef00de1c743db870700260efc242859b1a9a169c6644fef817e031401980350072305c65d8d44999304fc633808101c206cc02a806f0e3a1c843db87b50e0e1d5400981eb078633246a24d5183ee33d23d8c139027e0754377842f0f62351421b8d51151316c42cd47b1827e319c07a8081027207540ab80e10366034c05f8055151205043a087b70e521d4466481eb0b4e138c243849d0f62305a664c0bf018a)) (q (ReplayFast.packedGroup 6 0x5f40bf808100aa1bbc37684ab191a12dc82e81391a9a036c01a808b0902121424383bf012a1cb439587b50f721c3c39b801304ea02e220fcd4d0572107a646c05f00021bbc37684b719fe33d40458481057219ec609c4d901ad107e8168d34827f0d8c09f8c48848f17a418f413f86c612ac2b6808100aa1bbc37684b719fe31f4058808b0902038401a8487218e0a6414f841e80031bb406880d3027e091c07180db000231845fe904921b6304a63bc607085529ce376867b0e8a1a4468d496386c62a1238bc6ef1876341c22dc51f16bd07f68248c268273355460b856d12c502c66838c0b0ada07f2000c24701c603840008c810162414c64240b1848e038406d8c012092325463e8717193e18a437786ed0de23224058836307862a0c646845b093a29ca058c24701c2036c6009049192a000463e8717193e18a40718c81016204fc8318c8902720d8c64e81d1186203d4653824518ed329e02a803703ea438413e473f8e7e02e2637c3630dda1bc43148a9498b731542b68c4e988f2b2c6234c518dde1bb46a48d551fee15b46a64c49920615b46834c4799ea0a9c6ac4c4381721cd43db871d00e1307e2438480848f00041288246982704fc602d013207231ca233c62908cd254e377856d12a52b2e152912293071cd43db871d00aa246e01c843300e120de8298d3c8e8b1bb465f4247848e000412a8d0e848f000441b824688270d8c5374247827e00042098009191231f462c83630826000437a86f1190a091c63b829105022622330cff71af1104e00080d301a21bb4209867b001219841d090d68cc3104c00080d30dda034433d80090de60eec33087450e9e04fc83181b300aa1bbc37a86f11306246c6398d0b220e220c5348a6b052640dc22f90491af9246e09f90630366015448d4983827e418c0d980551ab2246e81b86ed0cb62b223a2c2bf20d20afc3788a6f000209cc83846618de6000406986ed01a2104c33d8009077619843a28aca9183055c8744745874242f467a46618002034c37680d1082619ec004874f0de60eec09f86f515960e843308c67011a06940d882931235198606983a11ab21d1425484ad0cc11d1609f906303660154334441380021bcc37a87450e2e00241dd874f0826092c14847b182ae43d2390d0a91ae212946be4413882605540ab87210f62304c14088c08f63443c61d47219aaa074462344138d0204fc00090630e42260c20981d1011a00d40d88c050506304c6338c470f62069487c4c1387422642602c13f011a06c462f8cf5034a0e8449b472180aa00dc03687210f6a1de4163825b050233d2209c001027e06cc05f898303a2304c61a8cb318b6301483c8ca706c6104a609c24b00012a2639a80b89183000446081d1130733141238d3c92c741246a648c182ae30d41238c4291070e841b189828e8b00044b18681027e000483181b300aa1c5c004874f01721d1439a87b70eea096c864474f8f220a7c67a4745817219a439a87b70eea096c67a828119651c5e41b800087071bbc37684a70956425a000c0d30dda03445e6800080cf1bbc37684a7095635347fb8d48800300040e780670307060c15582ad19ad060e67682a91ab1019e38b8001039e019c1c18ced193e35646c28d0b027e31cc04081b300aa40ac05c87370f721dbc3a580d3017e031437786ed06c607dc13c827f2052060c0c380030ada35f42408487218e0e8e8248c2a87071c5c00081cf00ce04fc37786ed070633a46aa8c711a0e0d8c1d184a9095a42746bc43a39a0e07dc09f8c71010206cc06980c500aa1bbc37680b90e6e1ce43dc87b50ede1e5413e86291af23fdc2428d6d077e0f242fa911f1ac10e0e38b8001039e06cc02a86ef0de612bc3a783bb0706220c04080b90e721ed43ca8745074631ec66b8ce11182333a4edc3a115690e8e1d186f3039e0eec3778d5119de31f467f88c1874215b455a43a3895e06cc02a808101721ce43da87650de6073c1dd822d063633d446083a3192a15b411448c187460e8446082288747020425786ef156a0e8c460c56d1a39220e09f8c5e87071bcc00081cf0e9e0eec257813f0366020c1c18c5d18ce316463081f707420e8a3a7c4af0e2e04fc0d980d3018a015437786ed0e9e404c8318c5f207202e43148ff7090a1ce42b78c6b077e0f243da8c690f2a447a3a7c38318fa12bc38b81b300aa020405c87390f6a1e541c187450e761ecc3d5874f110615b467f48838366034c05f85930b4e16a467e8d03087e201e34d84e88e9f12bc38b81b300aa020405c87390f6a1e541c187450e761ecc3d587370f721e7c00081cf0dde1afc35b86f1081e182c3a78cd719c215b41e28467150a16545c385bf06c2147428d86aa8e9f17d43778cff0ada2e1a3a2c0d3018a015437786ed08b212141df83c919f2332c3a08902870712bc38b81b300aa020405c873b0f661e1439c87b50eca1e5439a87b70e5200040e780d3018a1bbc37683831fee12042428487077e0f248248745100e1d3c60f81a51105201e0408cdb180e00e40d280948e9f01543a3c5f521551d1602a8c7b192232343a0c5f5223d0e0e0d986ef0dda1d041c18d4c8e831bbc37686f106c62a141c28a950ada15ac3138ce1064b0c9418e86aa82731bbc37686f10272322238bc001039e019c09f86ef0dda1bc407080db18b2) (q (ReplayFast.packedGroup 6 0x7f614f82a9199d04fe26185a482731bbc376813f02720e047fb8d6d0e8207f43958d55074618966c28625054e12b4040805503ee17d418f472b83fa02040df83630e5507f606d81fc8e57361415386ed0dde3fdc6b684ad0116015405c87350f6e1ca43958d23209212c43138c268e571bb43778ff70e5636146b684ad054e015405c87350f6e1c7439c87b50f2a1d941288d85054e35b4256800100aa1afc35b86f119d2182c0fb85f5046a208420e831b0646001c62a806f02aa05423a0c1391a0d1cae37686ef1fee35b42198fc71ac1107e2fa8a8e870304e46bc8381083e3552312cce9106e002220fc13f027202cc00086f1056232341cc43a3836a32721c0c13f027236146378d06864b189435541818dbe1aaa09cc13f0002060419283a30702107c06d8139056a15ac004441f864a04fc0c083a307021e0c153808b0cba070404080550dde1bb405c87350f6e1ca420f80091a261cac09c46278506189a20fc18107460004157856a87030704040836307020abc82486f10dea0a4c4c4824b04aa1c34687438180c2022c000838101b2422a1c0c2a500c21bb43778ff70116197400080550dea1bc405c873b0f661e14128838120923f1c258841f0526120406b8a991312134c15f8d1714e210cc68d472b850612c4313cc1f04f90e8e1928181027e0e8c395874101b604e415886268e8304fc0c0832507461cac04586ef0dda035424283c9077e0a6432e81c10102015405c87390f6a1e54841813f0f0601546288cd70e823512395c6ef0dda3fdc1bb836305761adc35f860b0dda1bc41b28a91152a19641688a988747060400083a30ad6189a1d1c325027e0e8c37686ef03023fdc39588270cba02040e08783054e015405c87390f6a1d943a380b319ad209e0598d488e570604000856b81161bbc376872a874704fc35b86ed0dde06047fb86bf0c160c940e0808100021bc41b183a315222a5432c8a99083f12c420f43a38ad6036c1d1456b99da07dc15286ed0dde3fdc045865d00aa02e439a87370f6e1ee438e876f04f20d94693856b05060f24615849909051cae25880f10e5612121b2c2671a810c9600086f106ca0c946248cf5056a0e741cc831b06720e7c61d8c7d01ea147c460817d15011e0e00f8d58864b0d9437686ef03023fdc09f865d0382020402a8d0b199633d41558827064a42d43c14827827e342c66582ab0302022c37786ed01aa12141e488828f071d0c00086f1073a0c6c81a8c3b205a33ca313d049194d15ae02a8d71123635921b2c181027e19740e0808100aa1bbc1928c49159602e47e3898319f10c9606d80b085cf12c4242427d806a025a0c0c56d0302316c2b68cff03020a6409f865d0382020402a836305ce0abc68e80e301721cec3d9878504f90b9e09f856d1afa33fc0c082990cba07040408055197e15b467086ed0de20d8c54a86270ad6070439d87b30f0a0c941c2427d996e0e020c0c13f0ada35f42b5865d0382020400080550de233fc153818105ce35341ce831b06ca02e439b87390e761ee43da87b30ede1d0c3b287850f0609f2173ccff0de20d8c414882701ae03c41734181827e15b46be8cff054e19740e0808100aa060465fc0b906cb038464a4181827e15b46be8cff054e070400080550de21ce43da87430eca0d946a6839d063606043c18ce086cb1cec3d987851afa0a9c0e0836307020d9468e8cb7874232521b2c4b304a235f435f86b70de20d9262dd0991a990d96305836515211e0e19c8c5b0f62325213ec2a700021bc4670827d1a9a0e7418d818084fb33840fb82a7038202041b1827d070a189c192418180aa40f209fc0810002015437786ed027e1e0c65b808b1fee12f42428d6d1a0e0f246b080390866412461380db03020a6415982b71a4633a414181f704f201c465dc6650ee1060604584bd0dde1bb42428023030219ea65bc783027e02046bc90d905320acc15b82b91a4633a46aa8d0701c607dc0df8cb708be3f5a65bc4b700aa1bb4657831e99670b247f8903c991b0eb469e478381021bbc37681c10ada436406380d505320acc15b82b90f0633d46288d4d1a261204249848501c60efc6468caf8bd2304e34686748f07436415b82b305320354063856d038204fc04086ef0dda304c7fb84812092124c24283bf1106329c34680550dda19d42f48c8d19be1e0c68d4c8d80aa12ac85a8c8c994f038c06d8c0e991b01543ca8765083a10cc8558cda910715b40e0808100aa02c44818cf901b600d4255888298270adc159829901aa015467f8d1d19c21a343c1c1f70dda1bc433a85e9045e1d943da8a990ee21e0c13c82bf0701220e2198c42883f1bbc376808b090a008c0c042e79a3a33fc1bb86f30dea1bc40758c950776308414982758506220a0c0c6ef0dda022c609848082ff01bc0aa814c827f05f40c08275027e05fc15c82e71aa905fe62a80010de20b9c6aa839d07320c6c1cf88c1193904fe0be817f0102015409f841f05320acc15c813919ea019c68980db006a0a0c86280928e57008c06b441f883e12f483f441f827e15b413a818102fa00043788c5b1a9a0ae41ce839906360e7c4608c9484eb09d41738d55057240b469e42e786c6341a13ac6f100be04fc13a8c51057200041cc902d0ada1bb420f808b097a035c33d82e7196d09d609f856d0302) (ReplayFast.packedGroup 6 0x4e404080550dde1bb440f874f01721cdc3dc874b0ede1e7c1cb82c9064a0c843c18d491fee3534212862908ce11940078011090e061413d81a304fe0a0c60b80eb01550c961648397103e020402a8743049a1d3c05c87370f721e7c39a87b70e5204e437786ed064a1e0c3a68d4d011641242588627182d0c961d182c9859204e467983250c4a33f4030844118ed0c9619282c919ea093409c80010de6146c11483bb00e9146e37783350b4a1c5a192ccf5072e342c40f808100aa1d0c126874f01721cec3d987ab0e6e1ee43cf81390dde1bb437884b509621cac67f85950a3a146c542832517190e5e16482b70dda12dc39842c9903e04e404080550dde1bb4164818301721cdc39c87b90f6a1e7c3b283970e420e8c6a48cd70f063fdc6a690ab08ce17a41e1859f1a891c8667a8743049a04e437786f30776276c63e4397903e020402a82c9030602e439c87b50eca0e5c390836319ae1d1c3c1472182721c821cbcccb02720b2435b86bf081e182c3778c1f1a150b2640f824d01021bb425b82c90f220e8c66b81f7048e304a164ccf5103e1ec425b8743053e240c66582c9085e1a34040805501721cdc3dc879f096e04e4376867b0cea030412384e500220e5a40fc1bf036a32223d8c7b1049a1e443a181390102015437786f101721cdc3dc874b0ede219c66b8363103e06240c3800d034609e413f82830502301c5c48ca290cf1ce43da8765096e015437687e3995e42aa3d8c7430272020402a86ef0dda12dc5408cf5037e02e41648737085e10cc3dc8cf90e961e7c3468fc7159619ec67f80c108c2121c2724743849a1d0c059905d0e87093409c87428593020402a80b90e721ed43b287370f721d2c39a87b70eea1c7409c86ed199633d465b80710bd2000c0028675031208b4340837905911d0e37786f121fa2a1222dc3211a250d8683a82a3199d09de2df862e849b04e400086ef04ee0184157824d0946219a126c277055e00045388277055e018415e813902ee000437786ed0de209344b18399073a0e7c18d833906c229cc00f845b01e215ac06b808710da06c431487e3192a0694610445b800231f461d80f102ae03d406b90e9010e06946054361810201541b0845b054e02e439c87b50e8612cc3d84963849a09dc15780610272000431286ef10cf03c4433462586c20c842598d4888b712dc2598d7086c312cc67e424d82720004377824d12c620dc00f845b06c216943124963849a04e425b801f08b60d8425a862488b7093413b8001055e1bc41ce83390272020402a8c3b0ad60a9c62780b90e9a32fc39b43618dde116a126c277055e04e4040800100aa258c1268c4701721cdc3dc879f1892272c040805504ee0abc4b1824d188e0d824b1c08100aa258c25b8c470172314425a8d5498a31cdc3dc879f096e12d4395496384ee0abc09c80810002015425b8c4701721cdc3dc879f12c6312667a87830ad61d346a64963810201541b0c0b902721bbc37889630e761ecc3d58277055e04e400086ef0dda1bc468585950ad62a145c6851d0a3633fc192c361064929c60df8a7093971cdc3dc879f00021bbc2d2872b827202046c28d070e561d346bc486790e6035a3d8cc4d0f6232423a6c3c508cd18963128d068e431bbc3788a84874704e4190c6ef0de2258a13bc001064209dc25188370562007c32e84a90ad61c845d18d7884ef0c8437882b100020e641d6827702721bbc37683a30e9a03c42b5883701ae338400f886d0c52332a3a6c32102720e8c41b801f0de20ac40008399075a09dc37786ed0e9a34c47fb80f11a6a035c436862919e51d361d183210de20ac40008399075a09dc09c86ef0d7e1adc2078837003e182c2fa886701e2035a1d1c74d096a0e8a3a6c3210de20ac40008399075a1d342598d309043000415886f107320eb4642474d896e0c8400f86f1056200041cc83ad19a6000419082b10de20e7418d808100aa0aac2fa89cb01710e8e0e083a28cc30a8c81e43218cc204e437786ed0e9a20dc3c188211a923fdc1908d4c884b1bbc376842510d920863c18cd7100f1bbc35f86b7081e31223a6c66119ae04e437786bf0d6e12cc25b8c511a91198609c80010dde1d3425185a50dde1bb4403865d1b0a12b4254866118b5201e25188368e9b208409c86ef0de2201c3a68a84900f06fc040805519be20dc0c180b90e761ecc3d581390dde1bc466d89631a0e06fc09c85950b26169c0788ce5085e201a672c1390dde2bbc21f8d030a5e2e424a9c1a512a5336e09c86ef0d7e1adc3058cdb18b5337e25b818319be12cc6464cdf837e020402a80b90e761ecc3d581390dde1afc35b840f0c16337c6748595170e145420b8ce508a22bba66fc1390dde336e60f81390dde1bc44b18d0a99931e4c65fc7b90f3d12060458480996f015405c87350f6e1c740388005063d329e16f80d686430c8467a4c8d8272316e37786f1150a0d8c67e4c518f0631263058c1f8bea2e1a565c1bf0272020400783c503120d8c67f4a998f062a5615c8001207d2a3e05c908502812a063768299179929c60bb86f1036a2b0c64483390739289e37786ed1313022c24249838646246e3148a268e8b0adc3a24883874229aa41bc6ed2205209e3768826848f01541234827856e1cc209cc139104300043778741896a16921c0c3231455))))) (q (q (q (ReplayFast.packedGroup 6 0x437686f117f22f545e4862906c6220a033c06701a61bb40688bcc80cf02bc033813884bf0174852413999fe0d8c68e86f3077632541d086f114dd019e25b80af03fa06fc04080010dde1bcc37686f10776019c5e88ccb199e31ec02e80ef06c60e84072881d14d629a422e845f0ada299c05c8ce90e6a16843db85a7099e1d440f681ef034a0554603804700f9019e25b86ef0b4a019a058c73b0171019e02c86f3015e0eec0fe81bf01021bb4378822904ea02c41b183a3027215b464e83a101ca29ac22f80b90e6e1ee43a5876f00ce0a04662825f1a790e8e1738d228163023437983bb19de31f4058842484eb1bd4378829303620e8c1b1841f08ca15b464e8275184d119637786f114d226141d082831801107e37786f11902303c69181a50ada24b21d1c6ef19de302c63e8d07034a0e842b689328453000437786f117aa2f645e48fcf06c608a2173c56d027309ac05ac6c30d6e1bcc1a083b700e902be05a80af0be23012057c0af027200045f682651a6904e636186b707460d241738138874702d40e88269064300047e7832117a90cbe4a98bbe85cf17c405a40af800202ba09cc26902710b461b1891a827300045ea8363027109e607884b301ad091e2798fc0834303c425a80d68313431404b413980021bb43788bd11786260c5fc40b5816a0b2409c8c0483070b3c06b413f85a2035a09cc26900021bbc35f86b70dda1bc45e88be117da2fe41b1862915063f3c5d1860b083e2fa205ac00117aa099467940af84d22f82033c279001a07dc0c48ce10ada33a2000c6f1000204e41238067056a0e7419c90e51585019e09c80010dde1bb43788067011602d40d0802d090a035425d8399073a0e7c18d80ae816b0b9c033c067030604e4059813900021bbc37882b907320e741cf831b027e02be37786f1011200040d080f3205e068c8278247015e23040e28c9c815f30c40dd8c5480cf060c0338c5d18c2019c12380af016a04e400086ed0de2119c62f82b907320e741cf831b07461a04126c4b70cf5091e312800102720934312824705cf060c09c806718ba318414e84650165091e3128139048e0004126c6f1056a0e74197806718c5091e09c86c30d6e091c173904f049a0d86877909f075a0d12173c0e100ce3162123c13900021bbc36186b70de2091c14c8399073a0e7c18d82e70112413c81781a1068a068c07983ad06c215aa173c6f10272000414c839900ce317414e90c118c1091e312818302720ddc0338c6d18ba091c2548a98848f019c63680850272000402a86f101721ce42338c5f0f6a0ae43b285eb0739060e09c806700021b0c35b86f105620e641ce83ad21760d1209cc06702721894633417f8986209a09cc18300ce000437782470a3a018428d856902721bb43778ff70116019c00086f102fe0b9c635417f8dda1bbc04580010de205fc1738067000201543778c61185a418c63980e3095a02e439c87b50f2a12c451383bf079231a4219841b0a3e1694638417f80ce000402a904f18c2418c63980e3095a02e439a87b70e3a12c4513802d079231a401c843302fd15a625e88268a3b1bbc12380670002147409cd0650271147637686ef048e3fdc045806700021bc428e90dd18d514760c182470dda1bbc04580010de21474173c1a1005a0b9a28ec1fd08ca1164033805518e6318462e856f095a038c2588a27079231a42198cb72102002c11744658dda1bbc7fb80670002015425e8a27005a0f2480f8c6918c231ac62e8c5f007210cc07180710e3a1edc3b087e2848f091c2ca438388ca315a18ecd1d19de18a46934247896e209c0c184b70c4a07f403380010dde31b462e85a500ce317c0fb90130c56021463080e300aa1bbc37686f1027231c41c1831f0172091c39c86750f6a1a043b28669207a09cc36e831d150a15a4355451b8f221d3c677418380ce404c00086ef0dda1bc4164818318ce1e0c04481a1005a146c31482e71a99146e67a8183859200040c182af21ca14720c1c51b00ce000437786ed0de2060c2cf808b1fee1214635802d0341189637786f10112000486e41838a36000437785a50d6e0b2435f840f0c16060c28d80670002015437786ed0272167c22c808b090a00b41df83c9203e31a4639856f086612b420e88870f2a1ed439c80b901b641245fe459f8592165600090e508cd15ae61d88c118f914760339013000231cc2b590388a370354000856b0592032400086ef0de24374233c067180911963148c3a88b7418438e42c9896e20da09cc1c3038e31548278c7080cf019c07080e3190204e403380e1104104e603380e30272119422d825108ca000409c806701c6036c16480e101b21bbc3768467182e1e0c04390491a9a18a4435851b0966035c16783a91565146e66b87830dde1afc35b86ed0c1635242fa8b8288cf04e4190846580ce038c8518cf504a2019c66582c91a16000409c80d90dde1b0c35b8465100e316c031887301ae0b3c865807488cb04e416486ef0d7e1adc259860b183e3232164c4b7106e019c126c0e32145019e1268067059202ca1d1c05519650b2616480670dda128c15c8bcc84530e8453440678592128c00086ef0452019c2d28d5484530e8c3904075845201d2212c3a100e90e5e1a98340864b41cc69342c9849a0b2405982c9049a2a52164c743049a) (ReplayFast.packedGroup 6 0x1d2e332806c8e8f03ac24e80a88e8b0f1c205474381d6029239ec3af07291cee13d8cbb00d90b26141829b01061c1c00282c88e7312ac28a841a8e6f32ec0384735879a0f2c365458f80da20142c7473185720e6a395c2ed06151c86106863b0ee11c5e14e871381be00ec14387068e1f03ec0a64347888a10aa19fc33f0d7a0d1a385d0af08390b2614d82c88e0f01fc849418980fe062218fc059063d19a606e90c68cc3016c840465f836e41da32ec08321e5096e14f825a82f3129c0bc427980c609e2137c1b704dd09f603f827c8c7f0a8c4a8463d80023f3a038c05500e101b602a806c80e70154039406f80aa01ba116c0590459025e03f809684f7020c13d41858102061220ec05b0839024e03f809288c70214231441b80b6106a210c05b0841061e040818684630164118423580b208d2119c0590465051602b81448283015c0a0414380ae050a230c08508c1025603f80948bcf1ed42f3463b8f6a1d7231cc7b7151116563db85948c6f1edc3ce462b8f0e1e9a313c7870f1d18963d6875e85eb1ecc17a45f38f661e922f8c7b30ead167e3dc859e8bdb1ee43c545eb8f721d6a17ac77f05e9004e38980128bcf1c3c009459f8e16004a2cac7070025094e070805504a50dfe1b181bf054a0dfa2c9c0590cc1163e07a805720a9161684c85f288fb022c23e40ad810e02b2054c087015111fe045847e8907022c24145838dda18e2121c061048515fe377857e8b031bb431e457d8dde16022b7c6ef0b0515ae377857c884f018c213414b80be052a0a9c05f02a501f602e807c814f021c05340a5810e0292055c0870155053602f814c8ad31b342f345138d9e144a28ec6ed0c75146e376863e890b1bb431b43198da20c621bac6f106e90dbe378836e88cf02247da419b8112066a0ccc0890331067e044819e88cb1bbc2c2442980c610a2215c063085501d622c807488bf05945b8442d8da23f9a212c3cf1fc1107e0008bf4882700045f843ad80022fb21d1c00117d10e0e0008be486f700045ec436180022f42197c00117910c960008bc2864300045df431d80022f12173c00117c10b4615c907a85931db413d42af8c9e1bf213ac15d03d509960aa81fc84a7326403642498b9a00c20fec0fb029f017c0a7415180be05420b7c653052105a614f80e507420b1209cc58f0cbe0e1205cc063085902d6323829280eb019c36186b700ea413c1b0407584d208bc132807500ce1bc415883ad0732074c15e837700021bbc3768fcf074a2aca03ac265000204e2033c16f1a6a05bc695806702d205bc117808502ee1b0c35b904f0686404c37983b700ea117c05c82490a3602d428d8d0f190a070c02b80e5074241f481b40b5810a413c6188c3f04ea0e8405a40b980ce05bc0b4822f04c602e20bfc07f01be0a1c01d809282df019c0b4826b04a502e637983bb209e05fc36186b7069202140bb901303fa01d422f845d04ea070c0b78c8118f60c8c53187690f5a1cf405c80df103105be0e181fd209e05fc853816f055e0e843869036855f303c6558cef050a00ec0c44275a09e30c461f8c35037203941d09037050230ea129c0010de62f841dd8252816b1bb402d882f189a02d41c1425380022f645e483a100022f545ec86f5214e2efc1498283132108be0008bdc82d3019c1348168845303f4018417f80ae016461c416982ee404c0008bed02730b245fc862917a9019e000806702722f141298c62827304e486b806682731bcc09c83bb0de205a468e8c9519fe0e84209416f81ca0374607416980ce04e437983bb04ae00045ec822902fe09d209cc067000205bc033800102d204e4033824f00022fe46378bd48273019c15786ed0272130c86d413980ce000409c816f849e2f820b4c24f17d904e6033824f064102d6260874480cf019c631800104d62f12057c0451f91019e03380012199019e03380af03fa1b0c35b86f3077604e405a8ce11a3a325402c83a101ca08bc6bc81d106920b9c62740b5827202bc03380b503a21b0c35b83490de60eec0fe86ed0de205a40b78c7b18fa327c618832305a105be03a81bf01020e8407290d508be0e0c02b80b90e761ecc3c2816f0c52332c173c323145905be0df8ced1a160c8c1bd41698dda1bc418e90fd222102d637980af0776019c00080b517b2333c64083251a4601640b44139815e05bc09c422f80022fb402e8c95037e020437786f10cba02e455a8a6f0e6a05f43db89370ea2010c0d881ed03d2039c2d481551fbe35d20b7c0af00ce1bbc1178741016b1bcc05783bb00ce1bbc05a816f05ce0e841978ced0bda33a42b6882d02d10b9e1738c9c865f039c02086f307760cbc0df808101ca01640fe84a901721cd43db87750ea21bcc1dd8169074201741d1844300fa05540f7825b0b4e1a047e243a38d7e1adc3058d6d0bea2b12197cd850ada10920b7c0010dde2f247e789da816b1bcc1dd81b1065e02d41d08833074502d60d8832f0de60eec36186b7193a15b405a80750692010c0b780fb069a04b21d1c3a1083e12a40b483a3184d107e3778d85185615b40d28932865f00045e4832f17e908be37983bb00021bbc5ec8ccf19020c9402c81690e82348a0f1c059045d05a60fe81bf01021bbc36186b70ada02d403a8ab5069205a447a81e703c6164c05c90df0f550e8e0d2893684eb)) (q (ReplayFast.packedGroup 6 0x13a26bec70119b535866b085aa9af300d48194d759d1a055c7664d719d22055c7694d6d8a8a1baa3eac6eb0fa9359630d84089ac31514296885c9ab315ec2d04d558c42099c13085e91bde373c6a8c1f31a0d35361e284609a9313c42824d458412176a542c023002a192c2f08408800b00440028a849a830f942854d35804600542f0840a9a63055c7724a73878229ca695ce751baa055c75b4d2780c6017c02e8e1f1b62146470c4d23819e032c2d14d1d9bfe05646d34d1b80ba36f268bc1571da9344e05e80cf0f1613a2687c06300be01747478dfb02ae3b3a685c651044a2f665ec83189a0f0a7418f46618cc2078a681c2ff06e933fe1e08431083525564a4852f12a933f60f984c18556078a020c04101ce01f2213c4c1084d33e615080df216533d62bc901c828b06f407a814499e7015c0e290c299df0f5c3654ced8af63f4a11ac2a3046933a6201804d0ad133961a783b899c3008c00a84db09aa102266fc0910359336e37886fc99af0f94667c5bb0ba9332e3508506998b0f8c2ea4cbb8bae1a7c373401f8dda007c15c8676996f06c402380a8996711cc2504caf8b72175264fc6590b7e18b243dc65301460a4a402c08b100921ce6ee8f1508663c5a429cf0b1e3218a478f4817840e175a409c8130f8920560438651044a0a52409c08705aa204610c828e8f8b20a43e28894901f1b742df86aa8fef022c044857c8fbf21cc2c4887a8fbb1a3427447c59072327c3e287dd18f6329c3ef88150fee203c408880d8dae2b2a3fbc7030d9e3234409817d010e02247578e3104e6024440b874f10191fd604587ab010e00a400b8645195d1fbe1f385d48fcf192437e47dd810e02240d887e70fba1fbc4078c8d102605f487888108fdf1f743f78fb30a5e21223f7cc8d0db21fbc0be87f48fdf323436c87ef0feb1ba442947efa1e221923f6c5810a36190433e47dd8a763ecc29d86e50dae20423e2c7ed0f8a32cc3f847c58fda20e463b87ef191a1fdc04487c518f61f740be8cb71cbd1fbe36c86e50a461fd40ba853300f61fba65bc13b0fe932ce36c86e50a521fd2657c4a1099e102a655c5530a25329e36c86e699470bb4186483998f620e264fc0c7018a022c1ce8066993b14ec5df4c9988ba18b2646c08b0112323264ac4ef0a56141a648c4f10a7a141a646c4f50add20e6012801706b60d5409645fb8bf61b2a40dc81b06f220e2640c2f3190132262dd85d6990b1b4437e4c8182fa0da263ec03500de43dc13e4c7b810e02240d84c77804a03140a94c7389e2141a38dc71b083531c602580a886cf09cc1b3459580b207cc2ca4c6f810a129c31c4c6d8552071c8594c6b81be03946c44c6983e60832633c4c10855318e34d84b309c931860168c311f6204ba62fc3e50bb53176278857298b716ec2ec4c5981ae315e044837298ab0afc1d24c518a36191423e4c4f8ada1182626c29b053a38f2624c04d0265311e3148462987f1d2c3964c3b8c8a160a547c057151d30e60288030986b07d414290ea9863172437086ca985b15a43278651015909ee14d81f5050209ea615c1c90206054a5f0c4b917c1309e048849098430ddc1b74c1f87320db44164c17870e304e17f836e981f0ac41ce4c0b83420ef2603c47b08c9301627785250a0d30062dc86aa97fb16e42eb4bf985aa0ef25fac219063104de07e8198826304dc00c813097e313d48084bed89ea144a5f4c6410df92f9607584e697c30f3c213440d8dde1bf2202c405003a10325eec0eb01512f66363856897ab0be41b94bd185c60ed25e6c6ff0df92f261ff8568978b064c2bf4bc38e020b8c1de4bbf8a0e1a843724ba387b617525c4c5c50b8600c25c1c4f50ad52dc61668ca6959714a43724ac38dae1b92559c6cf0df92a6616a83b6835307840d44a958b7618c23ccc4f10aed002e02c87992162411c859800b03c52a2602580a6870b0d8c1c24a85883a2a0e22d80709503171c2424a73807210cc20e845b00dd29c65378f61086e3d6a537c433086a3d72535c041014d29a60e481030331299e32984a08f67024c3d981ea94c70e840dc82528e77038c15181f70e751eae32187aa93b71c7403849cb839e05324c2c03700e109262e782489307159c2ce4963896a168a4a9c5670b491d8615882e887a70f4c1e886ca85170a2c3b0437fa22a0dfa4a8c1f30c1224ce38a822c925b0bdc18c41e9834a07a248dc05f039e035a481c06f110f43dc04a488382ca04b2436c1d1029521ae34d84e690cf19142c046978d3a1a5c37e483781b620ce01a806c905f192c37e482d8732209e1cd882185fe0dca40fc64d052920761c580d683430ac40e981a08f5b074c3d64819825e04dc07f8318900f19f433d88058b8e16023f1c3c108351ee633680d68f6f03ec0a942d1839e017c16847b5829a00b47f547b3936e1d4a3d8c4c30ed91eb615c8fdc8f5717042c047a78c8216023d2c1cf0e1d1e7e38481ea8f3b0f1c25f8fea8f2b12cc3c1479189663faa3c7c4b309c51e2e34c86930df91e1e14686fc8f0b0ebc37e4783878e3faa3bfc02f08111dc62d4851703d6439c0a0476f8a3e05123b6c2b90cf91da60a0911303091cee14180350e75164e03887150b251d96368835c8ec3127c054475f8c8e0a423aec1cf02a11d6e15c83988eaf0f1c21e840a8e9f191437e474d800a) (ReplayFast.packedGroup 6 0x17400a84ab0a2a10c43de885b0e1a37bc2db86f90e0621744158ded1b7e14fc161884704c2144c14b8dab1bbe06dc2fb8d55023a1b14616470d80ba36744198261093a0a5c3f988550dfa1c341bd48558e063eb441547c190aa151442e47bb9b5a370428b85a910a90abe07c806300be017413387eb00c607ee02f805d03f63dfc747851702b605d43e541fb80be017421a8e910a3e05d46b887ca81f321d407c87bb03f6222c2178433086a25443e08001055e099c7bb488b8f7607ec43a80f9111530fe0fb831e950b0824188488b885e10cc21a89510f82222a4a8cd9d1ab9222e21a8433000210bc06780bd00c2017c02986fd10663a7c7948a6f0f163964071829d1dbe13947d081b7090e127c2528e5712a23d1a21cc2a3111507ee3dd80f900be018c0fd8ea51dca055c0708f7f1ac210e47ce803900da017c0318ea51dca06dc0ab80e100c23cac06680cb0e4617c40f7839f04ce3d8413783a106360e6c7c8443983f60f6c21c41fb81f2017c02e81fb02ea343c3ec4833819e02f424d8a8509c907ee3dd843710ea07ec419800100c6356c3c548338c3633820fdc7bb086e21d407c87c11ac210bc03181fb1db620cc1338a709067018c02f8e9d036e055c0708d5b00c23c9c05e80cf09ca0004137831b06463e3461f839f03de1bf43aa849f0cca20cc72a4c3f80c60184793829d1ab602f406784e5090e000406580530e623e7c37e8e59093e3e6c72a84a91e8a254601a8d3483f702f421780cf09ca21d407c87bb0f8200046ce81fa906b038c03180611dde390401b8287187e09f22c7c0350b1d1f0603187c112a220d42d982671ec5254621a85b31f0e099c7b247c18dfe10bc06780bd00c2017c02980e30f8210cc21a89510b663e1c7d18ea904c213947848eeb090e127401b81b7189a396a4a8c5b31e5d1f060318061106a1f042d98f2c906b16cc7c047c18f820a746ca80e300c620d41308f06906b056c41a81c3070120d638180cd0196018c6b2839b06a61f623e0c29d1b2a038c38180cd0196018c41a87c11dca056c4a8831b06460e6c6b247c1853a1f0432f4d9580c6017c2d98ea6906b0a740718703016e36646ca88349b331c0c06680cb00c63664772815b070225446b2831b07353666031805f1cc9365614e80e30e060334065806300be0e846b2839b063609bc4a8815d1d4935962d98f929a4f381c1a9839a8f7703e4031805f00ba1eec3f5cdfb1b4e37fc6de81750bed1eee43a80f91a4e1eec05e842f019e13946b287ea8eef17ac3bb47eb8fd636643c54d65817a10bc06784e5004600546b247e9802a2f743e1c64d0df91eee43a80f91a4e1fac217805f00ba1eec1308d990f8636bc6e28dd51c2206dc01f82671be603943f48fd0989b0a740f982870312025c20a872d0e22078a3f4c06100ba378c14e80631c2e121c0298e59093e386c6cd84a518991f0e43a80f91a4e1eec6cc82610b661fac031805f00ba36546d68dc102b2099c6f886fd0ca6127c6cb8df50f860d643f44d95885e017c02e84311b5636fc0db82671bde03947e8805d00c2377c14e8dcf090e014c72c849f1c1e36542528df5007606226ccc06300ba2fbc5f3843117c531366fa81888fd7033c065903a8f7710bc6ce849b093a124c243887501f2349c6b082610fd61eec7e8807580ba01d41bd47bb873e0af414b8de500ba31ac031805f00a61eec6268d891bb237446d08dd51b6e374c0db8d99094a415a6ecc03b2122025a6ccc159036e07ba6c4c06100ba0a7414d8dd8989b0174635806300c2017c0298d971b1236646c38c4d036e129481b4de580ba37d46c582811b1d1fae2178d9d0936124c43a80f91a4e37947e847e98fd20d4c65187ea9beb0a0c1438dca9bdb216c41582bf0fe5379606680cb0de20e640334d9d8046005436786cd0815349e21780cf017a018c02e8e1f1c02386469384311c2609846ce86f90e061bfc133882b09ca216c6fa849d057e0a5c3f94d9d80ba018c70c8e1f0862384c20f8bf3085e0abe06780bd0f161bf424d84e481f321d4217805d055e16c42da8e011b8e017407c82671be903e602f805d1b6206dc072805d083e2fcc06780bd1c7a05cc02e841f17e603e470986fd090e01740308de5053a018c70c80531cb2127c70e8d9d094a37b401e8d358506062207cc51101f2144469a43ad8042005436883ac8f9332140108015156604ca1d6c6cf026501d6067806100ba008c513807507590abe43a82af08661f242aa852300c6017c2d88ea71dce055c3ea4e59819e02f434987cf892a13923e4c433000210bc06780bd00c6017c2d885b51f023a9c7738d6b02e6055c3e486fd0f160f94272864f0f9d0abe43a85b11d6e148c21785b5055e15543ea42af8002033c05e8021002a0abc6af8f7902e604cc3c586fd062e139424f86531e0a39643e18267050e0a1479a42af8002008c00a840b080e1b341574eb7800210bc01180151d6e144420584070d9a193c7adc5b50df93ade02f85b11d42055c7704eaf8c3613a272fc6a3061938f63c584e490eb358421780cf017a21dc274861510ea38f429988549c7b402c43b41fb89361bf20fcc1fb03f21aaa2fbc1590a321f2a2f7c287031103e60108015190a04ca07bc29d00a64404683859f0bee17bc07b80f90d5519a604086689c630aa41c04d858c2a))) (q (q (ReplayFast.packedGroup 6 0x390a065c1c50a3e050205ec28703e60a7438980bd073e1cb431d871118d208b4184831b06b902f6143809280eb148c375406b857e0eaa034c1c31c6101860db825280bf07641624053836e038403540218e961d52006c08303ee167a005c64b1799000621781fb00160eb4067800b017a10bc274800100ba08bc5ed878a801700040fd80f900c6017400680610196370402e800b04ce36ea005c5b500420abc21786fd053a017402f8d9f01ee0084255805300ea01a472c8c6b0bd2370c0058178819701840008d1a80c30034000822b03f603e4217806300ba06ec030822f17b637ec6fc84ab0782032c06683251b25033602e805300fe037439f82a31bd1032e02e80631bf6017c6d3851f0956033c066879b084217a42fa83611c0501860068001045607ec07c842f055e0184031805d1c1a17bc6cb803d01ba0e8c0dd85b50f16032c37e45ef80ba018c1d183258b6a01d437e40cb819e02f4031805d00a6139424384951c2a37ac25382a303120a0c1428df104b2374203ac6f9019e02f424f87e909c901860fd80f9045600040658021001a0abc0dd842f019e02f402e878b04c2099c2728653093e018403a851f1b22363c6c582810fe5032e07c802103f60abc7ad40218b0e033c065805f00ba008c01086ef064a289c80f851f0c7a2142157c021002a1b443678173026501d606e807f0456000400680f903760184255805d00ea09841338dcf1bde07cc01d82ae80eb03e40fd822b0002003413080dd00fe06ec030851f095610bc02e82670bde2f5c03a8dcd0b6a07cc37e80690bd20c7c1518de68bdf0f0406e807f095606ec21780cf019a0174029829d0e7e1e6c21085e90bea01a414b87f3050e375c1b0c68d0cf901a606780bd0dea1bec3c584e50c9e1882030c42f019e02f402f805d00a60c945e08dab1b0e00f406e878b09ca098413384871b4231346d2400d800208ac0fd80f9085e018c030805f00ba37846ee8da31bbe12ac0e285b51b7201740308bcf06c2033c05e80530dfa1e2c272826104ce121c24f8dc91bb6363401f80e51b1217ba000c1fb085e033c05e806300c2017c000800d00d23c5c73d8cdd02e6158c2da8ebf02ae1bf43c584e504c2099c243849f106a3c42034c00d000207ec03180690bee16d43498d2f0df91a4e2da800102e61f222fbc1fb085e0eb40068001085e018c6978d12875b05cc2b14327864609ba035c1570f3e01b2034c00d00d201ac0fb81f300c60984779406980d200e400680f9085e018c02f80531d1e39640e28f7d1a1e3b3c04284a701c23cdc151903280d707ec0348039001a148c07c842f019e02f4031805f04c2099c3498e5909ca121c327849f0c4201ac2f483271d0a3b1c7988f5f038a038415184a7063d0c9e031805f01c60a740f1876320da411c4db871d00da0c9c73982c11c550c9e6798157094e3b8a160c287012d01ae37587be80d3003411581fb00c63b6c0318f7302e6017c74e81570fb10036115805f08660b046ba81fb0bee16d419382c100d601a40aa8433000208ac07c83ad0e1a1bf4219822b0582055c0308ebd01f2147c0e284ab085e396476e8085078a099c0068ec48e1b121c030805f00a639e473181bb0f92127c714826104ce39c46268e828bef0b040aa81fb085e158a160c43301f208ac0fd85f70a3e148c16045f78a46017c74681730fa90c9e2178327075a000406780bd1c790c9e0fd815502e610cc11580f9085e033c05e806100be3a3478a84e50f7a1a6c7a742c18dd62172115c32703f610bc28881730ac103de02f805d037607146cf400d853a038c02987c1216601a485880f70842003411582c0882307cc116438184e63eaa193c42f00460054193840b106601741178d9d03f63d6c06780bd1d5d0c9e28881fa855f341c20880f683f70abc07c842f019e02f402f80530bee00040fd87bb064e10cc21a895107021c347438e9f01c609843c58e7509ca399c01b8487093a06ec6268e2c8e1b03e4193842f055e17dc00081fb0f7610cc21a83810a3e10bc21a843312a2000406780bd0f16139442d870d14de1ef40ab8ede8703254406780bd00c2017c73e8f290a3e0e02193c0f9055e17dc0fd87bb000210bc06780bd00c6018402f83271e5639ec66e84370a2e3c9c1c0c78b07010c9e07c82af0bee07ec000842f019e02f4031805f00a60c9c6258ea51d0a10dc071829d1d3a1e2c13084e51ce63994249803702ba06ec751806d18de1c72193c0f9055e17dc0fd87bb000210bc06780bd00c60c9c5388f611a3220cc28b86fd0d320e06272870d10b50c9e2fb8063064e056c6984327853a17dc07180f9038a1eec2c38a2b07020c6c19387cb0a2e1b9c42e47cb80c63e442db80cd01961c0c1cd47bb800210bc06780bd00c613a43dd87cb1ad21e2a3e5c42f0f76033c05e84e9000210cc4a8878a8f7b12ac02981c50a3e1ef43e0c0e3053a18e4547871d000601b23ddc7c10a5a14cc43b41fb8bee018c0fd80f88bef018c02f805d0fd603e42fb87cb0f7614543e047bb80c6017c02e87ba8f9710bc02e8bef0826344a2fbc0f900c6017c02e85f71c2e36bc28f88608bef03e415785870bee1bfc2db45f78b0e018c02f805d0bee37c46d685170b6e0334065806300ba1c0c42e882b1b82152c1d08d270f9517de05e842f019e13942c3806100be) (ReplayFast.packedGroup 6 0xbfc63789d085a711ac0458c5919de2afc50b8387032a21f416983ba99df0bfc22c89c718df0c4418686a70c620a1414081ab074a05dc1bb837498b31bfc6e249f38bde31ac172c9f3144104fe172813e986b285429d88749727305c4f149f3943628944f9861319ae27b24f9c9f3157b135450a49f38a76349a4f4c241072d25d6104830a927f1b7437345ef8bde2d5430d85ef035a24fa4a5c049015924fe500891593562d2c390c209191117be3f481ad0e42249c2f7893b1232203430d895c901b08241f389670bb21a944a585048bdf186c0d687e90e4217bc22c893f0f8625822f7c9150bde333a3e1c3e7152a123c142879e8e43186c0d6872112ea1164406845913362cac04887c3174d26be1ea8cee9337266c4e283e70a1213bc4d7480d93d227cc048848f07ce20324f9ca85163d27a64cd89c507ce142c29489ae92eb11644f989750122251c24783e10c3227a2390c61b0e4206b455e845915962c66048848c95972a145914abd939237a44cf47218c361c8450c85bb0fde27da047c08f15291c8622c8acb06be286c4fb808f87ce4114153848f0f3e024404781f50e4230d255bc2090e55285e17f838706e91efe37087be928f25d450b89f307ce024424749458092029a0d6c7e9035a25146d187e9035a2e4c5008aad08b2251c6eb86b506de0ddc58683a5057a0a4c046848c9547078450783ab05d60af46ec830a928f251c175830b040e0a4415e83ab03c22d1a4a3ca0f168d20c616c8290835b368c0d6894718b2368c3f48b93011611644188aa3156e375c3ec86cd032a2c6455e4c598fd2378422c8c6f1bae1f6435a86cd032a0dbc1bb8c59174e2cac1f390071ba131be5cd8c6f177d251e0d68da30fd211646d089470dfe375c3668de521c61baa4a3c94712ad36863ec8177035602346d04c59977e14a429f84b109b6137c41d8c5896330f9c6e884b116e106b66d187e91726169c58c81ac9bc3030406a82cd08fe0a4c00e80a697270b741488293009237aa58cc2d91b6d283e0f0837306de05dc1bb81a90752023415e8292835b368c3f48459035a283c5c98b19142229c61f38dc8941f283c5ca8de11635283e5078947928e1baa507ca0f06220c3410382eb052a0dcc04681770355283e5078de113dd06b66d181ad193a2e9c59583e714e2142a0d6cda30fd2116464e81ad1bcb257c6f0893c835b06b455f8de1154906b60f08951035a05dc046837105260ddc6f24de187ce123c6f08c5a9bd703ac0534de98b761fba6f2c2bd07513786103808d0529377e3cf8ddb85b2376610382909baf1bfc66d4dd589fa065c2bf4dd3896211fa6e8c48f011a0a5c6e7c2070bb5372643b850892932b0c4a44cf599ea2e52406cba7101a2daa6e2cb95180a2db26e1c4ef1b830f9c2824acb952a18c4501869f159536fe37882ff186136ee1e784b908fd36e629f900a9b6f08741484a6f879229ba413c19b104d36b617684f30d55251e2948946989b313450a4dab86de072c0cd4d9d8de236726d1c4971b430b641494d9d892e1a5c1494d99892612c428984f709ea26226cbc60b0c41365608a80309b271b645264d8d896226226c4c0d3073508a60458513079208a26c3cb9716de3ea45c04d7581fa066a6b8c34f067d356607e8d589acb1b3c2064d618a5e3eca6acd0110aae04b26aad01d036134d60e5839898c72e3422c8c629a6300b400e81329a4f402c50e4d1b8a5214ec5b04d138a861b92687c4d301ad33e62978b3499eb14945b64cf382ee1e62670c3db199d32ee294853f15cd31be2948b6495d314a429f8ae898db0724081819a93ab3ecc4ea494b8a52252a635ce5f0dcd31a60f081ac98c72e747d48b7898a32d546028b7895a714bc2a28ad2989b28347d48a06989700b4616c01d02692c9e3db81748dd31b5c3744b258dca2be636b8a06951f0f947fe4a718a4a2dda537c21d0ad129ae1038310945714e429d8af4944f0f9462d495183c2069a489c0fd0269244629c853b0a4a2baa445c52f11b921de354830c90eb3ecc4ec48618a76289242ec5390a7627aa3d9c0dd0f65216e0e881528ee306ec3b8470781be1c1a42ac07f19f121461f18cae908f0164636427581c209d21c2c2a507090b2606f82c8858300ec160400d80b2003241ac03718d120ce0788c628cbb0a9432e425b81ca096a1b0c1cd06c120ae0e680f6851703ac145427d81b609f20cec6ef0de2067c01686ed033a034c4c481cb00cd1fce17c836e8217073408547eb808e029a002c5f500091fa60c987d98afe1f5636483728f97011c05480ad01861f0424047c9841232ea3e1c3e7091d1f060c984c08f7f0bfc1a047bd98a2160a3ddc6c90689198617c8374815703ac0554235850205a2002c0050cc107de0fb82348f3f0f9c62d474b87ce309a39fc6e108511c4e5fe85d70b762c92386caf90cb22bf2349caf907c62ca233bcb4f07ce2c9a085c10b19e919d68258142845b07cc154822c8c77039c53545f7808603ec0b1812e8bdf244448a83e71225130627a857e884f073409b43ad8b9600c21d1c601084d097e077825e86c312ec6ac43258c8a17342388484855f1bfc3e14253839e0e6a115c67501aa19da0fdc5eb0ec5076629585310a6e2d12022c045089e01f20bcc2ed0d5503e62fa84c081ef15ec0cd40cf8d9e156a066c07f010a)) (q (ReplayFast.packedGroup 6 0xc3e354830e8c63004c30986198c961b3c6eb4613802a116430d8d868bdf1b5436b8b74891b144c2918228875707841d544018d8e0dba00ac0130d9e13d43e0857f02ee00546be864d0c961004246892513ea209c4bb448d8802004c00a86cf1afa192432687c1091a24744af8209061e0bb460b8928891b10040098015091a1b3c6be864d13a11236009801508021c843678d7d0c96192432689c7164202442468b208803004c3e08401124e100400a801309ea15fc3678d7d0c96192432681770bde192c172c9f70b76331417245ef8fc206aa200c015002610043678d7d0c9219343e085ee8803005400984f50afe1b3c6be864b0c9219340bb86190c62305c2dd84010e42331430989988c631b3c6be864d0e42406a30ccb23104e2722247c4f50a260f2402784088803329c51d42299cbe1b920d4c6d51651005630d80130f821ebc27a8dd50afe00540d482290802199c30c84f50afe13540bb8951150a2702200c0130f821ebc27a8dd50afe00540d48667002613d43e08dd50afe008c11487af002a06a422c8631154a2ae44c780910412123c1ed83e30f96144c54e8557119604b40ef84008c63004c27a87c11baa15fc01182290f5e00540d48459122a270458d82090122123c1ed83e30f96144c578855711f604b40ee8401809a38ca114c015175906a60bb89770352135449289e112a2284a0d4c92513c205dc01189f5142602440d440158f5e004c44089230c62004c3e084f50afe005448c891f2032148c28983db0802316c1148207122e0c1411d85cb040924664a485231b3118c63188ac10e422642318c4f508b218c43758523123118c626a84f50afe05dc0d5895106220c344de86a7050a18c2491c0130f821ebc44084f50afe375401189231276247c291893e923f3ebc104891e927725544a449238f5e220400984f50afe05dc3e08dd50046248c49d85bb123225045538cc5153d25062ab88cd1f6e2ac249dcaa1104e2632491c01309ea15fc0bb892312a224fc291893a927f13d448c493b9f5e08244e1492389ea15fc0bb8915162e209c4de488180261f0449387af00261f0427a857f1baa22044f18915157924666708512916322c47db8a02922b13d42bf890f82ee2542440c177004622044a889df104e25b2011c4b108fe00bc011801d025a1554114488192e227bc413c09103551f864f8809112e5005600a80011ab21f82405c2ff07220dba3e1c5230a251ebe32680130d9e375c27a857f02ee1f043d78acd174225444b547af8f5e1f0c405864d145a0bb46ed830a901b03946a8480b8c9a004c3678dd70f82406440586151731202e551892b1f6614bc4a747c38f8619345608ddb19111f0e32682ff06de0ddc1d282bd14d60a423d7c0130f821b3c3268dd70c9a28944f18927142a283c17f861513b224fc50e401380261ebc5ad47bf87360dba3d7c0130c2a40645a847999f6608244be408f89e213bc5ae40138026023c325817a854f0f9c6a441798b7605e44bd4013811e09c400987990c362ea451089cf17720a9c5ce47998c36023c0098ba91b462e345dc8b9d165a13c429d8dc08027023c0098271896209c2333c91d0e42257a30cc721131d17be2f7896086bf014420540138c36004a105c2410f7d004e009808f08b2082c1af8c6b175a2744104872b0f3229940bb882086bf2dfc5c88b8113760a9e29d82091f5d082e5068a25186a0bfc1054013811e004c6d184590902128c1538bad1bbe2cc2153c68106be0a9c5cb8b1d16fe13c46e0860d8a522da2153c60d04fe14ec54a9045054e402c33387af110243ac0fa8fae8c1b2e0459184f11f8216245b740138026023c4938a1b141a289450a84f10a7637044fb82d910f5004e30d801284e313542404013802609c45108ba9150a273a138c61b011e368c0098b8d17522cb427883e70a1106b65c88ba1160613c429c85068027186c13881ad1b46004c17a8bac87bf08244e842f58e422742138cc6b002506b6047817b89621202009ca25011e1164009839f02f616ec5c981ac841733cc1b941ad941a276427887990db21aac0bb82eb06e505ee50d860d0c3228746dc89ec8027023c1af84590f8606b46d18cd70026184c4f6401392f22a5413880830b7628344058a1d09e21e6436a893f0d5605ec6448ccf05ea082c1ef8012835b068c240848301aa034c016819b03591f0e30d8a1a835b209c1b8408f811e06b4325864d08b21fa43e18b0912822c644d347c38f86023c0d6864916961c8432689aa8f872804047c1ad0c96192432684590fd2023c3e1895d12462464406893a8f87192c324864d0f86251c542899a8f872c7c58c89c4811f1164487808f0f8606b432487e912c2023c4878091091b1164246408f811e243c0d6864b0c922b2a487c1ad121e37a4325864d133d243e324864d1391023e48a87e9035a193422c835f0c92192c4878973011e25ba48ac459035a192c32489f70f86286a0d6c61b03590b4e67c8b42835b06b41698a01122a2d52169c61b05a527ce370834490fb14a429f8ae285a727cc5dc89f305a606b45d687e9124e17be390891e85cb187c4f642d38bde06b417282d310fa2e9c5b2ca85139921f664e8bbf0a5213545b242d3835a17bc17289f305a621f45428ca3130121f61698ca314b10b4e22c82d3182e21f4542898e90fb) (q (ReplayFast.packedGroup 6 0x474093888d05ea15241f787d10fa6122a446c88f111a2424018854707de2bea3ccc32910c226044ea82ff05d61e6418549d5930221845b2498190c20ca417c8981143d269e430832905fe0be44ef89d50a7627f45218ab7134d275619482ff13be21847d98a6093030bfc4ea48758412316a430c8610f960ca417f82eb10ea25d44c0852f0a92283a43ac8610f831f2c19482ff05f21f0443a486190c21f2c19482ff0e42172c4c048618f960ca417f82f910c227ba18fc31f06511f2e3e585bb06520bfc501897f13621b7c18f8dad1371280e3e5832905d625d23e5c32905f22892194ca0306521f2a1d6c5c90759280e1948ba08aef15dc018461387b6184a4f4c53711f90ca61948a0d0a9214bc50189e9150a283e08e88a4941b1bac1944a03941a280c3e08329141a280c4304a0d8652280c5924a0b869e2f42430c52f10c227e22e5c52f0a762682194c3291416172c5068a1693cb28944f289d094170ca44ef8a0b141b05dc8788b7c94170dd4566837712e33ffc08e890c8b97280c1948a250b9616ec644820912fe25c44d845cb8b962732194c9df06522e42501c12913d127fe109821f006126067d9898093d3277c4b08c9d13d127c622c857093df21d47d98a85130127ae2978b3e93d32d041b9817721e22cfa4efc1ad13be2eb24f3c35b1785279655b8a6493bf277c4e8431f8d920c7a4efcbb913be278e3908a2493bf2e845ad89691722046c648890c93b318dc39449cf99121a14140862e830316ec0c048e78a8614a447349c99b862c524e2c64b19b506061768180937b1a541de49bb829a092c1a245738b761aaa18fc193063e2f12187c30f0ae5267e18586a70bad18be2dd862e8847108c1ec499b898a343a27fc02f09fd264629c897d87ca35224b9c6550df925c617684f3030125be1e980b892db06c40f2c047026506b60f281ad12d30be44b0c19306e525762d7856e92ab034c271494781a6139a275c4f30b1213aa3f0c6590d5107960f281ad0fc2251c4ff8a1310c225824a3c94703ca1f8464e8a00929f1be41de4947942a1f860f281ad0fc22e845ad895512c11f860d689470fc2064c50b81e5193a328c52347e1835a064c4a38a170fc1251e4a3895d129d25860c985ab0b0e1f624aec1ad0fd207945ad85870b5625562928b7c929f251c5d04949897611fa4a3c947193a186c55d89c31f5a2e7a4a3c1e50c3626ac5568fad16b106b630e81ac928314a458749238a5e2c120d6c92303ca06b45ad493f89e23eea49dc01b005e101a491c1e511a21baa48fc6d90daa290248cca510a7228d242ec85d13d6284c29c89fe90bb246442e854513c924664f3853f13f5244651f853f1465243e05d80c909d1236e245836e90fb21f4488858d11c6076459e48d190fa24445698b5a90fb234443e8ba091a32ccc5a2853315a9233e37288b38db21b5452e4881829a0cfa438c5c5042a15a23e0c11d0f82284c50285311165203e2df86590c5d16be25d85a283cb04a408e81e5144a16bc3e0c7c1142909661dc825907751f062a4852f115d16be3758a248b5b02241b8458d8a9214bc2a288ce8b17063c1b9448d891a14dc2a58ae2891b234429988e689170c14183803086570cac37244839b1a1282195c6d70db229220f2c1e5065313d43e08193063f15bc172c4bb091a168a0fcc3c908fd0796417890f03ca2e440fc82e507f60ffc1ed831f0b1213cc2968fc115a10b961fd8afd0a5a2de20fcc3ff07b60b940fc831f89160ffc58941f991b616b20f2c90f090622045af811d11ea14c45c68b5f10e216bc2d5858b0b1a079c0f28ab5182e293c17686df02760ca41958877055207e4407831e91b716247d484f321e211740bb8a171476047427588da8b5b16247d485ad08ba2a9c0f3811d11b522065988bb908ba3ea45be4483921e120c5c88881122f16245be448b88ba122a48ac52f0a8a2bb2487c6eb0a5e152408e88f085cb0b942d548818c9e12842d585230a261b240d78372905f1f2c5d048278dc227a23e5c02316d1184e27685128907120c25d83610b4212360e9837089070c2400986130f96120c3e08459091a3ea45c88d61149d12366518a4c89071f0460b86cd0de2116438286fd0c9e120c1ea83c91b7e12345dd8c9f17691f2e00987cb182e2e843f0cca714a51f2e3e086cd0de21c1437e864f09060f541e4848d17411ebe0488c6887570afc1d54613973a184c62846a9857e1a12333c20917f9184e5dc8c6309ea184c24683db175235144e7461398c61164309866707b6122c596466798c613d4246461389ea0ffc24642e58b122de2138c3c90905008e36b86e6802b011c0524013802609c400a8c630027004c36782e50dfe13d42bf8dd50f821bc4417802285cb004c00a82e50c261f044b484f50afe05dc3678d7d0c9a2cb441389ce8c33193466d4613802a004c27a857f0f8225a45ce890f1591172e55b8a5e85cb005426882e517390bd6297854515cd0b965dc8d6d15f9005600a8271002a05ec17282f51426005450584591f5228122bbc6e10b961b2a17ac0130c960b9436786131b3a0bd2172c6190aee186c1728a1a8c3315dc00a84590026186462646318c9635f22bbc0150aee004c24183c907aa12322bbc631002600542dd8577174612322bbc45909da1b241b981770aee192637386d716bd) (ReplayFast.packedGroup 6 0x14642a6443b88761e5219cc1d1071a0ce448d488381f6220a20ec3c5094a10725c0c03500dd28c636c86d714612dfe05f80d309c907e625881f896f307340cc4339819232342d2433586720cd41da42c98c520b225b2cf1706463daa399c6270e6521a643482049483040c5204abb80863fca4acc043026502e625c83cf0171227e44f8abb119a077c49b489f913e25640ee88fc913f079c0f0889e96c31be41484a6188e615ba453c10f00612296372869f0bad228e45288a70a76228a47bc9a9138214f445448a58a92150c4d147a9914a23da2c8c6d114c106162c8818520d61ea25afcfb10a252d761c783b496ab08845a14b5188f615aa5a2c35107692d0e1a5892c968316ec6ec85d685bb0b7438083ba9673125c5f24b2d835e066a594c05518852c962558cfe964712941e2841a8f3b10ec3ce4903886e122448142758b5206ec13a4b1f820620aa58ec4b1092e02ac053801d00921d7c23f476f838a1dba58cc0eb0962125c053801d08f92c5e78d83231ed92c5607180709627171c571458f81b6163a587ce931a2e380207cc4ad03e603e2584c17d21e12c1630b86e295fb0d6c0ba4afb8d8e1ae41a249db9bba17d46fd4595806e16544ed450d8d9e14343654ae788022b8e3238582870b06fc1c2466b8c8219aa533c0a314cd2b663278bc88583037c1604ad58c8a32ca419c44110651c2e0178c60817b036c05e40f98bea1c2c07c4ad3809e3fec0974ad18ac234da565c04300f92b262a985b6880f013c20343a9857e0ea255ec5550b6d2ade06880d30cf51c5e7a88ef91c961c5c78d4ab5810e022c2504ab18112022c2b74147828e0d12554c089018a031c41685ac954f2df4581852716b52a8e2e2821504720c0410243438d8e1ae41a1483d8a6e152c41e4aa18b4a16da54fc52915d924660e983989223244448c4a95836203f46244a6f809e04ca517ca2f1599298617b8c308cd719ac2c14a33811628ca52ec1d306e9294e5298f331c920a1477b4a5394a60a041438e4694a738ec1418ef4949f0dec60d8066949b06443184a498b4615f2521c2b30b05255605f8954948307240a64a3f9a922e4251dc1c90206052a51ac1cb20390dae139836a94670f240184a1387aa11f24e5c34513960d02488c9110a8a284a3fdc6c90d8e1fea3ccc0bf0f3119fe15c867e941328244e84a2f95360de45324a1f89fa064450f8a2d929215ba50fc56b0afe11fc0c88fe4943b06342bf4a1b9d2237fc7a88f1b04de3b4a509ca2f146614ec51a4a118dc227bc365458d878e27f2246c58d0919283e7ab8eff05023cfa506c345020f041c3654a09977209cc54d4a03822600c24c9c9950a76264a4fec2fb05fa00c24f7c30113dd1d1e02587468a73265c4e08539135127ee0e8817493df0c0c01848c9896a138a463c8c7119127b636483409233246452249e59eda3d441d08ed2918b0de446248f591ea162447849e38dc61b2a4e9c18d0add272607f81010d9526fe1818340935703f40d847d9813206c2318c4fd0afd183e2f786e685b71704323858305b6183c0c987d906e20ae40e9882c8c1f26fc32380a3043a0a5216dc5c10c8e160c2c0808b0d9a26844d589bf0d9a26842e086470b02160c25e82db10f618c47ea860f09d126fe2e086470b02160c25e8a6f08f920761c4881c93570b6c0c987d906e2348c3d649a18c8e1bb47e642db81320b6c14948e591ca26842a0852711e1239659f88e50a6a2b7a464c9d31555231e4638529118e150c46449a195da14ac46b4999865605e42678999137e0cac4cc89ab02f2133c5bb8afb0a6a04744844999865626ac0bc84cf139204a44d08998939327244e849a18e4226824e4c9e3025226ae195817913562ee426789a693570cac4e489e513da26ac29489b293db27b42948a85140d27b60118b3e93cb274419589e31393046c4e489df93be14a42a188f093bf239429b8b3e918f2aa429b88c693ab2d5c485852b16f5274e557852b1195272608d8b5b121a14ac5be4999a02e26624dfcafd0a662de24d0c9ed0a66281a450c9a10a7e150c45049a19326152c45148dd8a7e152c46e48a5934214a42a188a49343268429b88a2936b008c6538a3c934f32ec56c85331671260624a86fc92f71b24289497592ea15042958aec92eb235429388ee91ef26a44d8852b11510cae375832a911b064c2b743df87be32245dc4861818202fc1cd432b865621845dc4875840e316a430c9e313a11fee1ec848a865704a419547f98e060e1c67247d386aa2f0a3e8c2b107350cae375832a8f8327fc18c46e987ce1ba2195c32b05fe0be44f2432b8f822d6c4b0832b054e2cc23e5c9d1159a31545dd47c1977205e45ad8cd7099e2c0a3ccc0c30b491ba61f28ace865727245ae42f58cb2273a0d6c4d7098e035a0bcc179035a0bd45cb432991ee14dc5b0431f8a5e0c7a17ac2f502f206b43748b6e863f152447442f5835a2eb40bcc32905d60be417a8179142225d44df417985ea0ca418383050d9205e43e5831f0a46144c08e812707b60cac43a87f90ff6229c018854b07de2652195c7c102f10c7e3e582f506520bfc19541798f32277c17a832905fe0c7c54289a312f626d436c84f102f11e664ef85bb05ea0ca417f82f905d6274c4fd86d9063e408c50442f586520c1c18286c910c2269c3cc85230a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ee73881788fcf1b343f34e79896a02fc2d14c0b8e06302c6fc4e7387de144a698c1551a6135c61208d7083f32fb40fc8b829ce3194c66d4e6d8c9a3f325e6c6cf179936de32882d51b6d39ae79d8e4d05063d4a6e1cbb5177619645dc4d619ac237da6bcc07f00aa036c6bc42f1896e370a003c1f300b20a1c01d807f0ec6001c2f5859f05e20832733c11f114d397e2af84db0ac13966239842709fa04bc0278e31808e2b52711c7031909237629988dc9a6314446984d9d9c623674711415f8276057a72acebb1cee055c6ee4e4984da391e15a82429c8b072c1cd4e4383ba4022720c5b90fdd38f63228cda9ba3190c6e845cb8b9614ec29289b08b97172c4d44733807a0fa439980949c7737b43628a609c6711442704d9b82ae05646cd458d836e07aa030c15700c1018e031858c833306640cf81cd0ad5311e2548c469a63013c698840a9c6302346ce8e6b050e39fa717c3d31fd538ae00d802b025d38a60928113075938961ab831899df12ac2d48515083633bc2a64e21896211f2384c43704ea1c246e54c4f894e313a435c0d3017e21aa70ec0470361385e02a829d2065203e139880e8aef0bdc2c885769c2719346b24deb808e37aa707c6ff17d1287644f8ed28b33166450e4e0d82e229e26fdc64705292fa63768be88f7319bc3dc4b3384322dca473c653052d14f6016801d025907660ec853d0a86152459948df8df20eda29ec1d916ce076429e8b3c9117222c47d88e30a4a23ba445c88b11ce237a445c53b111537e638183b897a32f443104da18b8e17043104c3f8c9a194c27242a3854630fa5d1cba31b4137d63789099073137ce3288568978b1c04642476981ea1da243ac29707b621d22d7cbc5111a19ac2d74df183a6168a6f7c6470b0137b623988669bcf191432981789bcb1be43a1c7430941126636386b9068109c624c8270965b03f45964dd781ca375a348c2b30d220ba2623c3c3188d3786115867d097a16026efc46d1bb719145404dd98882109238cc43f0cb7180463345218d1614821bec08300aa00dc14081f500e21c7439287190efa09ec87582c7058a0df432d8638858f0a6c163471589261392312c6250e4908c611880370e29375e15090b29ba317042b4443d878e10f26e6c0f11b9926262bf89889b9b0acc83d4dcb81c205740374675864619d41194dc5864608b26e1c69109d136fe0e781529b730f0c2314107820a041a38ac71500e136b60dc829f0c71368e25b8da29b4b11043c84c398e6a30e2163c281058d30fe0418c3e9b4716c42d141f9892607e231fc2810c7d17fe14487468bf717fc2fd443d887a0e8a560c319009a04ba546c64d05b2343a466ca5915820de454648c5917e23144664da19da636f40ad8e60938727442e589c29b3b367414282811c49367671082831cd923de5eb83a117bd228e45188f6974b19dc5d24c7d81b631f26ccc0470269364602781349afb35f414a48fd82e62f6a025c04b11f919860ca8660801f003c20d4d8f86e6072c1b74d8d840e1d7a64cc5a11492035a084c109033129e60778aca90af291c53c837915590dae2df8c9882fb05f41b5484b81161e9a424c8490a5214ec42b4849909214bc4254d8b8c9e362a411c2730116021c04480911c8a38bc22e817d1045362e1ff8ab49b0f021c40f4d7d802e009c6be4839818e03141ce88389afb0b641134a49819203140458089149135b604386f905292016323880488b700d422d8bc890272f544094807900e14726b0cecb02ae3a2a1fcc64f121e0fe455a4d498112208254ccd491532362c1408d9095330a0c1428dcc907320e454c47ed8192031c04587ec9ab306940f54a99810e16b43e282d515321be41494bd581122f526a4cd8f1b960a1c6f34d45805a13ec5bcc56f16f215aa693c2b106e6072c06b446b88d6165c2b547ab81161eaa691c75f1a3b0a5468bc0e9014d343e10c829085e30bc41864cff8d9a1ac4356862104a2182a13ed0f704f933e63668cf384821882118c1f3046133be83087a29977064c50b4cb388b62c8a64fc49701d612c427248af8a8622ba64ec4bf0b45324613483bc98df0aac14e8d2498d307cc631c29d03c5027604e829698c309845ed4a89893a2a2262cc24304d9314637b81d30b6d31366268d5b1a5a10d41358be2989b10c421b8d2f04d62f9a624c61f11a128ae36788d090bb1b44367885d0d9a14e41048b4914562e5247ec6cd0d9e1d1247ac8f511f9310e07e882a986b0de482d83a49863026414b4b41857a2d0260dc9c900612976367877f86820d140e78a0d0299109e2b784270ad51dde00d877e8c13038c304467b87fe144a335c1cd14b916f6071829b03ea00dc14082c50eee0832058c05501c60a6c05844c380922f721eec04f0a25083e261867a8023171c3354007850e00440038763136e17ac160820f0b7a0f742ea4be5808e2f72318c0fd0c612dce1a6892c920b2dcc482852b169d08ce154823293db1aec4f64005895a00125e4c0db00e12efe259842a901321fc401820910112ea601b806e8cf70ae433d477b8be21dea5d1cd1d02ba055c7484b9f973e05740ab8e86973f36940ac8df2882b016c20a8638973b00ac0964b97806a024a0f8c0f50281008601081f097270a0c14d82c4863b1c0c1dd419d833a0c725c6c6fd09361a5c07884e49237) (ReplayFast.packedGroup 6 0xb4e68d82d294ab370452a5029839604da1fec3fd07de27f2811d0210426280a810c319024a27f2722c2f90fe639141b9501f8aae2fb280dc07b0abd405e1fa901585f63ec2809cab70739402e1c587f2966b14cc29f8b34a00f05cc1dc5001939204ba10ac4f904293ffe1c383b49ffb13f42b54ff784422dca7f9c2d510813fc63288fcc842b088c10a80309fdf0ee40d085b69d6b0e3419f4ea981820354273458f974623d42c749418a7625022c7ce5b1c3e3aa42c78eb49fcf396c75a81a51dd53d860a48393067d2cde1a8838f02920cfa4f5c8f51f0d23ae4f58b4691c3136426480d68a5314a459b853711c1150e3788f608a53150c29488ea8a93152429788ea9fc30fbc6ca4a0b870e282a7efc019015112ee26084bb1fb906360c68cb69fbb13d42134fd78e1e0d127e7c6cf0dde13d43654fc98d9e3df45084fc587220e4c06b470b803a1c2a7d8c12b1f613ef67dc851307e23aba7dcc4f71d5d27e62d181cd0add102636285c907ba102428948af8a962bb2456c8af115a14dc4fc48af8a5222ba4f4c9e916d2152447849e98a5e27a27dac4b31c5d3ece09389ee9f63045c0184dd3870e0ee223ac6e104820d4c0a386d1023e15da0a3c303028d11ae2cb856b08d611d423c8dd284170e1c1a7820a9f5f27fc5a14fa3843e3e861b98f9f81fa04ba7a2c4711bc93c1e1ad85649d930d6c4204ad79e8a2b5a740c0a303612b7e5188b02953f2a7c56f4c0b98f6302c75246738ce219cc06b40f99f323e3c7918eff01f23e42737ce991c12055c76b4d9d847a0aea0afc1df0a62057a54ccd9d02b62a62518ca310dcd389e16582d701ad2e7e7138e6f050a3a02572c2490a35234e57a88d30a6e2b9257fcb9f1d912a7654e8fad15fd3b1636286c91d89060e1708182800300047834d938002364a77bc0011ded13f600084fc87ab00041ea4ee380023b8a74ec0011d39084600082109d5f00047574edd80023b7276fc0011dbd302e0008c0a827f000409f43ad80020eb2714c0011c5115de00085768f7300043dc4f9b8002423261cc001187137360008dcc9a4f00046934a11800228425c4c001171132660008c98830700040c14b5f80022d7a46dc00111b5229e00088a68ff700043fd4a33800228ca40ec001103936560008d9493fb00044fe41ad800206b24f7c00113dd266e000899a93ff00044ff448b8002122a385c0010e152dc60008b708f5b00043d641a18002068206bc00101ad3e4e0008fb8806300040184f7d80023ec27b9c2f906b22fd27b5c24915c53d8e3688be89ec31b440054f5f8b8e160a7a9c5430a0d3d3e3688fbe9e8f194c051829496832d043424f458a522b9227fc02b09fd3cde46886e495c315b45704401880237ba79ac35908593cce56e86e915e92d4600084fd16a200c2124c00104913cc608787c180021f02578c001042627fc2e68ef695d7026405a477395e22baa32ec3f10a25024e01d828503ea024c3b9865c940700040928a02820f041c0a64f2f84ba2d0a796c3c107d103e61e080f89ccb0d5c6fc48918c8a388a442c5ef0dc921663808ab290831c0c1de483f8dfe1f9a41dd06d0e3a2c52011c56708f900060008891108220fc011883a9083224430b8023110920ee30b884080470004448802310b2185c41d4891a0322242473c0a311cd2c5e58b8e9096cb2d9474b4d9f9b3e10cc7324f2786e60dc436382ff03a61cc45714f118496365a784c0d507393c1e36789c90a1e3a72782c6f70779399e1b7901c9b2702247de8ef71ae9222e65f8c468f0303145ea8398870b1b5c6c941bf83b2222a0c3c1bf070a0d8c3c0906b030d0f5604583d51ccd3bde37786cb09fb13f427d803087ab0f542c84ef586ae0ed2779cdef097a2b8a1b6c563091d04260e5836d02113bbe0718055054212b48194931817e034c274437986f224c2772c58915d93b8e2e685cf1d5d306e0098b82932b14fc29d899480bb01740218c1a947b149c5be4a01940e14a450048bd8b9a11ec28d48bb8086098c40c48b9917228f445e8529117528f62958543149522e645c8a3d0a6e291276fc39509160dca76ec0c908f215f42b787ad0d8a146a76dc5191645020e041829b21653b2e07884e895e31234578853111a933266a68cc916452bae24688ef15d6151c5b34ec78146194c2414df3843a37ca03cc07904d93b16717860a9d7f13e40964ebd8cf61b1456c41ab851e02340d549378582423c4ad4757810e0a3a10dc9370ea9014602885e50ead0846108821b00611dee07282c50ef607ba49bd08703e10de61bc893692573fec6c84675838619d21bcc37912550a9615482a51e1504160828dbe95872b0c6c986e49d6f1b7c5324eaf822204840184d59836a356273dce3d1cf51c2601c87089b47074c6d14d4588de35125c9c0df172502c604180b0963b03ac58e4a1f8056287a6a6c4a51a990bc607882f0957b1c0c55e4ea58e0616da709c7011c251a4607886909577058c55d4b8181b62e025e4c03517912ce62588b38964b14545924ea386a22d72706c4531c192a260758a888e1700a43854a0d8606283250fc019143d3a7602690009ab303746ac4e8d825a04c40278bec83e306f40f8406d8f361c9c0364b9785062e5a742c2691ea11c5625887149d070ec437e477182b21dc23ddc6bb0f7539fe372869f1989)) (q (ReplayFast.packedGroup 6 0x12cc4bd8a3115ea24e456e89970e962b3a44bc219043e081c1ea88e50ac20d5c2e386ed06961844178835520261b4427083bd1746235444b9001025e1aec01680fd081629846f28b190b362bf2178c35507aa0d5c171825d168636bc18c8dd10d7a1b1c40c801d0c42204c16782e105c609441788f7f11222dfa46aca3111a92bf647a8fe685e3138449882f11f36376a1eac35507aa2d0c71282fb15fa1c041db4afd87aa2d0c81d8357023e0f547128b43102627f481f8afd2049410e21286010a3540fe1ab83d506aa10b45a1855b1cca22445bf8c0ea07b1014519886687ab0d5c1ea87011ec52b9627284b71f360324572502589c20bc419243d5842608841aa835704ba368431086ed077a40ec37c83d50b0118963128834913737842c148979136317c44b4f2b8b0614740458248876f0b8c30a83b69bc7013c20543578fa60d5a691c31905f60eda633ceed1c7e0a147854b779a46378a595cc6707b127265a983e116550d2e1a589c896df2dbc5bb4c819b7e0ee25c5c967152632045c54a3d805a00740974357947a0d5c4729015070a2d544674d239e5210cc795492d94b624c481284e886af348c1ab8a3d207a24b41c2826911663b2479b503d84c6348a81dc35710823bd42ad8dbea073193c1f98bd89a4728f41ab9039125a40ec57e85231a4540ee1ab892d11a22b0a77bc6d117aa0be477b5039844228f480ac3850c41404e0fe82f71b590e5e37083969faf12cc7654f7f9b9a1e443054ee585ee1b841a0838f05ee1b847eb4e499352335c4e34e2f818202fc076839d1de9387e3028e1b87a63f9471749c98da2272270ac2b920252bbe5778ee515e536d607081ee9b6736cc21883c11b6a386c6278e1e9b67385470c8db30786313a1dbce49076d3dde454853513613d4625a85b69df328f41aa8590973f04ac03e483d8e06403a2c8cef90e0632440918b6b1df21b44117883d177e369430284f70b220f4c7a881fd062a24345be8a6513a204ec5cf483d8e0608bc6428f89107a37fc7bf86550866126c7bb4f898e0614442d883bd0772097418c892d0d921b1c17d810910263ec426083d9092a05ea7a8c7030256403c0524ef982463be4477cf510a8e14b44774f5191f614d45b346d989f21b642894ef986aa048c2b18d0b0bd2048c7c48f7f202a37fc020826304ae09a47258ef91e363d4481ac1f3000e318a80ac4331eee138448786d987e2405436c4f89884a18047c28f890c523ce253ac64f15651c363868b009393264c37089c892032404471497b92f63dda480ccd71201269653a8273134940ce4868ba103be25aa528c13b14a128f6581902f147a2d6a817cb5b1fb3141c2778b7c9e13335c5d64eb79d960ef252dc0d514b5385e0e98f091be136b618c804d1fb1342e6e18dac96df40145a949b3951e2dda4bdcdff08663dfa41ec5e30bc21f364bd83188f8f20f43e685330f8d22ae455853713652b665b78537120123a62a5853311d1284627a8a2d079215ba40fc3ad1421029e70b80a7103d20566c58ad9022204845c44225902a08946858319023e3ada79ac8b30dcd361e2ea86a58d4a14226bec087052930c632680871afa0a4a59dcd8716e230c406b4b3586b240bc3618bf4960f088479a492392462c1a56dcb3b0a662b6a56bcb3515ad40be368864d04320b64005811f052e385c05346138b76175430986aa9ea70c14798c3731b1e35d2693c02f05b208446934eb787e627f2516c4f5145a1302743cad91cfb049c08a8b889c2f193416f82909b5b08ac7c44d278c9a0a42691c385119d070606d81c0972f0be47984ac18dae3ada50fc0db172d22463768890934700b450f4105866e041205ec035017926560718e168aef1b442bb499385ee2b021bec29b06f9008607080209207021c69341c1807a240a0c2c1c1030924160728dac91b7191c69145298a522412002c2ab000914e64c985388b5b16b446d46198dfe18624c9c993132a15144d14e7584ba21026d7c04f103123b62a5853311d9364e13388e68f7f363c3df4b6b85aa0d544a78d0e967f3a6473a8e871cfa36bc14f81f303f620d225dcfdd08fe034c09b84ba83f707ec0f14385870a2a7e5998328870b18441c249a78d961cd428784069223329c488475ba05a32aa351cc89134d0e1630b83850dc20bdc120834d06820ddc59f875b1686082c091820714fa1a8a3adc2f70dc20d341208341068a073c3ad842d21da058c136475b869a1b8412082f706821d6c3c0c0c70f011d6e1a6821305ee1b841208341068a073c6fa8147023e046c368847513fe0eb46c983d106e61d6c3054a7d94fa2a7a59fc38505ee1b841a689ad84820d043d28344870b185c5188385135929f6299853f167d0e161c286e50a6614fc0918b3e935b185c51886eb0a66152c47846d9822e1f02351c8a50dca1a8c36b8a7d135a0d9c5b546a18dca1a8436c88bf1ea6291a7d1cfa3085940ae1ac89fd205513e61aa86c909f213dc3e0502d87de3ec2194c3850dcd08ee11d8204863f0c7c194418d817e0632815c8a700561f02739c355181536fe0ba8e731b7d3cc61ac8f3095fb0d647328b27039e2bf2745c2d51d9139ce07d81749bef3a2c0ad8df69a37072c39841d5872a0752475c5571ce63aba306c8eb0a76183252ac1950add247e37286a10db21b5448f8a55146d) (ReplayFast.packedGroup 6 0x27ae3428dc31f4d26ee125888089f30d5427c45af822e0d5424a88df0212086429189bb0b5e1ae436989eb1405291623888669407166c3e2838d142e08ac3728dc30d0a28247a649eb991a35147d744f989f204224ddc52312f7045c08482190b5e1b4c4aec6e5114121ae125833e8f8b09741da45af82120d5424a84f9862a25ec1c789ba892b018c30f810904321f1418a821f042613e4435849509fa16ba435c10904321f1410984f9140611944358315043e0d5436884950dde13f41da8e170dc626bc2b5449586aa07f427c8129021225740df849485933d947d28e5b1f4e0b247a549cf8b9a146a4c4c5cd0b01257627c81290abd1bce4ae857e89f321ac0848315043e0d5427c812f01fa26241b986f2931313e41aa81bf0abe04240fe8495892a24e61318ba28de724e43188df107691a563428f8689f3204c084821300c613e47d883ef0a261194409810904260d547d8806307de13e443583150432087c37189890d2a3f3c1eb8fdd0ade15ac0ca89628d2b0c5436886950d0a166c37183bd0f9a1bcc36583d70b9a37941158dc312963da47a682831cb926262328523119d228645089d0922f2e446398b5a917f2cbc5d58bb31c822d5a450c96b2066337c59848919b8639aa435c25d02111ef65c28c73169d11a623483d88d0b2e8448b8b908213018c084825f80ee097a084c0630c3e018c1aa831916860bec084826d0c2e2282084c0630882042224ac59b13d50426031810902520d5418c8b4303fa204c17d90210da206fc2af82cf0c2e090c17086c70d92125422583d8892b1b0c1e48685092a3a0c44846858d8e1b241ec886b1f35119630b806282130d542168319059e018c5a1861704a207f44e7801d0256157c5d181bf0abe0af436487bd117e2c5c0848e1714b6262423286848f7b1b1c364889b0df20ee40848e1714b615fc7ea87bc939f0d5418c8b431026018c40c83fd0c2e1b2415e85130a46233c3438bba8d43273c5d646858d42370c3428b5918e62e3a50bc6451135279e7b18178937b2e2c52f49b98c0e09b24bdc341048b09141da493994b60ed2450ce4707690dee37686f1063a0dec70a8bb08e1712d427246d98a222b4a1fcc8a107e726a42a088a8813700b4205406386aa026c031811b024a01f406080bf05c20ed4131839d968610b41ce409b8136018c08d81290ac1026e04d87d300c60d54605870b0db217941f983f920411b66385806302360d5404d804f0fa6188446f88130db2408c49c897b079b0f34016802f207925ee80a890c92731f4c03183550236188446f892d83fa2e8a480c9011211225e72489cc8ee738b46cd8e3686af1b4408981250626081470d409b80c639cc04d83550fa61384327822117b1026e031811b0fa60d5c310835500c6237c40990230b9207f4094870311a2138449887730496086404d8179202a24b458b8a4514ae292c5478ade81371be423883250942026c33947738e0613841aa86f91fea10b4364877309420f6404d84b309d11dce49884e1005a11bc64f8d5486af018c73980630e1604a408d88e5082632147a787d30c420d5446f87c5204618842e483551d6e0d5c25984b70d761b2478883188e17018c73987d309c1018e1aa80628d2b0be41b9900b1ae90d2e67e81e3053a3d9a11fc4f71f61018e11f812300c62e7c05d8117069600bc17d87c0869708fc0918063173e02fc17080bb076a03047d8834b073a098c216434b847e048c0318b9f05c20ef405d84f9107a158c28983f50de61f4c36882f70e161882031c6d106960bc40314635942e0e1c2c8ca41067d0ede32284a080c70d2c11f86d1076e013c6d08591022e2d0c18c88130d7a0bec03190171466160437c83bd0c42368437682510c1619c45c646038c0609b22c8c3b7047e0d2c09182210ee6204c1098fb1079213e4310825d0dda1b4418a85fb129e2a021dbc34b047e36841db83191ba21b24310851306320bec5a188131f621af436486ed0246158c711893920860f6431a860a876f08fc09182210ee6204c27c8513047e048c73a8562869708fc5b5834b0e06225c5a183190f8a1b0c17d8e231f6216441f89017076e19522c8c97b112e09b41a5823f06321b0c71186950d92144c2918b431f122efc1c28adf0b222ee24bdc34b12731c0c12883bc91df1aec36086c504961dfa46fc2411dc91f165ea87c4912f39d41a547738c42092c772434b86960c643618773178a1c044de4773847e0d2c18c82fb02562dac5a1842d0f8a3ec4361812303fa1dcc28883c9202e0fc47ee8655015a1d2c64290150f9a294c1d8825111232c5c5d188be8f9b26e44c389c113622c2448e4773869622443e6823e86af138475b849509660f621a5c7d306960e14581823f02461d2c1c283568e971d2c3b94891847e048c2b1474b891a23ba1abcef9177108fe11f83550e961b4418c86c700860d5c37686bd20022d0c2168e2f13ce204c17d805d112211c423b84e4912308fc1aa874b06321b1c1ab85810df232423a5c263047d0f560458471205508fe1ab86d1047e0bc63808be8847f0f541aa8357047e0bc46d78dd10c410d2e110862085e30884310823f85e20f541aa83570dda171c1a5874b085a09b411f86031ebe191446f8b7f07391d2e10c83d506ae171c376834b0c2223942b08355112e224441e840509ca))) (q (q (ReplayFast.packedGroup 6 0xbe437886d106e63d6c0e5839b033603543e78b8290531fcc1d4481b91ca0ca45178f6c8fb73e5479f86291f311e665a9836714ed1d3e1948a2e8abb1bb43a74469945e370c7b843a980c607f41ca832906f328bc121432f8b021be42db419d8b6e1e640ce42439ac224320cecb7f09ca035457240ed80c603b405d8bd50f022b2c07fcc770fb6358440d882881db018c076819d0aba03b60768bf5151a0bec7d880ff0d92090a09fc48f1fb903fe0768bf505f63ec42888bf504321b2454686c709c203fc0b740ed81da04fc0a5c2f91f4504fe076813f1176052a0cec87d1439052e031839503fa2e8c462887d113e3b5a09fc55d01db018c19480ed05f20dcc72283bd02ee03045cf85631746227447d8951119503b62b18063072a03b41948117027e24846b3814b17462314454889d118623ec465890904e60784761413f827e018c53c819d06431b443c5419d872a0b9c0ce832f064206941bc42a78caa1c146b2413f827e084c7d885630426087c7be8242827f0c6436482fb1f6204fc121c51307e213820eac8c5065222a444e890b11f6232c0f083a8827f29e418c82fb1f620c6428882fb027e09b40ea82430182442a0eac3190d8e1b0c36480630da226e41ec87051302138209fc6c90a221b1c07fc4e11fae11a476540ed80c603fc5fa821905f203b454681d501fe2fd417d8fb10432191c812829081db2b2c02080ed051d03fe07f821f042604fc03181fd109227f401880fd10fa15941b98395054d2126016812e854f098c5d1825d04961f4a09fc0ff04c61bb415380ff043e084c7d885cd1efa1b4409f82f90d9620e630a86e2827f03fc109821f1f6200b47be80630972053c09f47cd8dda0fc47a28ab2854f03fc109821f1f620a9c17c802d1efa1f3423d8a5512c62d423e9c9e5162e22da3e6c02d1262066a153c06304c60a9a25cc02d09710a9e016814f054e04fa3aec8c511ea227c76c413f872a1d2c2b18ba3118a04fa283c0d1017e0ba20cdc19b06e50ef651d875d06e903fe0318319085a1b1c1ca80ff103236bc02183bd0c82160456f856510fa07f42128ba3118a3e3c232ce0908663e421dec0ff1032010c031842d03ab0e540fe855d10fa2e8c462813f1cb2138209fc59b11ea3e5a084c2e918b103fe18c80ff202e374207fc31901fe10b417d8fb1054e067c09586c700c60424320858108ee11c40fe859b03aa04fc05683950ac60ef2084c3190256042427043bd95be1d2c52989e513161f3473f898c873b23142cd88f51edd0e1e6448bfd175d0d560478506854f11ec7ee41098d8e29144fe406380c60d54084807b054e1564732884102ea0b3c0e7825d07390a9e1aa82a7085a0e1c3e9438b9b861a0c5db8c8917550a9e153846500c60ef430f838a8e2735145248030877b0ef408487d316e6081c153811b16aa048c08f83850bde1b9441c82d32056351438943bd80c6187c1de86850b360a9c1aa84650456204e6e18f8a877b04241538123070a17bc1de47d388ca1f4c1538f3507170e2c5dd47df8c1a233a389cc890bb61c4c5fe83e716991f166448bac877b1834372438b9b861a0a153c355077a10b41538387870e1f12153c063054e0d541de8109071301ec6df82f906ea30ac0ba42a7877a2f540848b970b9a00bc5838123023e018c29187df1dea0e2c1c486170dc63bdc4cd8885054d1f7e1de835504ba10b21dec0630c3e04241aa87df021e2dcc1098063023e204c01880c70c2e09741de48399092213443c852510bd0ef61de87ed0df216ba409c10906aa1f7c03186170b9a204c1de8ef50df20e3444d48139e5e1f7e08487d302360d543ef90310fbe0c54084811f102640ac37680630da21be44c48b05135d1f7e084881300c601ec1aa87df1902042408f881320563fd43ef86c90a46401c70b9029180e20e45c88b7d174225ac5848a9a9073018c30b88ce8fbf042408f902b0b9a018c37c858107aa185c754889a897311ec5bc44958972146a084c35502121c0c24a83bc8d43185c79a46959122274224ac25d092913e62858b5a892b0424381806306aa1b447fa8b73085a1b2436186bd0d8e0bec41c875b092a400403b84f916e6018c1aa86171a4513e60848355085a2dcc41c87031fde11440314495907a210416a8df910823f3460781cb0362127c65b410980c6187c08442c997722cc45ad879f17590a9e5c88b31175a0a9c5ad42458b361a52084c495048a04a40df855f06aa237c089810910d61a8411584f903460e7c043808b019237c43fb825d05921f7c43244f982121254122811302520d5446f80630abe06fc435838f0d4208641c68221133613e41228355092a237c09481bf11091a86109838d043e08843508213043e0d543f68faf10fe166c442869490ff22f43d88b5090d70d543e246a1849229242d786450d422134421886f054e21fa350c6e50daa22222d7c5cd1e563f9433e44f9917e370c4e886a116dd09160848219092a09141aa83151b5a264c07e810109f20e341c781bf0abe237c379859b0b5e0d1435c86d312ba285c11586e513d516be125810889f30d544358108848b13e424a838702120d54122863489f30d5424a8109062a018c36885af09f223bc80844f980c616bc08b8355092a237c084821f0442084c27c86bb12f6144c1ed83ef006222244f48caf10fd) (ReplayFast.packedGroup 6 0x1b0c36880a700e6002c04784cf0c41023e03b80ff0432048c5fa86c300e63d3c08f8d6d205635141948bad0c2e2b7c5ad83e5011d01ce05380ff00ee2cd407f821904fe018c1ca807702aa0c2421c842f00f60ea41948a2f0c2e01ca27cc3cf0b0110e607f80770246018c1ca840515be052c19481a90c42086408f8155061217a427c84391df913e66f5828e887309fc68b8e4f1e7a00ec0fa820d0eb217ac836871f087220dc790824f1c090ea603b80ff0432047c46d43679a3a0a42053c0ff00ee048c5fa82fb00c60e5408f80a7117e0ea430f8adf06ce018c0a543a981fe029c5fa86c300c61c147a743678652156c468859b0d0a3e5a0a5c8cd10ae1a4c6a040a780ee03fc10c827f00c60e5408f81550612052c19480a7145e1384217807b06ce01ce6e1822b1e02382c01b80730e3e17ac10681f51e850d9e03b80ff0432047c05382f38c2e13820d4c8b711762d220a5c0ff151a03fc3238bf50d86018c3828c8481ff06a430d81a901fe13540a541a980ee03fc031811f03520ea419482f3044240e4517831920560bac447882506ce200a179c07701fe06a41d482f300c60f561948dc313a22eec3548acc8753048c08f83d50fea40ac2e6886685e7018c03b81a907520ca4517861705e6048c1948a2f15be13e41038c8913662d4a27cc31905d614e43cc43a9823e0f542e38866835301dc0318395023e052c1108319021e1b1c17d8819065228bc30887a68297052c5d68ca714b1052e03b812302960ca45dc8b5b1bd22cc20a5c14b00ee048c1d482070bb6175c5fe869f0d4e19dc37281a913690ea603b814b023e048c18c82eb09f20ea43508d870353140c1f381a9180219dc6538a36835306a433b86dd14710ea648f8916829701dc09180630296185c1948a2f15be22dc6e7831905d6361c3cc414b8c2e01dc0918adf02960ea227cc6c905fa22420a5c20702961a8429f86e90bb50ea603184f915be01dc091811f0632043c364889107521a8429f86e9011f023c28446a1948e329c5ad4693945e14fc4da43a9880a2b7c1ca83a9145e22dc7c7414b829622dc2ed44f980ee03fc2ac8adf0aaa148c1d488b709f114e61f28d8686ab176c5fe869281ff018c1ca807706aa084c10f80ff0a720ca451788bf0d4114e607f80770a720d5410f821307aa191443385cd0b8e229c08780c70c3e16ba350c6850b3628247a042f39516295c5d382f310f103fe1aa80ff0a72088410386a10c2e217e5d685db17fa19da350c6a10a730d5410f82210426081c03180ff00ee2b7c42f8a2f0a72222445288bf8e26351401288a6914b26f45d68a2716b522261aa853910be018c51780ff04422b7c1ca8405111223443ebcf8f0fae3cfa3e2cbfd18b62eba29cc7c50a71217e29c8615116603fc79b47c58dda0c8229cc06306aa088410f8213040e01dc1948a2f0a72138408787130f8a26f23ebc9c9116e22ec4d2453986aa01dc270821f04260f5443385cd121e229a1aac5390c3e14e4031839506520d5451786170f4f370c1158a091e850d561948063145e03fc03b835506321b1c364811f021e0e543eb8891015a166c3428f971ca6270c598809112d514e61aa831905f61b1c1758077023e043c03180ff072a217c30d8adf114a28bc3d387990a721c4c4de887911a2350229cc405015a22ec77e8e4f1f1e14e479e48bb87c20f9459047a780c628bc56f811f021e0e543d387d714662eb445b88d11f1d22de1f183e51615229630a88b312221b9242fc31905f61b1c1758077023e043c07f8063072a0ca4517885f103213843898611207226f46e1822b114e3d0c139c80304e6209242fc063145e2b7c42f879909c21c4c78489bc8a730a1429c485f8fae13821aac31900ee047c08780ff0a460bec36382eb0d92018c5618a2f10be1c4c3eb83550f31217e0318a2f072a02b442f88a511223f643cc48a58d0a166c7298ed9034a25aa448cb79011611ec815488981fe156a43cca8b06ce271a3ccc7991351217e1b48a87125e254453648199ba2190c51985808faf0f5443343a982961b946658b4a829739fc6a08b0c81ff048c03b40ed991a12e47d8407781fe052c1d480ed01fe217c10c881900ee018c3eb485f81da187c03180ff10be081c1108879065240bc3d488c718aa275243cc8cd145e277c452486b9bee3db242fc85f075121964ef88ce90bf018c07680ff103201dc3ebc39503fa1d3c6b0475d83be077455c475b81a239121fec1bf1ed9090e7be875a81ff03fc0768243043e084c131855303fa2e8c1fe8f7d06521f5a1fec5530896144a1cec6c50fda3df207fc0ed0c3e090c131839d0486087c10980ed00c60c5408b80ff17aa3ec47be865d07de2fb40cd80bf128d03fe08b839501fe3ec41f78bed029e166c5d1875c873b1144076424381da0c6436482fb04860ff41ce875b018a03246468d6d154121362278512909323ec0f088ca87fb0c6417d86c901da018c1ce8cab0eb602ec06384db0c2e113c084439d81da0c64121845500c610b41ca80ff07fa2fb4496839c81ff0e5407f424381da07f4031842d072a0ca45178457048503b653c80ec905314d42a589b11622309c4a640ed81da0ea23e7c8a911b2309c44e43a986522432076c3a901da0be41de8ba281db15841d486f10da21e2c41483a901da16c40318861022e)) (q (ReplayFast.packedGroup 6 0xe5408b8329145e16bc07f814f005e1e4417d849b093a243414b83810a6a3ddc5bd8fad155d02b6031807306b20544133826104aa02f4095811706262f541d681e3040a0ca4095811717aa1bc41de85e90da20c2418c83db015a2b7c5bf8109033607e47e8865504fe243419381a7167d0c9e5be82a982762992056c75f015a1f3c4e882a910522a72154c7731a560a1c57f41e380c601cc1ac815104ce098412a8313017a04ac08b8bd5075a081407f41a78a6a2df207fc23f0cba3ec2003c2a9000d02f605e839515be052c1bc82fb147a1e4205ec3791c560c4c368830917aa0ef41aa8adf03c606a46f5810906e605dc47280ff1e523d747088f031d3e395c19381a70179078e1aa8adf077a0de451e85e9090e0e2c480841304fe39c432985b3052e011c58e8f9f11ca36946958aff16ee07cc14e81e30ec632fc2f588351b663842209cadf077a0dcc7cf8047087234ac3b98aff050e225a003cd2b0ee62bfc0f9800703c50e2e1bc8adf077a1bc43af86451fa2104c1c5890d087315045ad44139baa38c45a8438b95be28f47ed85fb1502327c1c088ff1a82238a1c0cd2b0ee62bfc14389d086ab28c446e86ea82a30544310420d86aa2eb20eac84911390546039826b0bd201cc031870506b21b44133826104aa13840ea81511ce21c1436885e903aa054417c855d0e0a39ec43e856506520dcc7cf804714a6225c4cb415190fa1594209870506120e5456f8151034632141948a2f1e463d5c77f8e09017a127c7284151872a052c7918f571dae3bfc704829d03e600dc0f1876320da001c2f5871d1ca20834304827f02ae359c0a88e9883ab04a438286d103aa1bc417c8ab3022e15742b1849b0de2144c5f686bb0336034c55b8ec483ab1c141ca81d51e9e1d3c17341d58ac60e5419481d5145e1d2c0fe8e6e86f328f46f140778b9e01da1b3c32913a20ca45dc8a9b159a0e04532431982562d7a17dc31905f6119218ccf8d1c0a10d47c742fd93f62c9a17dc4370862381a07fc56111ca3e3a03bc0ff1e5501ce03b822506ce01dc26a80770c3e01ca047c7f709fa15fa039c36700e61b4403b8e0f05f6088410c811b00c60e541948a2f0252023a17dc063072a01cc1b386d100ee383c194811b0dfe0c6409486c3055e002c3f38a2f0c3e023e2028adf0ac223943eb407786ce023c267807300ee0be45fa842d05f6046c11083670652243436883bd0caa098c3788f5b17450bee03b86f105f21b440398bd5204610e437189af00c60dbc28189ce8213218429c84e481f3367c731408f80ee10b411084390c4101de21c80770456018c194839508d101de03980770252044c18c82210236018c21c8367029e023c81187f501f1023e089811b0dc604a418c8221043e081c37686d100521cd4578838b011e2eb40848bfd0a5104265fe87bc81f303e41ca8263021221ac432890c821303e41ca85231ac2247c48640f9945e22cc51788571a26231203bc07302360c5403984390d8e1fb481180771ba2190c1e48580811f277c48f407780ee191c04782691a1d023e039843902520bf40a78063072a21941bc40778872188403986c70fda408c17d8063011e115445e82f300ed023e03984390c4210bc09482fd029e018c1ca808f10ca28bc0848457089e111c134825701f214a446388b90f5227545b282bf0d5217d4787410980c610e403981290c42219451782fd029e0e54228886b1219023e039836708721b1c3f690230c42133c17e801d05f6018c17980a900ee113c223808f097a19f40688d5480ef01dc08482b704d910e6039843905f204a4216811b0c2207f419489610c2e098c4728561174623fc47188f312fa235221cc073023610e22d7c329112914261948a64887301cc30b806302520e542b0881a86cf01cc36883670de22f5417c902317ea05e42e684390a1219042428839135d14e606a8d888a130d9c216824b04c6097403982f917ea05e45ea902308720c9408d812900c6157c0df8ea90a1221844a3839a8a130ef45d187d2887310e41b382f900c6187c30b836f0a071db415c8d88887301cc1b382f917ea018c36884390d16279a21cc7051cf613821fec6bb0d720f621d4c2211ba10e2e3228ab520460e262e68a4486cf018c1ca8329145e01cc08d80730252157c1fe42f38182030c33e40ff8456092431980c70b5d023e36486c707b21fb4811407785660ba2039c07317aa01dc5cb802d01fe054c047842d04c605d2047c08f00e601dc2168207160e048c2ac8329175a2c0c62f8b5a811f023c0398bd500ee2e5c03180ff005a0be40cd84fb0ad6168c06a8e4481ff01cc031875a811f023c0398bd500ee2e5c01682f900c611bc72280d10335023e03b8073011e03fc2ac838881ff03fc03982f90de21b445ea8077172e0f4c3028bbe81ff03fc03982258de20c8207fc073085a098c03b8b070246023c7b9811f17aa2e5c17c86d10c42172407f8b7f164d03fe202802d005e1bc407f83d91eb62dfc32a847b033503fe27e8b7f0335023e047861f00e601dc091842d04c6156c4aa8b26814f11ec1ec408f85e6018c03b8073160e3dcc08f842d040e2f545cb802d05f21b4404786e315e20ca41c5408f8e0a00b417c86f10da2066c4b980d101a619f437189af139d01ce03b80ff00e6047c10c82250ca20d9a039c0ff17ea) (q (ReplayFast.packedGroup 6 0x1cc59981230256045c03182a900d6086410980ad84862282035c1dd00e62ccc376806301da048c1658641179a1a142cd81fb0ac61d2c03580ad1dd50b2e0ee80731fee188215fc23d113508fe3e28bfd174908ee25d89af1fb9089644787e5104a200c421882310dd07ee46588a911b222743d788fa80d7263c49a8aa500d6337a076ca9f01d9066e46d80471bf503b6076861101da3fdc79a40ed83f6185407640f992c615aa076c88503f603e4291812301da066c26d87c7057e08ec109821f1efa144c1ed8caf199e23b457b419b81f22214091831f047e16e440b823a81f303b411d820703f6187c112888481db08ec109819b01da0c6409480f883f30aa4165419b864208ec10f821303f61904376832905ee0c6c0cd8313063204a41ce894b01da2f547d88bcd022e0cac30f848d0ac60cbc1c9826303f10cbe2c8837483f31c3c6ba82e681db08ec109821f06320e74094832103f619043768063065e2f34076848d03f10cbe30f81fa865719047958b5108f6295433685a2864f1ee42c1432182460c6217dc61f0bde0bea18cc5ef03f6187c17d40a789fa029a18bc3930cc10c4e125823a85f729f437242e78b36163a161c2c311020cfc0e88a6909810b2e1248a4500610b0e69a89190afd078e0f1884a84772dcc194407980f2035a0fdc23b000e066c031821903f600940628781137507ee10c821f0426081c375823b03f63df43e183db205a176c15fc8e911a50aa606287810fda05341a1423f8a922d8c7db88f88477048c0fdc6eb000e0bdc0cd86d10c1e1b8412083850dda171c3bf8063070a1bb412086e10da2171c50682f7068227cc0e7811b0f0207ec4ff861707a608ec30586570d0507ee17b834100c610b487681fa84772ba456d42258d462b5a10ccb73000d07ee1a285f704d907e637286d512ca2a445c389071c862b120f3c6171d89078e3628ab083bb0d34003419b869a0ca207ccbd502563ec432287cc815b079c0ee8956800f02b40cd8329000e03e40f18a8d1411078e54d8fab14c9069e4288bb4833b1d7403581e712ad066e3768321000d049630f88e4815b0894003406b91961d7449a400786522eec031806b065202b4003822106ce19440d340ad81f201ac19480ad1b861aa40cd89d081f3018c1948acc815b1844003406b824a018c035807304ce03e45178acd18aa02b44e84125977603e600386111e6901ae00383a90442013c03185c105f206741ed87ab0c3a184403983591e6a03e4519803107ea0f2c5ad8a3d111a01aa07cc3db022e040407e8ffb16b62984035c975147d001e1948bbb024a018c035832900e6370c0f18395145e08ac00380f904323c0413f842f061207e4133825504d63d647928e0b058600dc312807083f3018c1848ac7157e18bc133826b1eb216f470540f9865203e20f1c063024a01ac1ea819b84320be403187bf06e60304165816f051e06bc3f5406b80d6018c0cd82190c8e078c0d3ca9b159a30d4532419b80d6018c0f180f9945e1f2a035c1a700d604a40f18b5b00c6078c5d680070da2066c07c8e3c83c7049479a41a785f2018c10c875f05961efa0cec205046e1efa035c2f917aa1bb4092800700e60d6403186d104c209540358117025609241028f7d13c501ae03584cf1e6a2d6c5d6819b96620f9c35287ee80d7227c79a89d1177601ac56641518e0a1572092c617000d044e5be890d16b614ac81741098b32035a07cc4cf0e09001e0038620815b191c687400780e609ac07c8219000e02b403981291b26101207cc007015a01cc1ac806304ce09843688313025204946f1840507960f2452783cd0bf6158447281fd065203e41ca8a2f0fb6283c4e640f9865226640ce88fe800f02b4031807301f20ca410c827f025217a4184826704aa239c003839515be28bc0d48e051dfa3c847aa883503e60a740fd400780e602b407c81510432099c473825500c60ca40898125062604a42f483590da21bc45ea83bd12d238a411d856111ca387c0848b7f16060dd459682fb16ee001c4804151900a191c2e3821904ce0a5c4738099193e2dfc3398484829703c43b0836e81f302b4039831300c6052c194812906b2099c12a8b0301f20e542d78a2f1c521584173831703360bea07cc3bd02a20ca448080f9033b0cac57f8bab157e0afc4e3419b8c0a0d5a0a8c3290a460cac5d6414b815a01cc189806302522b7c37683590da2099c0a883950ac2066c0a582fa833718147da4151877a15844728ac3121a27445dd8acd057e2bfa07fc6d10de23d6a07cc3f30a822d5c7d68aaa815b02b4039806306b20c4c2b0851103fa03e41ca8adf065228bc17380ff0bfa181428640f980e60d6405680630ac207f4288811702560c4c3788bd5075a1434302832901f22b7a07fc0bd1d2a36a42198e9681f3243407f80f912d6077456640ff865202f65be82a9121902b6039825504c2099c0a8835900c602f4056839515be03fc1948a2f033600bc3bb81a68337018c056839500e60d640a8826104aa0c4c13380bd01fe066c1948a2f05ce2ee408b814f15be04ac3688e1f05f6143c519890d0bf637ac40887db15323dda0cdc409027e2b7c1ca819d033600bc3bb8329145e069e6d282fa833b022c06280c90b4a0cba0cdc6ed0256045c368823f1f620c642fd83c9090a1be40ce40ff95be) (ReplayFast.packedGroup 6 0x8fe06980d1071e08fc37c83b8847f19f428e847d0b9a226a0c8c5312019063616182d505c232da053c47707de108a03bc077014e0e3c36782f106aa049c0c88249031a049c1c78355032209241c6831908f208fc06b4319929e160211fc6cf05e2403c37c889a831b0e3c0c1847917061ec428d40a7871e0ddc65d86ed0dc209042e38a5d05d60d540bb8369153501de27a86cf05e2029c093823f00ed029e0538b5d05aa0632053c6cf05e2174411f812b0c420d5419f8343024e0644053423f84821b846b8823f13da29042bf40ed81da08e419f838d071e266a03bc64500ee37b213ec27d0e06374c18c81f88453191427c847107b1029e11c803104520fbc64e80a683f31c0c4208df9201e0b3c1c7810903f101de530819100ed0db636286c90efd04ae520812b06a903b6093811501da00c21b3c24f024e36521a8c30301f60d421adc4250f2a12821accb3107ce2d6a1abc14902e90c7e18f803086ab13d43794351848227ca1a6c94112450ce64f980fb13950cbe3398c3a8657005c014840b15690c961f8832508e22caa18bcc8914410bee7f08b5e85933afc80842a785b202d2114ca4d062d086607d896c841b0b246b441fb8ff60dca084c4f5021107e665b81f92039079e7dc88ea81d31d7c6fd8389010e028424585ad0a7203a20eec00718d62be4373413f83ce185c09f81dd0dd5079e37581e70a5e40645ba41e7827e40645cc413f8652086438182a7069e2d0c09f807b0ab205d40a481e7157a07ec26e84b51f360ce41678b4483cf31ac50086ea827f0ca409f8219045208340f3422994fa1baa10cc21906522d0c10988b115b208a211fc34f048235c44df9108843304fc194821304320bec30b860e84330cac1948b43043208fc3e488ab045108fe1a78553015625e445a8a07047e14dc725421984321baa17dc34f05aa0bec679826c85f70b5431d828e827f0ca410982e30c2a282c1978ea30c3e0bec55e8555099a04fc2d2432f8c2a187c2f782190dc90c8603d83208657001c63588ad0dd50c8607784e4863f009c69343198d9e1572127c4f70cb900263768df501a61bc41ca82410cfe00241279041045d0c5e3fb8b508627030c76e42f981c60df2074c0e912050b262198d5c858703f451a42a983661672084cc7b08d60422153c3511ba509f636789a08487191c5718d8f0ce6226a11fc927012227da11dca331ff9088605f818b18e206c210fc1971421086610c85370a66235a10cc8af11e1084e308860e83bb24540ee8af283f33f7c0fc420d957a03c438541fb957a3f743a041f9935635520f3c351108107762998b6882570744260411f8c861bb43668fcc82370b5405941178e060d6c2ac807b1901044e13e8836821f0a7c1d0877a81f3114475240ad86e6363c23340738c9a2cea005c00b163501ae67a8b4880c72e544af81e1157d002e2928b10800f018c005806b0de22f5417c8007069a1b8412089f316e603ec109821f139615dc08d823f1e6101ae0ee800b00c61b44035800705ee1b8412089f3072e05243c08df5073211d406a82b903cd01ae0ee800b000e0bdc37089ac8017002c003834d16662f5403586d100e6150c05689c5204605e43478324815b001c1a6800b00e601ac2a18b73043e084c17c8bd51e620dcc6c784fd01fa1f0423780f88017002c05640ed89fa11bc2b589d312c5002e094800b015b01cc076806b09aa3124817400b80e601ac36882190426087c08b80ad0dde002c38940ad80e601ac30f84d50246001c1a680ed0e96158c122407381da01cc10c820704420e1c5d6407380d6191407680730226043c08f80770fda2914815407380d6001c1a680630246045c09581f904262dca035c06b03ba03b4161807280d704a4056806b03ba10b411d8221040e03b416440ad83ba01ac21680ad05f22fd411d822100e60c5c076806302461c3c10682430c3e07ec1b6856317462e0c73c8b9e8487018c03581dd015a10b417c8bf504420a9a106c1dd00d610b45ea8221043e084c10380ed0486083211dc06b015a0774216821f04420be45ea86d104760aa43208313172e043c23d8af11e5619b430f840508560ff2189c1dd0552018c368806b1c1e10b411d80ed05f22fd46d6855f127207ea154c23b03ba01ac216821f17aa084c05682f91f422e5c087887f0fe508ee0ee806b085a087c5ea8213015a13f436881171f6208ec707832a847702b40ee806b085a087c5ea82131f62048c08b82f900e621fc125832e834f172c4e040ad80d60be4798406b81da01ac37781dd00e60bdc36882a9015a08ec10c82070442217a056c0ed034e086430e820710be069c03586bb05520c4c00e802f156203b40ee80731666048c0564313884e11fc4a480d3026e15fa154c1dd00e63fdc035831301da0aa2189c07309ea323425c811713fe2dca0d3c1a701da0774039812305873fdc154423f89fa1e044f641a781da08fc4728561034e10141658a3d08523e742858b3d169e105c56e423f80d6018c0ee8073022e3f740d3813f06da086412584f50586034409b85b10afd069e0ee8ff700e501ae0d38219044203b40358bad040e08fa0d3c0ed00d607740398b33044a048c0958219042602b4076821904422eb459881a716050b2e0d48f3280d7077403980ed1fee01ac154c219040e217a035c0ed03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x368c78e800f1cee08060b3870e80bf03bc05f8270800303bc6ee80eb1c7e00d406c8001045e3c74100887300be01bc141c155221a395202fc2011e2e12b41178f1d01e23c3415080ef1bba01540758e3f00fe3aec06c871d00be18e40da8eac8403080478d822f1e3a000478a80f11e1a0a840778ddd00aa03ac71f80351d7610fc14184251e3212a424486691d5a017c41b422f84023c6c00080f11e1a0a840778ddd00aa03ac71f803500fe3aec06c80bf095e06ec42a866508a208bc4398bfb050703bc06180bf02aa1ed472a422f9bba09c45c0420180023c540788f0d054203bc6ee805501d638fc01a807f1d76036421b8dcb0e3a080478e84af037618e2100c0f101de03ac71f8ebb00023c546ee8035086e372c38f89b71e1a017c75681a50359017e38f89b70e3a000478a80f11e1a0a840778ddd00aa03ac71f803500fe3aec06c805f0c7206dc73b809709123c6458f81a3035b287c7854097812e040e1418f0a80bf02fc06080bb095a12a478b8f1919da15ec0d68fec800303c478682a101de377402a80eb1c7e00d403f8ebb01b23344669843b1e2e12b41178f1b086a372c38e871f0e4a241431c89b70efa3c4c0dd81b5036e3c747568e7700023bb40bf828700bd000608180bf01761edc082833d18721cd41008fe3000215e427f422f88763c5c25680f11e1a0a840778ddd01d638fc01a807f01b202fc1178bfb04e305543878e54845f3aec0dd8f1d0b6239e210ec1930671046e0e8896281671a0c58040678ca21b0437686b70d7e1b0c37786110c36087411582bf0012019c138829704d2099c11740098d861adc378811b016637d41ca800904ce42fa1a1c1b90c710ce679387e8865b0e9415e8a6b11cd0c9e10e8f4686070d3c5fc42bf8d9a15a437a86ca85471794202428d8786122462789d9012908de2888a6e840708dc10187be8037006c5ce41838ace166a03cc18300f109e61a78ffe84bf1b9c36b8aec848b308462a423f865a0d72005c00b161508ce02d8085094a42ca10cc29d0821084e194868483f320741ba41f786e61b1c6f741918d6a0dca0c6c659168104fe104800713ad032e261828d1fa1026e53e8aa68107037c041400fa0de418428f84ab001e032a00cc019013504ae25784ad1f0103b602089ab12b1029e25b867c803f018430e806104260d3c03080a7003e15846058130803f0d3c03080a7003e20f456540a7869e158c3a586110c3613841228d0b0b8237b200fc34f00c2029c0768db70c22186c00f8327015604fc12e85df0bc62d740fc812a827f0d3c308861b003e02ac13682cf031a1704321889a814f018430e824100c2029c2b088e50c36183c1a782411a16170432182be814f029c120860e814f0904030834f01da36dc053813f00c106361158dc31e763bec1198e4c827f0d3c6db8241047a186c128824b16ba0c9c055813f0bc217740fc8de10d2904fe6e8812b84561a52076c563042a186c27040a79786007a030c1f700c20c0c1c6838f1f2501860fb825f00c101de22b884c80c307dc30b834f073e0c6c13c8077037e157c6ff81310346029c1c7870f1da6018474840a782620cfc520821880ef0a8c0fb8279069e1b3c19a863502560ec416a82e3071e0644559870f15f6060c09f80ed0caa029c7d983450da61b9c1a78077175904fe167899b031904ae1a782e105c60b5419f8a410e1e04ac07d80d303a23f5409f8127036202a48088523085e111416c8e011daa3c747c58f8101c2001209fc23f025a013409f8451202109e612882a2847f0d3c1618279047d0a8e0fb834f05460e3c387860f121a11445d143358d760db2192c60f1b85064609b835503ba064216cc6eb0d090b0e115859b0d0a204a151c34f076909e61a782c283ef0c941a782a30dc207dc30a8241071e0e3419a82e105b20ce457d824d04f2182a19cc325071e1c3a151c2a303ed0cd61a7884085470d3c1518840864b07dc181c70319c90b9e78b84ab1e390a8e171862084670a144e841f7869e0e7c2b1874b03ee068c119838f05ce18842f482410546010438789f306062564093807d05c2098c38b42a3869e3b4c19a8f1b1bfe0c9407081831e72128c1514335836e06d47488a411d650c9618d870f14350b9e1a78bc284670d3c11941f78e96158c1a782e70082392c19285e904823c6c1a7839f06363ce40fb87110ef22e4c742423384662f42173c74b0ac60d3c173832597861882173c233071e0d3c105831b06a21c3c09b812d1d1a011c1734233869e090478d85e9073e0c6c7b68d71046629043b38eb306fe3ce2139c273111d0186460800300c1085e32885c5042e15a213ec211051d007e3818dd31bf209f400f41f98e1e0c9200fc1f91b86007c53a43278c22305c29e8429064e370c1158b0316fa2ed450484171e910c9e32785c111360c94068870e864b0afc75a889a84ef2ee450482771769088e30885c107fe205443882231efa0c947574215849e3af410a867a83bf077c8044319835e02d2178c6e106710b662e3867301ae125430542d785fe0b6432680b506de0dcc04c839305e20c9a121c2ff06de0dcc1c882f104860b5c57542f18b9a063c1248211013e37ea161c2c3071e191417882bf0686094419a42f181a2126444d42c3871e034c30a83b50c2e3b2a0c8c685174225ac486819116f9) (ReplayFast.packedGroup 6 0x139c6688cd30f15025e0428001012e125c3f54097819a025c09a8ddd00f604e209ac0cd085e38fc02f8b810e4a1df404284b1000204d4776818709ce121c6338c7c830f1a0434d868d1e1a3c7c150895a826b033402f80850962025c000804d085e001c30e861f026a139c0158487044e09fc63e4085819a02140c340d981f6001c6cc4085812e0bdc0998ddd05e63c5478c83c3019a10bc02f84411e2e12940428e3f170212240d6871d0a2a18dc78e8461096a07444c140859e3203342208f17094a0bcc78a8001012e0bdc0998ddd00720154042842f010e03640d181af1d763ab40708dcb0e1206d438e8f1d0c7212d40e8829901ad0366023809705ee03ec06c42f79e320bcc78a80cd085e39dc228844108aa3c6c78b8ddd0a3200e4591879b0e4e372c75d42f388960332099c0fb0086058c09942f18fd638fa0a1c1711595033606680970ab5033604b88d11e3501160b8804480db377402f849d1c7e124c78c81ad094a0f1406d80cd090e01b42108837036e1c7420a906f0c6e050c23186dd0b7e198c2fc406d9bba036c01a805f00d9053e386822b1e3d046e0278745078e184421440f78a2a146478e910d1ced025e000809701ee3c5408d814f0f1e232478e8b8305e238344398aee85e33c7478b8f1b08621454576414f81ee3c5408d8f190786025c280805f000210bc2288f1b029e048c08e87eb1c7e00f424483e90f12189c8308727170237742218abb1e2e3b6c73b414f81ee11445f6814e8507110c6ee411b812e000425884e30236061e2288f1a829f017c2cd814e8237025c25880f70a462fb4509851281ef112c04b8cd119a603da04bc187012e046c78b4271850e044a08dc24f1b49025e0c3824f1e36140402f8ebb012e3c545f68431078233bc1388f1d098a16740d981d3039a074419f8ead1cee03d428c81410e9218ac14140979d76061c78d850100be124c78c83c5012e0afc6ee843519de046c78e42bf82c602ba152c4350359025e2498f19094a127471f8ebb00b6061c78d84870a02000473b82a5053610d404b429b9d7639dc0db80dd02ea098c1348eed1e1a00ec143818905363c2a152c519078a017c6778b2319923c743cb8567096a16847f481cd03e23ab20d6ccb31701061e24385010a2206b478a8e0d1bba3aec07081870ac506b62888f151c1a377428080010aae3aec0d68873096636145df42838652153a138c7911e2e10c457685190a2a39dc78e81d11f95099628c8aec845f11546ee41e988823c5a0d6c0e1030e00e402f806f0e3e17b479683e91e2e0efc3c841878072017c217843f00de3c5c0acc71f0bda3cb20a7c8f51e39017e02f8eba829b04c409681010a2503de3c584e0812f01146ee409381f608da047c62701ed017e0aa800100be37740478e7702b23c6c021845700f9023e07d815500be37740218001000e256403e87a5029e27b403b405f82aa01940ae8e551e3603ec02f808f029e053417880d3068d023e032815d1e360a0c78e8e5501f603840aa8f17011e3ab404b80930272140428884c11e2a21cc01c83c1000e04b429e80471c7e069414687331e32121c7104139800e04c2049c00701f6019411b8f1510e6053c18d8ead05ce3c740d181cf1e2606ec070805502723c5c01c80e10125025e032827081272a0c3f1408f80ca025c72a405f80ca057478d82831e3a395407d80e102aa1b2435e808f1c7e00d40d6831b066e0bdc78982371e2a07a40498f1705ce017c78e81bb01c206940bb8f131e3a01540c381399e160a9409c409381f63344669814d1482031475681a5051a3c641e78e9d012507a607d82371e2a00d4032842f10e610943c88a411e3214f475681a3051906b603282651ca904ce0038132830f3ab478981871e2a013c2888133062a024e77680931e15061e1e0845b083503de3938bc8811f01940ae8f1b05063954070805502aa03dc0fe81c91d5a02040e78f13008e021c78e81bb01f60c6c17f830105ee27bc0968133077e068c04785111e160a941b1813914f615b478c83cf1e2e0b9c439871a82730d8c0408139030d03de36386bd01ed039e07381b0820f03d473b40f799a2334c0aa81071ca903660038134816706942b38d751d59025e0aa8a4081070694756405f94823ab2000c0eb01de38fc6ee805f106e000478f80ef1bba3aec0758e3f01e23c3406c80c301821c7438f86650c6e26dc059842f01ee025c78e808308763c54346860107462f8433c83bf1e32188c24484a708c5020e6ee805505ce020c78540979bba06b478d80350b621a347198487012d06b621b84351e2a10f478b40f7837608bc78e8f1b086e10d478a879d1e2d02ce0f48f1b0e3e26dc38e906101de37740758e3f1d7603c478680bf057e0bcc78b80b308963c545928f1d035a068c0d28ead01fa03da059c0011e3e1a34059433990563ab2179c0011e3e0f3c22083a2857f3c6417982bf1e2d0bce0f48f1b0e3a41840008f1f01de377402a80eb1c7e01fc75d80f11e1a02fc2528b23083a241428a85e91e263c743d884df12c50afe0008f1f0d1a180417941e980023c7c75d822f0e3207a2117c1bb03723c746d18f1283d33c5c39185f100be000478f80ef1bba015475d80eb1c7e03c478680d9017e08bc25282e71e3216c46d183611e263ab41d081e8845f1c7403f89051e26)) (q (ReplayFast.packedGroup 6 0x1fe00080030fd638fc20780451e3602142d3805f010239dc28c807f05ce3aec0448c431d59022610d8d588103011478d80571e2a10c4001805f0bee37745c0871d20c22c9478e8b1f020901fe0228f1b00ae3c5421880850b4e017c28c87e30f2e17cc0ee855080af011478d8003010a169c02f800108763c5c02d8a891c7e01fc02b8f19094a020404a8ddd1702036c152871d0e46145428c80f70be23c7473b84b503a23aec17e8d591d5a022409b80d71f8a0a641a18f12812b020421d8f17008a3c6c22682bf0107099473b408188763c5c02b8f19094a000c5448e3f00b6013c0228f1b010a169c02f8cd119a610d46ee82bf015e098c1348e77000e3aec7768f0d036e00ec143810f0f663c4c0d28ead1226072c6ba829b1706165c243878b0641015e21d8f17008a3c6c00080811bba10d40008045010237741e4849300062a2471f843b1e2e017c5c087230be217cc02b85010896101a02bc0451e36000c04285a700be246c2a68e770a2a03ec02b8f1c81030f242498fc7089a101c247861b0e2901b60038c4a80af20ac0818eac808b01b40408057008a3c540278511078e1d14203864f06b501160418001010a000c0228ddd010238fc01a80db0b4e017c2d88ebb1e3a06ec04a8f19094e0f0c24480971d5a02dc6da80cb01621e82065c39f1e32000c6688cd308c2159c6ba81cb1e260e8478686970a0d02de02f87550163199441b4097834a0a3204ac06d00ae1092041c27f0002021400180451bba020471f803500da169c02f8cd10b6216d4259843f1d763c7461f81bb0f66336c0d28ead084a1e4407e83d10331020600080850006334466980150fd6194c7ad406d80ae3c5c0008085000601142d88ebb1e3a020478a804f1512144471f809502ce39dc28f806d080e10147fd892b127600a42f0823b01fe07740cf8083129902560018a891c7e144402780850b623c7475d805f0db23e7c09784931d5a18c478c81a50ada2262040c0851d7616c478e8001000601146ee80e100ae3c5c02f8433007201bc38e800f1cee059c46b4057810a154c0018559027101160a181710aa604e2001c0451e2a000c71f8ebb035e3ab40da80850346169c02f800119a2334c02b8ddd007203840f587550cca01bc217843710e61e2c78d84b309ca127c7ad4057800638fc0d78ead008e068c042800119a2334c7068f1b00ae12cc221807d02c639dc04080a9055e1392040c0f50b4e33446698497093e3c647e88f1d0ada145c253818480af383478d80451e2a000c71f81af1d5a02146688cd31e2e10c402b8497099e127c78c8fd11e3a15f428a8ae080af011478a83c11c1a3c6c218805b000638fc75d81af1d5a06d404080470346021402f800119a2334c05482af00ae0a2c1448fd11dda3c2c78e803f03ea2c9467787930a02167c099810680af169c02f80011e1a03940f5875521622c9478e84b508aa1392022c0031c7e3aec0d78ead036a011c0d1808500023344669849d0e8e10ec15780571bba0114134844d057e3c6c78684e51cee039425a80f50ee23c7202bcf170b4e017c6688cd301c207ac3aa85f10cca015c7768ba90c1210d47868f1b05163d6a02bc49d19a2334c2ff80cb1e1a3c2c17380b08007015c7568ebb0006377404b8f15010a334466980951e3614442248f5b0936178420240958112036c0d185a700be10ec78b843517021c7c39189b70be207ac13a81b91e3a3c4c0d08f0b143e3c3202bc08d02ee06c2001c0971e2a1134057811d0006046c78b4003812e3c5415f8e770346017c04285a7016e113475d858d0ea626dc3aa90870ea206dc02b80af023a00040228c0b1e3601fc66985190282000c3d9809504fe121c2038405079220fc78c84e5094a035425b863905d23c7c1508f0c812f025c05bc0dd1d75025e04280b71e36033473b8e0d007a0f6c0d185a700be377475d81b70b1a1ecc3aa87530cca26dc5c0809510e6121c4198096819b02dc78d803d07b602140d185a700be00046688cd301f6059c8848f1d019a377475d81bb03d61d543a98665136e2e0404a8873090e12cc3c590ce819b050c2a98132816f0f6c6688cd30a46033473b80b7020a3774099816303fa0cd428941059d5a02142d3805f086e2e0439185f10207356475d40b7819a39dc07d81a30002072475d80b71e2e10c41e0810309123c647cd81051bba1c2478e857b203a202c3db410582c62902081c03d00be061c3998ddd0a0204ca05bcebb0112033473b80fb007a068c04285a700be00046688cd3016e121c04a872f0be207ac0dd81b91e3a3c4c25f8c2b0f4a041419e8fc5023225bc1e9810b103d02de75d8089007a068c04285a700be000408180950e521cbc31b85f103d602dc0dd81b91e3a3c4c67687ad1e32214c6dc4103891206b478c40cd819a146478b8085007a068c2d3805f026a0254081872e826b12246ec8f18819b02142918c0b007a068c02f81350f2e1cbc06680951e2e121c2448f191fa6159c0d68ead037a1da20d6cdbb0966068c042800119a233b478e8ebb1c1e1c2414184e4826b068c04285a700be040e2f8858d1d7503361e08431007a169c02f841b016e12b478f8ebb0f6609fc348809782063c32042c05f019a10bc1798f15010a025c0d18135090e125c71f803d045e061e5c080db110d04d604284b10002) (q (ReplayFast.packedGroup 6 0x34fc36686b10d5a3c44697842f00090036010824b00a61ab435a8d0d17b6000469780e3007210cc1e080fd162a185c228871d0e3e34dc8308b251a761ec41a08d2919e2164c006832301e6216c62040538d9a11040c34021856202dc02986fb014a0d6c02584250042299c3688791005a1b3c616402180a602dc37d80a506b61e4404686cd0da2020c01040a59066014e1338d2f016e03f4219826700ca014c0a4869b19fe37345bf8487014a044c078cd2d093a3042052c1550261014e12e827f016e05d413481cf0f22109421d8bbf003a17a40108bbd17962f8c5f58bdd090e094432d8bcf17ee33f45e9888b0ec500860e7843b03a202dc3c8801d005a03c436786fb04ce094434d88331fae0d6c052802102aa239456840218346169c64180f10d5a1ad40108053073e0ba40a585070ec20a0c1a08a2f02a631120e8c039006e32d20e7c269029202dc07e86cd0d9e1a6c67f82b31b9a2dfc12683891bc6073c60e8bbd086630620e7cb7f0d62327c433417582ea0a141338cf082eb099c6564149816e1b3436786d1004e005c014808708160524113817503a2073c60c41d1816e1b3c36686fb065603f442783e11089073e65a828519ed05d60a486cf016e1b3437d86b10116160407e87fd1002335c3f841498df605d205bc6fb016e05240bac25d1af9052613380b70df61ac404585810d6a315c0438017004e1b34368822719e23044656861704e60a1480c87fe816f094405b82a50dee0524133817508a232020bac2a50292099c12e80b7085e2cdc0ba8288829301ec152406b85a601aa05bc2670c3e185c12880b705060a3205bc25d04a20a9403d8267085e02dc2288148839334ec28f8c4082eb1ab435a8201068905263598175051207440e481cf029215fc109829885132c9c18d8c8300022f6c65680e105120aac6e68d3e816f1bdc2ac85b7016e0d5c7c942a584ce185c134860f121a04c609882a48563099c1348bda82631b3c368828b039203ec09842a58e1e0a2a14dc6cf0c190a6635a8d291a7619ac3a7428b85163102146c6b10d5a1ad437d82b114860acc1a0836f145e370c6ab42838d5a1ad4158828285172f6c0ab8c82851307cc499898485070d04194427b895235e2027c04f0e8909e604c809f18260bfc7e283731de6063c124427581be0a1c16242658116219a12fc30506e508ee2698620843314fc10c422f899e0caa005c34d001508a6545820913b9086e2fa80008163386475381571dcd027616f809c81130fd4058406780ce022210cc545168d058e35886cd1b2d017e0b1805e842b058c77741ff82c620320fbc163132907d60b1890483d7058c6eb41e982c62fea0f1c163165107860b1859483ab058c6a841cb82c6341a0e0c163108d06f60b1859e836b058c88041ad82c618e20d2c163216506860b185e6833f058c32f419d82c640da0ccc6491721065637b83bb0ec904c64b6813083231b3c2b041878c0218820c2c00700c1058e44986e70dae218a0a7c64508da12dc24241438aa60bea0a0c18b1d0104fe323840103ee346c28e41398116031c064880681cf24f455281e1163501f6073807c804b009c01281388277122c1b94139806231ec0964137833a075209acac116f904ce0ff8dab1ff1010e021814c825f0fb4114411b831e0e2412486450b5a346c2c14119800e0d72087c5470a822d1a039c20700e5042e25990ce801f10dc00741079b160852082c6711bbd040e0f9834a815b1b240564101885e0fe207fc0371076086207ec25f160503de7e28c1281eb0b3414940dd85aa09e206cca7f118604ec51440cd94a22d9a057c0af12fd01d603a85571219032e56a84f5010a298205bc55905f902c62e18568812f1a6405880968127059c04940b38dfa1ad41b740b18c9611cc0f18e3b0a3a065433788e0812f02c419480968163135426484d90d361a345248fc51a0606546ce88e0815f04fc52b4097812e1354377864b0c3e02bc05885871f8615aa058cba111a216aa057c4d509921bbc3258c85183613d402b40978c961bbc64280130af606444e240958ce62c4a044c6cd1fe1021602380fd035e04b2041c02f003a089a040c0e304f600dc39b407f813e0a4a037c9db1c0501b64cf831680bf096c482877480af27e42cd40458c2a2f82001c615177d00060008f170966017c7f580011e2e015c022800307a2144c036405f800207a2007c0391b95000602b8f15008a3c6c00180850b4e017c218807f0a02144c08080011cee146448d87a320c241bc0078b2303e23c7419c8f188003021403f8057008a144c0808bed0a023c541e08f1b0862000c2d3805f000231b475d8ead19de3c7488481631bba00e4070806f0e3e1c8c2f685f11e5a356424382f080ff000c0408e3f00fe036473b407f80fe02140228f1b00ae3c542188519099e2bb2040c07f008a3c6c02b8f1508620214267808300fe02142678057011a13540228f1b1e2a10c4001805f0bee02046ee8f190942036c252864514e617a40a7407f808a3c6c02b8f150862000c02f80010fd638fc03f8f190912022473b85f71bba07045c082a50e3a145431b8f1d1a9a3aec0e880b2811301fc78c84a50002000c3f58e3f00ae3c5424480451e3610c404285a700be14643f18cc90f2e159c7f485f3027207c42a88ead065203f46ba8f61033d) (ReplayFast.packedGroup 6 0x64228800d17962f7c0108bd7000a17a45e381b900d22f3c81a81ff177a128c0758c9f09d22fac2d884a717e501a612a8bda803300d42288069006a0014006808300421ab435a80190c0e26e41a481730329006601080fd032205540b98603003210cc69740198042024c68c80191ab5024e01080931a2231fc6928c3d095a0ab40cf409380aa182438e80191a86322c6b184ad03e9006636686cf0da2101400c849d1b22068c304871f136e00dc0bf8c1514c62ffa041c0350d9e15840b3803480d300d4002800d0d9a1b3c3688cb108a203f40348cb9086632d42028493093a32f460184a50106024c6194083804232a414f86cd0da2070c6988d7880d311440108ca901c6181c4dc8ca1007630cc034815718e900ee367816d0ac100d60028617006a00142f4800d00421b3436780fd00b200ec5f7805b9a3e35a42198d5d080a12746118d37206a0954671403b81fa003401086cd0d9e02045eb8bdf17ce0a7c02d843117c61014249849d090e2fac5de84a50076037c143818903722f1a040c0fd00421b3436786fb086e10d46ad8d19080a12742438297183a0a1c0898155020101665e58cb9086a330201ac00d0966110407e8035179600fe66084370f0632d201ac0050d9a110407e8607096617a43678035007e139420280eb00b2018e0108bd7086e345201fc0fd00421b34367803f17ae10dc0278d14807f001437d803f06b5016602c8437179e40d45de405999b240d460c403f804200344dc80fd193e012c01f805919b210dc5e740598bd21ad436786d100b207cc631876320da1c7402f8be317be2fac1e181bd01e6018c194882703c9018e3678b5b0a82149c486867502ca2f0202fc6cf0c12152c21c40358042001422086010c0e17a45f78d1f1a9e3604671805501c60a7c67e90350ec61c446118cbf01d6327c025810b1ae6357424383c3095211840e081a50ace35fc0d98740801f03f4367821910b9001600780050dee1b3431084510b6d001600786cd0d9e017c270844b1c6600145f18bef00d618341ac4005801a1384225803f088238cc75480a7085e00d459c806300e21c748308083014a0ab4002808104aa34ea01ac4e108821acc719800d089600fc75480a7085e15ac01a80b301c602aa059c0211a4202360ee868480bf003401086fb05221bdc35786fb0166017a040c1c7095e078a02fc6cd0c4210bc358800f0df6017c2c08b391bda188c243800d0042114450b8583056e020468f8d2105361a12040c6cf01022f2c6608ca51806076439d8ca0810302345de80811811001603180710e3a19948308083000a35ac66e84af0381001602a84ad000a06b40e38ce680c7008407180db1819017e031805e815701c438e9061064a02966b78d811ac6360c1e0873880c708ac01082bb047a0ca4052827680bf1b34031823b00bd018e36684c50c41017e007822b001a017c01084e901ae10bc0d9844b0882114401f80ab00c60c9469240ab84560c945fb406381c601c438e90610106018c65a8cb919822c9466140839a86351c6a78b251aa5018e071829f03c6018c67d84ab1a09018e07180710e4a1df417c8683058d017e37d80bb019204e402f84e909ce112c55a405f8d6a315c01087570d662ac436686cf0df608bc63d81dd0449003e0068083007e1b34310842f0882114400781310156133c02f80e300e21c7438f87230e4a199431b89b70be21df405b80e3090e008437b83bb096a0b0407f829f00c6323c5ff8497192635341198567055103fe25a86b3182a125c02b406382ba038c36686cf0da206e41d0816914c607bc55681a30a76018c10489e080bf00843668621099e121c2288441085e003401f8be3178e2f7c5f38bcb01ca23dc14f81b9011a016c1e08bbd092e2fac252823300be06d40ce90b10f1a32fc20e83eb05ea118a055c00d007e1b34310842f088211440078131004202ac5f18bc717be2f9c5e588f700b60f045ed8255179e07cc07f87790e2206841168dc501e60c6c5e0816510d903fe14f816904ea09fc5f28bbc81571b343108441085e038c03887250efa02ac05bccb9196231d40dc825b02ba085434140ab8d9a188421780e300e21c7483680210dee0eec0558c871906095463c80ff1b8a0c6c05b8c2e81571b34310842f01c601c4392877d0e4617c438e906f08821ad40ae80ab1a86351c1e08d2904aa335407f829d03c20c6c079876502ca31140cf813d03e212946328d4b0af6073473340ab82ba038c36686cf053e06e41d08a6303de2ab413a81a30b4e14ec055806301ce174c3f7413199822fbc6a78c9701c601c4392877d046a3402055cd431832298c0b481a304fe02aa007c0210dee0eec228800d1a2a2f5c68f8c7f1a2232a4007871d20da343412a8ccd045a371418d8c3d016f05943b2403f83a22f8c01f8bca811b1b3c3668621085e008437d808d050e0b0414b872d0cca2f245f788a3034e2f6c1a987de81071b342258620806b1ac437d8580801b0984125800d1a5a2f6c02a80211a1a038c36686cf0da2000414e844b00a20a8c1af8d2f090e124c07880831a6600d413f84a50226062464181d703b61c1a052c6b10df6160c6e1400d97b600e40068d3f00423434367824b0002029422080fd086e34dc212855b0ac234cc2d88155095234ec64181bb03ed02960108d0d01c6)))) (q (q (ReplayFast.packedGroup 6 0x194c32284cf0c96193c0038bb50016005c013804b008a05e40208bb717360eac4b340418c9e192c3f080408097012c510880f1445012e0258667174d012e407872117550116325864515261f8454b4027957e2b1c39089e0802f1914329864f0dea001c1a7804500c2305c0138017101209cc1138ef0808b1914267864b07ee0112005c6170ca61914267864b0dea001c1fb88030016263c1a7801f008b407c161400b8ca6133c4e0800b0d1225c448e400b86ee304c3298617176a26c436d864f138e001c4bb898705de002a020cbab0e42288a01fc08506e100ee00087030ca63efc0518e81204e096414a403780022682010c127028500661f18034801721dc60040058c86088a001ce710003000c000807b006e0014367826b088e185c12b8d3f1a5e086c2944001801603f401b80050006008436686cf1a7e343415080011a5e10c4696803b04c610143408cad090e24dc07840018006008468680051a7e03f401b86cd0d9e00642598d2d04c6095c6568001177e10947f588d10bd234cc1df81dd18d212a40d48763090e32fc23085670042343401b85230dee320c2db81ff0366169201bc003008a0104135803702d600fa020c04500061b34025862104d6095c13185e9008205ac69b404b8006115c01b4045806e011400186cf08ae024a01dc00500061ab401d404580061b3422a826b008a188401f800304d6000c0b88d36808b17a40018263000a00841358257195a34fc6208d3b1a1a000425781c503fe320a020c003004201046568d0d000240d4608403b84ae058a01bc00304d634da002c005001709ac001400580061b3c002800b2036000c03d8d370d9e06fa005c005000603bc25b87dc800b000c22a84b7000603bc34680211a1a1b3407e84e504c6014c3108cad1a5e095c2f48001206a31a460880f10ed6010464f83c108621e6c6998d37094a16c40b581c90841000e0278003006e00ec00284d5001500de5158036807700dc07e80050d9a1b3c0228be30096234201bc03700762fba022c6cd0d9e101424e80370d9a1b3c202848700422f5c0028681177a01145fb82a1126e31845e540458d1a001201bc003006e002e07e86cd0d9e10140058050806f00dc07e805100771b3c005c093001500de00580050d6612d426a849300ad002e00286cd0d9e1acc01b804f01fa00ec005804500a2101424984d50ad60232028cc4d04190116027800380060012005c00b009e0112025c4d503ba06a2022c173032100ee027800b006e00140228c53009600ec6bf404b8042348402780fd006e001436686cf086e10d46af8d6b080a1274028848709aa30940258cc2808b326c0ab81b7004234843468d830542038c07e80551abe00e421981e91ad612a40228d7680ab008469082a10d9a1b3c2028493093a35dc13d8c24809f187c002400b800a34ec641804f09b613442288d370b521b4450a86cf168e34dc366806b14e2002a027c037000a1b3436780fd009e033c26a84cd080a34b42198d2f0c2a0d1a027c0fd006e1b343678d37086e10d4696804f1a5d012e0878270807f1b3c72f8d36806f1bdc3678bf3006e2f040258bef0a2e00fc2db88d0807f001401f84db17b62f1c2d48b6706a60ca2025c0050d9e23f472f4037800a1b3c01b804b1cbe2fba025c005007f1b3c092403782ca2f6a01ac61f01f9006636786cd080a1bec025835a801f1b7c4d84005801e1ac437d86b3000a12c425b84b5099615ac24281dd0d0a360c30b8dc2800b003c0028617001b07745da4005801a001400c81dd0df61ac42c18021052217a46e18d25198e342414089d0803317a43b6400f800a003401086cd01fa006431085e9006a2f5c5f78bcb001e2f8c2188be7096618043038bf7179e31a481a8763177a32fc0758c9f09ca2fac2438c4717a5003e5e58bef00422f5c36686cf0df6101424e848706560a5c5de800f0582131c26b872d18a21c4406b8c69056a2f3a01ac6cd001a006431085e901fa00d4259803f0d9a003400c86210bd200d4259878301fa0064366800d0c4217a401a86010c0e00dc21b806319b231a4836871d00bd00de25980211a3e36046718103206a1d8c6118cbf01d6327c02584e51ae635742438c471a0100d607e80210d9a1b3c02c808100b50066366862100d200d42c380050032003401085e900aa3c141368cad190634344dc8d3f19f20ad401b80e103760a840958253051607a202ac02104aa00ec02a8ca918fe34946668c3d095e31bc0cf405580aa038c0418c75198e328461981bb095e07ac0e581570e99020e04184af094e33ac6bd9035193e30a2041c0e3010631e461781c503a9020e07181bb03aa33ac61b82a1033d01a6002800d004212dc3b686030d9e156c03482b900421ad40c88ec90f7e0e52034c353032100d60028019001a01a40418034812716c42ad4083800a003401086cd0182035415c82b509d216c43108cc31a42339c6c18d050bd240d431f8c250c52327c6bb4069801a0084367831b19f209b41a983310aca16c46908c9b19ce09bc629403580421b3401a80691986348464d862104aa17a46738c6920da1c74304815708be314a034c6cf03a616c4783839a806b00847828d3b03a60e6a00ccbc7019e16c45f9806903761b3431085e9001a2f2c0108bd7179e40d40ff8bbd094e327c5f54005806a) (ReplayFast.packedGroup 6 0xa4a05cc05f016f413402340b3998a03f200cc61b009a02bc0308019199d02c62798fc100c102be0ee8bac815b077411440ab83ba2432052c1dd0269024e0ee80e6811f0774057408583ba342a041c1dd06b102060ee889480f7077453f407783ba2812038c1dd133901ae0ee89f480d30774588406783ba2a92032c1dd1599018e0ee8bba80c30774598405f83ba2a6a02ec1dd16f9016e0ee8b5a80b307744c3405583ba28a2029c1dd14ed01460ee896a809f07744a1404d83ba2ee2025c1dd13a1011e0ee8a24808b13d40cc404385ae090a01dc5c704ca0304068832e8073352426480f6806f15ac0cc401580ce00dc63d870300760b5418e801500722b242a9812703a60bec3a0802b005e28b40d7827c8073005401c80c301aa04240cc82d5063a1c0c1818a5b1ea20ca401b803b000e3a2c63d817b09662cc402181771c3a045411b81fa80872ee47dd84f316f900e67f982d50086026401c4043802a0b5418e870306063fcc01d8e8b006e2b2c02180251c2605ec85b85850332074c31e40438076139201cc261051d005674582d50e060c0c003803b00860ca420280ed05960e0c01c8015051e026427287030ac23d42021c70306063a2c003861f05aa010c1bd8015051e00dc01d804513460792022ce8b0e060c0c003861f05aa010c1bd8015063a0a3c04c80f918f60114265881c808b074c52d85a4808709ac7f940418a4e03f201fc193043a0dc43ec8313103900f67bc8f750ada3ac200ac0151529000600085208073000473640338002269a014c0010c31009e0008784804b0004157401f80023efa00dc0011f99005e0008696802b00043c3400f80021bf2005c00b0652001c00a84510c9e003c00d83f70a2605343628ce8802b007c3228027033200f400d84cf001e243400580150a460b645d08017201a13ac49440158036003c01384cf07ee144c0a684ed008e128422c80150331007e0138199007a006c267800f121a00a429e800b07ee007c32984830d0a010c05085230591007e00f8310801f133c00d803d004e066400585570246009432786530c8a0774019802906222a1401c800f015d00e61888a85015e2734176861280672e9c50c895f151605f44e3402580820092014ca15124a27745848a04804b009c00d83f7024200943a184590aae144c27681990ae2133c0138684804b0fdc55a81e7042e155c28984ed024600f40058025065204d45dc8bad0b761aac51282ef15350096267800b004e0fdc10985570a261b14276819913e2219a00dc4cf023a00f4013800b0b361874109803f00160ca400083f70016009c1098129023a07f401e8199085e00942ae8029121a0e7c2cd8e931d420ecc39e8e891d3639a400d826b1b61006e0dc80e5034600e40ae80710e4617c400d81ec804b0fdc08e890d0252002c01382130b36009401781fd007a066476380291cd23a4c1358db102ba00ca01fc395007d00a648680d9019a41344eb84eb140900961fb8025156a0112012c1270252047402580290049012e32986450252193c1b3852300671bac019403f82321d3c7b7403d807a0fdc2678de7156a009c01f804588a20d9a01fc12707ee379c2698ab5001600bc01f8483098a16b412f881d023500fe0d7825e807b133c0ee80270d0a00f448680430a4600fa021cba1201a25aa01fc02707ee02b4289403d801600f4322864f07ee155c091851309da2eb45128b7d17720604532403d804e166c00583f7156a0104342803d0086046409b8ed4807b001c01380410d0a06641fb80450a7a00f4289814d09da011c24189f1076d00f6000800b0c3a01040138685008a243401e853d19b60fdc291804b07660ebc01f8483016a27442d58a851429012e00581fd004e1a142cd80bd1d2501161fb8ab5004e010e7a981e68083002c194403d94ae2e545b6815f12bd00ce51283df1759009e2288bf0803f328c057401b8d0a16aa00bc94d03be29fa00ac6850ae1002e0ee84cf000e005437683f700162ad400b811d003e187c0008150802f005400383f7002e133c065801b176a009c00380150dda0fdc0058ab5002e007c4868623063604dc2cd8685000e0fdc0198457008500ce1fb8ee10a02121c2178dc7007200cc04280471d560534441843f016239a41e08f2d0f1241bc31b81450832118c24b8ee880673b8401c8487094238e405c8bc902b23b9a00dc001000e005400b801b0a7a1bb41fb800b156a007c18d842f0bd2171c37082411f920174267859b0d0a013402381371b8e3b0475c8e3901b608c2013c007002a1bb41fb800b156a005c00f890d0a02121c21780330a46154c09b8ecd004e011c09680f301f610fc767803d00ca058201ecdbd0072398418d8f2d0f1241bc3b7859b161d009e1fb8ecd0a02121c2178e3508a610fc01e8dbd004e3b3a019c007002a005c37683f700162ad400f8501090e10bc16480430066011c267813708823b347678e351b7a009e0478f2c802f0fdc0058ab506a6155c7718fbd0a26134c11c89ed0f760b442c1401587ee002c55a801700f60d4c2ab811d203e04840888fbd0a26093c269848313de08e4362801510d20844136401787ee002c55a84cf004e187c00b4027800e0d3c00f86ef0b361a1469e40178002133c0058705081a133c382859b0d0a002c55986c100ee107a005c1dd0c2e)) (q (ReplayFast.packedGroup 6 0x31ec00182071d0e39f42b4861b004a0884044840309160fec003800f0de20dd408e81150e1e00cc11b80ab00fa008439f86e106760ccc006822b010a02740ad806e804b008c00182070112000463d8e7d0ad2100c2458e87001e1bc40128375022a00840bc801b1dbd009637880010046000c103808918f639f42b484031d0e003c0c7802102f2006c018848b006a0812001c0070de2009400d80230c3600540bb800f00e20c3c50a800300ed0096011861b0032011c03280630e56142417f82448047001c066801880433cac2c084bd00450066000804a802f01c462e400f809e003a00ac00102f2003c37880150186387465b801706ea009c000817918f6060c0388019022a04342af81bf1f0d0066124814e802f1b1c0a740159c3a06c4075800118f605e405481f90d92122c01684e8801f1bc4007808b0176031406380c9155200e400d8c98801f003c3ea8086801f003c378801b00021f5404981b11c3a0dcc051848b0182019c054400f800205e40078e1d0275003e0248069010d000e0bb90f1009d000600080150006062c0c7800f002e013401f864715521f443988018802f001c0238001002a0194001804f00ba13cc0bb8fbb00c2003c1bb832c801f000c027800f00020054001818b15520234057836f05d61b1c17f80a50ae601347798e270631000e0018370801f13cc02e40038002005400781d30006208429c8952801f000400a8aa9011a02bc012800f024e3a0408a813b005e008401e804d0056005c030403d95523dac15c882c80570004007811d002a2aa40938e81022a04ec0178021000e02ac001862300fa0dcc17f823f0a72018404a845d016608dc01e400f9d02003a012c001002a2aa405f80d31c3a04ec01780011d02005455486f1004a003c01084e4801f02340578007008e020c6e4805a800706c41b88001002a2aa404f800f00aa02640018fc501aa3b7a007c093009204ea001c001002a2aa406c86f1004a3c9c02a8949041e074c6dd83d701ae0dcc15a86bd00c6182c00e4001801e00040018061105e0174015808705ca024a015c08d015e13b4022805b0a4a3702007c003105e003c026806108ba3ea402e4001800202040c5802b0b8e010c77980991c4e02d2015c04f000601840268071048e0172001ce8102ee036441790f100b90006001804f0002018c015801d864a1a0a000c00106e1000e001804d001f00ac00e800106de2b9c1b882eb0cda19bc0c58073001d00ae04080630056191c34186870cae0af400cc07f1ed5000e006808d015e006403086530006063403140198c46023422e80bd01b604a400c40db80b613c40388fc0817b188c057800d0b720c94316408d811a186c16d804d064e184405e800c81470dcc1b881d3183d02366db8aa9009e3874015837317121b241828087146637ca01cc04f0119000e00187011552028c01c814111c103660278e8080f701ec020900481ab012404340d18e060c0c05c40cf950a012a047c08f069e02e628480071946011a053c0070171023e04788408143413402f408f800e011c16a80a1194641341888611015e023c542820b00b102766d38e91013a3a3a008c04700220c32050c0cf059e0b8c05380a1023e0c92050c0d105c20b8c133864f0c3a09a42f0810b1c063dec0508f8281a30d9400d40cf85aa001c0068047015e199c02540cd815e032e5428046817b0c941b5806081673e146fe815d1da101c6417858900b901ae00380b300d62a1403840b1802e124201bc045006d028621980fc813b10d407e40978a5a03f204ac5670901024e2bf8198811b15f40cc40878ade066203ac473033101a623d819880cf11bc0cc40558b2e0662027c1930331012627d8198800b1eac0024043900a025201fcd49008500e632680f4806b08e4101402d8b9a04ba014cca30a11007e0038046803b00043f9401787c603f2009c3e50069004617782ed00a9000600b80010052001c004801300c90006014864d000235241c982ff06e605dc00880b505be2dc43dc851d08b211e40cc808d0ae9004601480170022000417f83731a9209e40cd801d009239e400f8b83032e11ec18f401f80020bfc1b983931659000600880090c9a14e443082a7010e007401f813f000211f200ec94503350006378802d003a00047954011801200440068039040e186c5fe80ae802f1934418801f002e186c008800d015e16e410380830bb1005e0148009040e001c00f8377009a186c00b804f02ee064c0cc805b127e0182027c37305d6003a015c3070b15005e05780170f3e00aa00fc6f1009e21ec34e801e809f187c027861b015d013e07e8097033200a40048067009a0044027800c8073193404e803901d1013e1bb85b90ba217541f2804f168d019e01483770012335c015c02b168d013e057899100572ab4344804e802f024c1d38066801f0c2c023400985ba1c04326868d0012003a009c82f0c360134057801300d216ec00b80fd005614b42d540698b0e306c04640178c36004c618807500d2005a03ac523200601d2034c4f517da0f741f7821f063d00ae6628068802f023402e819901620132009c61b009a02bc00c8097000630c4378808d0b36004c05e80a119c2005c065802b02662d82065cf7d0a26148c2d5882e817b1bc432684a1002e21d200cc64d0032028c05c86f1002e) (q (ReplayFast.packedGroup 4 0x1200ac6110009004e00286110012000c005890f069e004c0c285630e9634e2009c003000a0024005890f04820d3c0068b370dc2051c009800705aa02bc036820702dd004e082803b00f20e24108400d815e012c00380ca80131854002c0050012012c006861b0009003600380af001a199c0234005802a001c002861d003a0b5400680af1b1a2ff2002c0050c86004a002c003000a1bb442c4019808a01d402b801e800b000c00c808f000a158c0838620800b006400180050c41007e03a80368033006404784e08033186c057800d0b72002403540138c821882001c01f00ba016c0018c05105d000e00980d1002600643fc8309062241340298059000601ea00cc01300b6017464a80ab022e006200ec0af019e011a00cc05d01364012009c0650026006400780a68037001c05b40199f5a012a009c06300b6004c003801900ee13bc282861f008100666e4801380b6186c00980ae800718740564001800600040bc4017800e011c00780dd0051005600e8062801f02e417f8007008e0004032805106e60dbc0bb8377074a0af418882070355000e011864300421bc400c801b001e000c02d801502ee005a00cc02100320194012cfad00c5008630d8022800731ec0118003040e022473e856908060094010818f154600c2010c0230002) (ReplayFast.packedGroup 2 0x38001000a012c001861b004900060238001001e0282002c00100c9000e006801b0002003c02f4001811e002400080070021000600b8007000a000c00a80af0002002c417804700ba012c04b8721009a04142d580710031000600a80af00020014030804b00a2024430b80b08013002400984e10c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33927 : (runProg 6 (evenMask 217) (s33927,get4 s33927 0) p33927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4240,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z5381 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z6044 u80 80),Z1756,Z1756⟩,⟨(R u116 Z2645 116),(R Z6845 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4693,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1077,Z1077⟩,⟨Z1921,(R Z6308 u80 80),Z1921,Z1921⟩,⟨Z2878,(R (R Z7228 u28 28) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4893 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1276 121),(R (R Z5706 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z6478 u85 85),Z2136,Z2136⟩,⟨(R u126 Z3305 126),Z7538,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z618,(R (R Z5221 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1577 u63 63),(R (R Z5827 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2345 u110 110),Z6698,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3608,(R Z7751 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4402,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R (R Z5414 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨(R (R u116 Z2713 116) u124 124),Z6903,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6350,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2940 57),Z7269,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z481 74),Z4947,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1355,(R Z5741 u124 124),Z1355,Z1355⟩,⟨(R Z2212 u171 171),Z6522,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3353,Z7597,Z3353,Z3353⟩⟩,⟨⟨Z651,(R Z5268 u107 107),Z651,Z651⟩,⟨Z1614,(R (R (R Z5852 u63 63) u124 124) u127 127),Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z6750,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3665,Z7804,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4506 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5468,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6194 u28 28),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u126 Z2800 126),Z6964,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4813,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1198,(R (R Z5642 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6386,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z7420 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z515,Z5017,Z515,Z515⟩,⟨Z1389,(R (R Z5767 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2257,(R Z6568 u28 28),Z2257,Z2257⟩,⟨Z3422,(R Z7657 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z5296 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z6786 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5505 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,Z6252,Z1893,Z1893⟩,⟨Z2837,(R (R Z7192 u28 28) u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),Z4863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z5672 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2077 104),Z6428,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z3059 121),(R Z7465 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z5046 u63 63) u127 127),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z1459,(R Z5796 u107 107),Z1459,Z1459⟩,⟨(R (R Z2292 u107 107) u124 124),Z6620,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩,⟨⟨Z774,(R Z5350 u124 124),Z774,Z774⟩,⟨Z1723,Z5996,Z1723,Z1723⟩,⟨(R u116 Z2598 116),Z6811,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4308 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z5390,Z882,Z882⟩,⟨Z1761,(R Z6054 u85 85),Z1761,Z1761⟩,⟨Z2658,Z6852,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4708 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5571 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1931,(R Z6316 u80 80),Z1931,Z1931⟩,⟨(R u116 Z2905 116),Z7245,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4899 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5713,Z1288,Z1288⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z6490 u85 85),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7561,Z3318,Z3318⟩⟩,⟨⟨Z625,(R (R Z5234 u63 63) u127 127),Z625,Z625⟩,⟨Z1581,Z5832,Z1581,Z1581⟩,⟨Z2402,(R Z6716 u80 80),Z2402,Z2402⟩,⟨Z3632,(R Z7765 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R Z5429 u124 124),Z917,Z917⟩,⟨(R Z1815 u107 107),Z6098,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2735,Z6909,Z2735,Z2735⟩⟩,⟨⟨Z296,(R Z4782 u124 124),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5608 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6358,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7287,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4964 u124 124),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5746 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2245,(R Z6534 u28 28),Z2245,Z2245⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5275 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5859 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2461,Z6755,Z2461,Z2461⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5474 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1855 104),Z6204,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2809 126),Z6988,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4829 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R (R Z5649 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2059 104),Z6400,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2963 121),(R Z7440 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z525,(R Z5023 u107 107),Z525,Z525⟩,⟨Z1393,(R Z5777 u124 124),Z1393,Z1393⟩,⟨Z2261,Z6576,Z2261,Z2261⟩,⟨Z3430,(R Z7672 u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5302 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5972 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4010⟩⟩,⟨⟨⟨Z156,Z4633,Z156,Z156⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5513,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1898,Z6264,Z1898,Z1898⟩,⟨(R Z2851 u63 63),(R Z7199 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4870 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5677 u107 107),Z1232,Z1232⟩,⟨(R u104 Z2081 104),Z6440,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7476 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z580,(R (R Z5053 u63 63) u127 127),Z580,Z580⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2306,Z6638,Z2306,Z2306⟩,⟨Z3505,Z7731,Z3505,Z3505⟩⟩,⟨⟨Z779,Z5359,Z779,Z779⟩,⟨Z1734,Z6004,Z1734,Z1734⟩,⟨Z2613,(R (R Z6819 u28 28) u85 85),Z2613,Z2613⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4336 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5399,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1768,(R Z6062 u28 28),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6859,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z267,(R (R (R Z4730 u63 63) u124 124) u127 127),Z267,Z267⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5580 u63 63) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6324 u80 80),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2914 104),(R Z7253 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u74 Z470 74),Z4926,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5723 u107 107) u124 124),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u74 Z2177 74),Z6498,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3322,Z7581,Z3322,Z3322⟩⟩,⟨⟨Z632,(R (R Z5246 u63 63) u127 127),Z632,Z632⟩,⟨Z1590,(R (R (R Z5837 u63 63) u124 124) u127 127),Z1590,Z1590⟩,⟨Z2423,Z6720,Z2423,Z2423⟩,⟨Z3642,Z7778,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z5445 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,(R Z6176 u80 80),Z1820,Z1820⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6922 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z305 7),Z4793,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6366,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2951 121),(R Z7354 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4978 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1373,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1373,Z1373⟩,⟨Z2249,(R Z6544 u28 28),Z2249,Z2249⟩,⟨Z3378,(R Z7636 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5283 u107 107) u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1641,(R (R Z5865 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u104 Z2485 104),Z6761,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4590 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5492 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6220,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u126 Z2816 126),Z7005,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4842,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2068 104),(R Z6410 u28 28),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7447 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z544 u107 107),Z5031,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1426,(R (R Z5782 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2267,Z6588,Z2267,Z2267⟩,⟨Z3469,(R Z7693 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5980,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,Z4034⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4647 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1030,(R (R Z5531 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1903,Z6284,Z1903,Z1903⟩,⟨Z2863,Z7207,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1245 57),(R Z5691 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),(R (R Z6454 u28 28) u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7502 u28 28) u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u74 Z587 74),Z5201,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5807 u107 107),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6652,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7740 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z784,Z5367,Z784,Z784⟩,⟨Z1743,Z6016,Z1743,Z1743⟩,⟨Z2630,Z6832,Z2630,Z2630⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4367 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5406 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R u116 Z2704 116),Z6866,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z287,Z4743,Z287,Z287⟩,⟨Z1129,(R (R Z5585 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1957,(R Z6336 u80 80),Z1957,Z1957⟩,⟨(R u116 (R u104 Z2921 104) 116),Z7261,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u74 Z477 74),Z4933,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R Z1336 u94 94),Z5734,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2198,Z6506,Z2198,Z2198⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z646,(R (R Z5257 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1603 u127 127),(R (R Z5846 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,Z6725,Z2431,Z2431⟩,⟨Z3649,Z7793,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4468 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R Z5462 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6184,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R Z2767 u85 85),(R Z6943 u80 80),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 Z317 7),Z4803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5636 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6374,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7408 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R Z5000 u124 124),Z493,Z493⟩,⟨Z1384,(R Z5757 u107 107),Z1384,Z1384⟩,⟨Z2253,(R Z6556 u28 28),Z2253,Z2253⟩,⟨Z3385,(R (R Z7648 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z5290 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5871 u63 63) u124 124) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6780 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z6236 u80 80),Z1871,Z1871⟩,⟨Z2826,Z7013,Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4857 u124 124),Z334,Z334⟩,⟨(R u84 Z1221 84),Z5668,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2072 104),Z6418,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),(R Z7458 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,(R (R Z5041 u63 63) u127 127),Z553,Z553⟩,⟨(R u84 Z1434 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2286,Z6600,Z2286,Z2286⟩,⟨Z3488,Z7704,Z3488,Z3488⟩⟩,⟨⟨Z761,(R (R Z5326 u63 63) u127 127),Z761,Z761⟩,⟨Z1706,Z5988,Z1706,Z1706⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6806 u85 85),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4668 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,(R (R Z5550 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1911,(R Z6298 u80 80),Z1911,Z1911⟩,⟨Z2874,Z7219,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z402 1),Z4884,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R (R Z5701 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z6464 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),(R Z7527 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z605,(R (R Z5207 u63 63) u127 127),Z605,Z605⟩,⟨Z1554,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨Z2334,Z6664,Z2334,Z2334⟩,⟨Z3547,(R Z7745 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),(R Z5373 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,Z6028,Z1750,Z1750⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6840 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4248 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5384 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z6046,Z1758,Z1758⟩,⟨(R u116 Z2646 116),(R Z6847 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4695,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5562,Z1079,Z1079⟩,⟨Z1922,(R (R Z6310 u28 28) u80 80),Z1922,Z1922⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z7240,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z424 65),Z4894,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5707 u63 63) u124 124) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2138,(R Z6480 u85 85),Z2138,Z2138⟩,⟨(R u126 Z3306 126),Z7542,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,Z5222,Z620,Z620⟩,⟨(R Z1578 u63 63),Z5828,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2346 u110 110),Z6706,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4408,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R (R Z5416 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1792,Z6086,Z1792,Z1792⟩,⟨Z2719,(R Z6905 u85 85),Z2719,Z2719⟩⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5604,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6352,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7272,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z482 74),Z4948,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1358,(R (R Z5742 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3355,Z7601,Z3355,Z3355⟩⟩,⟨⟨Z652,Z5270,Z652,Z652⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5853,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6751,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3725,Z7812,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4548 u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z969,Z5469,Z969,Z969⟩,⟨(R u104 Z1851 104),(R Z6196 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2803 126),Z6965,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4824 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1202,Z5643,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R (R Z7425 u80 80) u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z518,(R Z5019 u124 124),Z518,Z518⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,⟨Z2258,Z6570,Z2258,Z2258⟩,⟨Z3425,(R Z7659 u85 85),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5297 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6787 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5507 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1894,(R Z6256 u28 28),Z1894,Z1894⟩,⟨Z2838,(R Z7194 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R Z4866 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),(R Z5673 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2078 104),Z6434,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7468 u80 80),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u74 Z574 74),Z5047,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1461,(R Z5797 u107 107),Z1461,Z1461⟩,⟨(R (R Z2293 u107 107) u124 124),Z6626,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3500,Z7715,Z3500,Z3500⟩⟩,⟨⟨Z775,(R (R Z5351 u63 63) u127 127),Z775,Z775⟩,⟨Z1724,Z5998,Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6814,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4309 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,(R Z5395 u124 124),Z883,Z883⟩,⟨Z1762,(R Z6056 u85 85),Z1762,Z1762⟩,⟨Z2665,Z6855,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4709,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5575 u124 124),Z1118,Z1118⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6318 u80 80),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),(R Z7248 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4901 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5715 u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6492 u85 85),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3319,(R (R Z7568 u28 28) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z628,Z5236,Z628,Z628⟩,⟨Z1582,(R Z5833 u124 124),Z1582,Z1582⟩,⟨Z2406,Z6717,Z2406,Z2406⟩,⟨Z3633,(R Z7767 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4434 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z5430 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1816 u107 107),Z6100,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2738,Z6910,Z2738,Z2738⟩⟩,⟨⟨Z297,(R (R Z4783 u63 63) u127 127),Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5615 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6360,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7304 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4965 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5748 u124 124),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2246,(R Z6536 u28 28),Z2246,Z2246⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z5276 u63 63) u127 127),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5860 u124 124),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6756,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5479 u107 107) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6206,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u126 Z2812 126),(R Z6997 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4836 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2061 104),(R Z6404 u85 85),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2964 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z540,(R Z5025 u107 107),Z540,Z540⟩,⟨Z1421,(R (R Z5778 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2262,Z6578,Z2262,Z2262⟩,⟨Z3443,(R Z7682 u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5306 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6794 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z159,Z4634,Z159,Z159⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5517,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1899,Z6268,Z1899,Z1899⟩,⟨Z2852,(R Z7203 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4871 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,(R (R Z5678 u107 107) u124 124),Z1235,Z1235⟩,⟨(R u104 Z2082 104),Z6446,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7483 u80 80),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z581,(R (R (R Z5056 u63 63) u124 124) u127 127),Z581,Z581⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5803 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2308,Z6642,Z2308,Z2308⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z780,(R Z5361 u124 124),Z780,Z780⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨Z2625,(R Z6822 u85 85),Z2625,Z2625⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z5401 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,(R Z6064 u28 28),Z1770,Z1770⟩,⟨(R u116 Z2698 116),Z6860,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z268,(R (R (R Z4731 u63 63) u124 124) u127 127),Z268,Z268⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5582 u124 124),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u104 Z1951 104),(R Z6326 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7254 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u74 Z472 74),Z4927,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u74 Z1317 74),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2183 u110 110),Z6500,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3323,(R Z7588 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z635,Z5248,Z635,Z635⟩,⟨Z1591,Z5839,Z1591,Z1591⟩,⟨(R Z2425 u63 63),(R Z6721 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3644,Z7779,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4465 u63 63) u127 127),Z35,Z35⟩,⟨(R Z942 u20 20),Z5447,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z6178,Z1822,Z1822⟩,⟨Z2746,(R Z6932 u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z313 7),(R Z4797 u124 124),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1165 71),Z5628,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6368,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2952 121),(R Z7358 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 Z490 74),Z4983,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1374,(R Z5754 u107 107),Z1374,Z1374⟩,⟨Z2250,(R Z6546 u28 28),Z2250,Z2250⟩,⟨Z3380,(R Z7639 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R (R Z5284 u63 63) u107 107) u127 127),Z705,Z705⟩,⟨Z1650,(R Z5866 u124 124),Z1650,Z1650⟩,⟨(R u104 Z2488 104),Z6772,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4592 u107 107),Z88,Z88⟩,⟨(R u84 Z1004 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1862 104),Z6222,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2818 126),Z7006,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4843,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5663 u107 107),Z1217,Z1217⟩,⟨(R u104 Z2069 104),(R Z6412 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3018,(R (R Z7449 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5035 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1428 84),(R Z5784 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2279,Z6590,Z2279,Z2279⟩,⟨Z3470,(R Z7696 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z5320,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5982 u85 85),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,Z6800,Z2570,Z2570⟩,Z4036⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4648 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1032,Z5538,Z1032,Z1032⟩,⟨Z1905,Z6292,Z1905,Z1905⟩,⟨Z2864,Z7208,Z2864,Z2864⟩⟩,⟨⟨Z387,(R Z4881 u124 124),Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5692 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R Z6456 u28 28) u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),(R Z7505 u85 85),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 Z588 74),Z5202,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5809 u107 107) u124 124),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6658,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3524,(R Z7741 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z5369,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z6018,Z1744,Z1744⟩,⟨Z2631,Z6835,Z2631,Z2631⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4368 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R (R Z5407 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z6072,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6870,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z288,Z4745,Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),(R Z6338 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7262,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u74 Z478 74),Z4934,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1341,(R Z5736 u124 124),Z1341,Z1341⟩,⟨Z2200,Z6508,Z2200,Z2200⟩,⟨Z3328,(R Z7593 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨(R Z1604 u127 127),(R Z5848 u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6727,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3651,Z7797,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5463 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1845 104),(R Z6188 u85 85),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2769 u85 85),Z6955,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4804 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1177 u85 85),(R (R Z5637 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u71 Z2018 71),Z6376,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,Z5008,Z503,Z503⟩,⟨Z1385,(R Z5758 u107 107),Z1385,Z1385⟩,⟨Z2254,(R Z6558 u28 28),Z2254,Z2254⟩,⟨Z3386,(R (R Z7651 u28 28) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5291 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5872 u63 63) u124 124) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6782 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5499,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,Z6240,Z1876,Z1876⟩,⟨Z2828,Z7031,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4858 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5669,Z1222,Z1222⟩,⟨(R u104 Z2073 104),Z6420,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3032 57),(R Z7461 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z5042,Z555,Z555⟩,⟨(R u84 Z1437 84),(R (R (R Z5788 u63 63) u124 124) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6602,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩,⟨⟨Z764,Z5327,Z764,Z764⟩,⟨Z1712,(R Z5990 u28 28),Z1712,Z1712⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6807,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4672 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1046,(R Z5551 u107 107),Z1046,Z1046⟩,⟨Z1914,(R Z6300 u80 80),Z1914,Z1914⟩,⟨(R Z2875 u127 127),Z7220,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4887 u124 124),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1270 121),(R Z5703 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z6466 u85 85),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7530 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z606,Z5215,Z606,Z606⟩,⟨Z1555,(R (R Z5814 u107 107) u124 124),Z1555,Z1555⟩,⟨Z2336,Z6670,Z2336,Z2336⟩,⟨Z3548,(R Z7747 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),Z5375,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,Z6036,Z1752,Z1752⟩,⟨(R u116 Z2640 116),(R Z6841 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4249 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z859 u85 85),(R (R Z5388 u107 107) u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1759,Z6048,Z1759,Z1759⟩,⟨(R u116 Z2647 116),Z6848,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4702 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5565 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1923,(R (R Z6312 u28 28) u80 80),Z1923,Z1923⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7241,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4896 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5708 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6482 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7543,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z621,Z5227,Z621,Z621⟩,⟨(R Z1579 u63 63),(R Z5830 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,⟨Z3610,(R Z7755 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4416 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R (R Z5417 u63 63) u124 124) u127 127),Z908,Z908⟩,⟨(R Z1813 u107 107),Z6090,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2731,Z6906,Z2731,Z2731⟩⟩,⟨⟨Z294,(R Z4775 u107 107),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5606 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z6354 u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7274,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4950 u124 124),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1359,Z5743,Z1359,Z1359⟩,⟨Z2243,Z6530,Z2243,Z2243⟩,⟨Z3357,Z7604,Z3357,Z3357⟩⟩,⟨⟨Z654,Z5271,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5855 u124 124),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6753,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3729,Z7837,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4552 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5471 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1852 116),Z6198,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2806 126),(R Z6976 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4825 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R (R Z5646 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2057 104),Z6392,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2961 121),(R Z7436 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R (R Z5020 u63 63) u127 127),Z519,Z519⟩,⟨Z1391,(R Z5772 u124 124),Z1391,Z1391⟩,⟨Z2259,Z6572,Z2259,Z2259⟩,⟨Z3427,(R Z7660 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z5299,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z6789 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3984⟩⟩,⟨⟨⟨Z141,(R (R (R Z4620 u63 63) u107 107) u127 127),Z141,Z141⟩,⟨(R u84 Z1013 84),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1895,Z6258,Z1895,Z1895⟩,⟨Z2848,(R Z7195 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4867 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5674 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2079 104),Z6436,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7470 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z575 74),(R (R Z5050 u63 63) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1464,(R Z5798 u107 107),Z1464,Z1464⟩,⟨(R Z2294 u124 124),Z6628,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3501,Z7727,Z3501,Z3501⟩⟩,⟨⟨Z776,Z5353,Z776,Z776⟩,⟨Z1726,Z6000,Z1726,Z1726⟩,⟨(R u116 Z2602 116),Z6815,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R (R Z5396 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1764,Z6058,Z1764,Z1764⟩,⟨(R u116 Z2693 116),Z6856,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z247,(R Z4714 u124 124),Z247,Z247⟩,⟨Z1121,(R (R Z5576 u63 63) u127 127),Z1121,Z1121⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6320 u80 80),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7249 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u74 Z467 74),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5716 u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u74 Z2166 74),(R Z6494 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3320,(R Z7578 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z629,Z5241,Z629,Z629⟩,⟨Z1584,(R (R Z5834 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2408,Z6718,Z2408,Z2408⟩,⟨Z3635,Z7769,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R Z5442 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z6172,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6913,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z298,Z4789,Z298,Z298⟩,⟨(R u7 Z1149 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z6362 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z487 74),Z4971,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1368,(R (R Z5749 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2247,(R Z6538 u28 28),Z2247,Z2247⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z5279 u107 107),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1637,(R (R (R Z5862 u63 63) u124 124) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6757,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4584 u124 124),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1001 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1857 104),Z6208,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2813 126),(R Z7000 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4837 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R (R (R Z5652 u63 63) u124 124) u127 127),Z1212,Z1212⟩,⟨(R u104 Z2064 104),Z6406,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7445 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z5027 u107 107) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1422 84),Z5779,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2264,Z6580,Z2264,Z2264⟩,⟨Z3445,(R Z7686 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z5308 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6795,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4016 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4636,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5519 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1900,Z6272,Z1900,Z1900⟩,⟨Z2854,Z7204,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z366 71),(R Z4872 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z582,Z5195,Z582,Z582⟩,⟨Z1485,(R (R Z5805 u107 107) u124 124),Z1485,Z1485⟩,⟨Z2310,Z6644,Z2310,Z2310⟩,⟨Z3517,(R Z7737 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z782,(R (R Z5362 u63 63) u127 127),Z782,Z782⟩,⟨Z1739,Z6008,Z1739,Z1739⟩,⟨Z2626,(R Z6826 u85 85),Z2626,Z2626⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R (R Z5402 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,Z6066,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6863,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z269,(R (R (R Z4732 u63 63) u124 124) u127 127),Z269,Z269⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5583 u63 63) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 Z1953 104),(R Z6328 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u116 Z2917 116),Z7257,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u74 Z473 74),Z4931,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u74 Z1322 74),(R Z5730 u124 124),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2194,Z6502,Z2194,Z2194⟩,⟨Z3324,(R Z7589 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z641,Z5251,Z641,Z641⟩,⟨(R Z1601 u127 127),(R Z5841 u124 124),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2427 u63 63),Z6723,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3645,Z7783,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4466 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5452 u124 124),Z943,Z943⟩,⟨Z1827,Z6180,Z1827,Z1827⟩,⟨Z2748,(R (R Z6936 u28 28) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4798 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R Z5631 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6370,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2953 121),Z7392,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4989 u124 124),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1375,(R Z5755 u107 107),Z1375,Z1375⟩,⟨Z2251,(R Z6548 u28 28),Z2251,Z2251⟩,⟨Z3382,(R Z7640 u85 85),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z5285,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5868 u63 63) u124 124) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u104 Z2497 104),Z6775,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5494,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6224,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2821,Z7009,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z332 71),(R Z4847 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z5665,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2070 104),Z6414,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3020 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,Z5036,Z546,Z546⟩,⟨(R u84 Z1431 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2281,Z6592,Z2281,Z2281⟩,⟨Z3471,Z7697,Z3471,Z3471⟩⟩,⟨⟨(R Z754 u80 80),Z5323,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5984 u85 85),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6802,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4654,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1034,Z5545,Z1034,Z1034⟩,⟨Z1908,(R Z6294 u80 80),Z1908,Z1908⟩,⟨(R Z2872 u127 127),Z7211,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1256,(R Z5696 u124 124),Z1256,Z1256⟩,⟨(R u121 Z2115 121),(R Z6460 u85 85),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z7508 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z597 u80 80),Z5204,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R Z1499 u85 85),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6660,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7742 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R Z5371 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z6020,Z1746,Z1746⟩,⟨Z2632,Z6836,Z2632,Z2632⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4369,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z5411 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,Z6074,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6871,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z289,(R Z4749 u124 124),Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5596 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),(R Z6340 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2924 104),Z7265,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4935 u124 124),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1352,(R (R Z5737 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2206,Z6512,Z2206,Z2206⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z649,(R Z5266 u124 124),Z649,Z649⟩,⟨(R Z1605 u127 127),(R (R Z5849 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2449 u107 107),Z6728,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4480 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z5464 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1847 116),Z6190,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2770 u85 85),(R Z6959 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4811 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5639,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6378,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7415 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z509,(R Z5010 u124 124),Z509,Z509⟩,⟨Z1386,(R (R Z5759 u107 107) u124 124),Z1386,Z1386⟩,⟨Z2255,(R Z6560 u28 28),Z2255,Z2255⟩,⟨Z3388,(R Z7652 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5954,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2515 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4614 u107 107) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5502 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1879,Z6244,Z1879,Z1879⟩,⟨Z2829,Z7035,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),(R Z4859 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R Z5670 u124 124),Z1223,Z1223⟩,⟨(R u104 Z2074 104),Z6422,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3033 57),(R Z7462 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z5043,Z564,Z564⟩,⟨(R Z1443 u124 124),(R (R Z5794 u107 107) u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2290 u107 107),Z6614,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3491,Z7708,Z3491,Z3491⟩⟩,⟨⟨Z770,(R Z5338 u124 124),Z770,Z770⟩,⟨Z1718,(R Z5992 u28 28),Z1718,Z1718⟩,⟨(R u116 Z2589 116),(R Z6808 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4056⟩⟩,⟨⟨⟨Z189,(R Z4686 u124 124),Z189,Z189⟩,⟨Z1049,(R Z5553 u107 107),Z1049,Z1049⟩,⟨Z1919,(R (R Z6304 u80 80) u85 85),Z1919,Z1919⟩,⟨(R Z2876 u127 127),Z7223,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4888 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1271 121),(R (R Z5704 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z6468 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7531,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z609,Z5218,Z609,Z609⟩,⟨Z1556,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),Z1556,Z1556⟩,⟨(R Z2342 u110 110),Z6672,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,(R Z7748 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5378,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z6040,Z1753,Z1753⟩,⟨(R u116 Z2642 116),(R Z6842 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4252 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z5389 u63 63) u107 107) u127 127),Z864,Z864⟩,⟨Z1760,Z6052,Z1760,Z1760⟩,⟨(R u116 Z2649 116),Z6849,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5570 u124 124),Z1088,Z1088⟩,⟨Z1924,(R Z6314 u80 80),Z1924,Z1924⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z7244,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4897 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5710,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6484 u85 85),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨Z623,(R Z5233 u124 124),Z623,Z623⟩,⟨Z1580,(R (R Z5831 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2401,Z6714,Z2401,Z2401⟩,⟨Z3613,(R Z7763 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z5427,Z915,Z915⟩,⟨Z1814,Z6092,Z1814,Z1814⟩,⟨Z2732,(R Z6907 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z295,Z4777,Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5607 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6356 u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7275,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4951 u63 63) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1361,(R Z5745 u124 124),Z1361,Z1361⟩,⟨Z2244,Z6532,Z2244,Z2244⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5273,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5858 u124 124),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,(R Z6754 u28 28),Z2454,Z2454⟩,⟨Z3732,Z7850,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4554 u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z998 84),(R (R Z5472 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1854 116),Z6200,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2807 126),(R Z6978 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4828,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R Z5648 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2058 104),Z6398,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),(R Z7437 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z522,(R Z5022 u107 107),Z522,Z522⟩,⟨Z1392,(R (R Z5773 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2260,Z6574,Z2260,Z2260⟩,⟨Z3428,(R Z7663 u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R Z5301 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5970 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z6790 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4004⟩⟩,⟨⟨⟨Z152,Z4632,Z152,Z152⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5510,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1897,Z6260,Z1897,Z1897⟩,⟨(R Z2850 u63 63),(R Z7198 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4869 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z5676 u107 107),Z1228,Z1228⟩,⟨(R u104 Z2080 104),Z6438,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7471 u80 80),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z576 74),(R Z5052 u124 124),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5800 u107 107) u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z6632,Z2295,Z2295⟩,⟨Z3503,Z7729,Z3503,Z3503⟩⟩,⟨⟨Z777,Z5356,Z777,Z777⟩,⟨Z1729,Z6002,Z1729,Z1729⟩,⟨Z2611,(R Z6818 u85 85),Z2611,Z2611⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z5397,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6857,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z265,(R Z4716 u124 124),Z265,Z265⟩,⟨(R (R Z1123 u85 85) u94 94),Z5577,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6322 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u104 Z2912 104),(R Z7250 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u74 Z469 74),Z4921,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5718 u107 107),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u74 Z2171 74),(R Z6496 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3321,Z7579,Z3321,Z3321⟩⟩,⟨⟨Z631,(R Z5245 u124 124),Z631,Z631⟩,⟨Z1585,(R Z5835 u124 124),Z1585,Z1585⟩,⟨Z2412,(R Z6719 u85 85),Z2412,Z2412⟩,⟨Z3641,Z7772,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4453,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5444,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,(R Z6174 u80 80),Z1818,Z1818⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6920 u85 85),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4790 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5623 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R Z6364 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R (R Z7333 u28 28) u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4977 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1372,(R Z5750 u124 124),Z1372,Z1372⟩,⟨Z2248,(R Z6542 u28 28),Z2248,Z2248⟩,⟨Z3376,Z7627,Z3376,Z3376⟩⟩,⟨⟨(R u74 Z683 74),(R Z5281 u107 107),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1639,(R Z5864 u124 124),Z1639,Z1639⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6760,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3820⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4588 u63 63) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1002 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1860 116),Z6212,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2815 126),Z7001,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4840 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R Z5661 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2067 104),Z6408,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1425 84),(R Z5781 u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2266,Z6586,Z2266,Z2266⟩,⟨Z3447,(R Z7689 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5309 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6798,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4026⟩⟩,⟨⟨⟨Z163,(R Z4644 u124 124),Z163,Z163⟩,⟨Z1027,(R (R Z5520 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1902,Z6280,Z1902,Z1902⟩,⟨Z2855,(R Z7205 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4874 u107 107) u124 124),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),(R (R Z5686 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6452 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7494,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u74 Z586 74),Z5197,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2313,Z6650,Z2313,Z2313⟩,⟨Z3519,(R Z7738 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z783,Z5366,Z783,Z783⟩,⟨Z1740,Z6014,Z1740,Z1740⟩,⟨Z2629,Z6831,Z2629,Z2629⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5404,Z897,Z897⟩,⟨Z1773,Z6068,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6865,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z270,Z4741,Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z5584 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1954 104),(R Z6334 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2920 104),Z7258,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u74 Z476 74),Z4932,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u74 Z1328 74),Z5732,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2196,Z6504,Z2196,Z2196⟩,⟨Z3325,(R Z7590 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z644,(R Z5256 u124 124),Z644,Z644⟩,⟨(R Z1602 u127 127),(R (R Z5842 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,Z6724,Z2429,Z2429⟩,⟨Z3647,Z7791,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4467 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z944 84),Z5459,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1833,Z6182,Z1833,Z1833⟩,⟨Z2766,(R Z6942 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z315 7),Z4800,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5634,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6372,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2954 121),(R Z7407 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4990 u63 63) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1379,(R Z5756 u107 107),Z1379,Z1379⟩,⟨Z2252,(R Z6554 u28 28),Z2252,Z2252⟩,⟨Z3384,(R (R Z7645 u28 28) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z5288,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u94 94),(R Z5869 u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6779 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5497 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1864 116),Z6232,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2825,Z7012,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4848 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z5666,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2071 104),Z6416,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),(R Z7457 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,(R Z5040 u124 124),Z551,Z551⟩,⟨Z1432,(R Z5786 u124 124),Z1432,Z1432⟩,⟨Z2283,Z6598,Z2283,Z2283⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨Z759,(R Z5325 u124 124),Z759,Z759⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6805,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4666 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1038,(R Z5549 u124 124),Z1038,Z1038⟩,⟨Z1909,(R Z6296 u80 80),Z1909,Z1909⟩,⟨(R Z2873 u127 127),(R Z7217 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4883,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5698,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z6462 u85 85),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z7518,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R Z5206 u124 124),Z599,Z599⟩,⟨Z1553,(R (R Z5812 u107 107) u124 124),Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6662,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7744 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5372 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z6026,Z1749,Z1749⟩,⟨Z2633,(R Z6839 u28 28),Z2633,Z2633⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R Z5413 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1789,Z6076,Z1789,Z1789⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6878,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z290,(R (R Z4750 u63 63) u127 127),Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1966 104),(R Z6348 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4936 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1353,Z5739,Z1353,Z1353⟩,⟨Z2207,Z6518,Z2207,Z2207⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z650,(R (R Z5267 u63 63) u127 127),Z650,Z650⟩,⟨Z1606,(R (R Z5851 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6749 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3663,Z7802,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),Z5466,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1849 104),Z6192,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2771 u85 85),(R Z6961 u28 28),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4812 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z5641 u124 124),Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6380,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),(R Z7416 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z514,(R (R Z5011 u63 63) u127 127),Z514,Z514⟩,⟨Z1388,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1388,Z1388⟩,⟨Z2256,(R Z6566 u28 28),Z2256,Z2256⟩,⟨Z3390,(R Z7656 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z5294,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6785 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4616 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5504 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,(R Z6248 u85 85),Z1885,Z1885⟩,⟨Z2831,(R Z7178 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z337 7),Z4861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R (R Z5671 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u104 Z2076 104),Z6424,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3034 57),(R Z7464 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z5045 u124 124),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z1447,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R (R Z2291 u107 107) u124 124),Z6618,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3495,Z7712,Z3495,Z3495⟩⟩,⟨⟨Z771,Z5341,Z771,Z771⟩,⟨Z1720,Z5994,Z1720,Z1720⟩,⟨(R u116 Z2590 116),Z6810,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5557 u107 107) u124 124),Z1076,Z1076⟩,⟨Z1920,(R Z6306 u80 80),Z1920,Z1920⟩,⟨(R Z2877 u127 127),(R Z7227 u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4892 u124 124),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1274 121),(R Z5705 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u107 107),(R Z6472 u85 85),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3304 126),Z7535,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z615,(R Z5220 u124 124),Z615,Z615⟩,⟨Z1574,(R (R Z5822 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2344 u110 110),Z6690,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3559,(R Z7750 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u65 Z845 65),(R Z5380 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z6042 u80 80),Z1755,Z1755⟩,⟨(R u116 Z2644 116),(R Z6844 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33927 ok33927)
