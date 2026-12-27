import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080958476085461003) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 126455917625396) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 134701986414640) (lf 5033730115) (lf 5033730115)) (lf 1071983720075411622)) (node (node (lf 80999653353768227677749252) (lf 1053967664244621323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 1080980466318344246) (lf 11879620745) (lf 11879620745)) (node (lf 1053962173263995074) (lf 675616916899020812) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856913457)) (node (node (lf 1812111379) (lf 7527046286976412385308) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 1116998268757999680) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 909809595080851478) (lf 6107586627) (lf 6107586627)) (lf 17249018097)) (node (node (lf 85232590957989897410068490) (lf 11543167020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4353710854812276670486) (lf 9150611997831264501844) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 53332690034719) (lf 8781559997477323096102) (lf 53332690034719) (lf 53332690034719)) (lf 3211569))) (node (node (node (lf 1204359) (lf 9060483126) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8412697181293080428596) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 134705073422430) (lf 55531042021443) (lf 55531042021443)) (lf 131407546245291)) (node (node (lf 918828892453707908) (lf 7527082313574408159256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267569981440010) (lf 1080990361923141686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 7674638245168773726220) (lf 114912724033677) (lf 114912724033677)) (lf 974947)) (node (node (lf 29139004465157) (lf 1116978477548355612) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124835161333678096) (lf 125358553464916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734747664404) (lf 7674755346455666966554) (lf 46734747664404) (lf 46734747664404)) (lf 3326217)) (node (node (lf 18143888236557) (lf 11543511084) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293674) (lf 1035953265466703968) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287299617) (lf 7453367408067613327408) (lf 53332287299617) (lf 53332287299617)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 786439) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8855491096656953032756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839618) (lf 7453250292487068925960) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175177901)) (node (node (lf 1695889) (lf 112160387203096) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 8634031091878768312378) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 909817289648668692) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686353) (lf 126459138850916) (lf 16174686353) (lf 16174686353)) (node (lf 122060287918230) (lf 7453376406470775062560) (lf 122060287918230) (lf 122060287918230)) (lf 3162391)) (node (node (lf 4228128799) (lf 1053936877919010860) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 134699302060040) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772475619) (lf 1071967774337515594) (lf 15772475619) (lf 15772475619)) (lf 3342687))) (node (node (node (lf 1122313) (lf 1117004865827602439) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 15301640246) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 720652908340871180) (lf 1663051) (lf 1663051)) (lf 16175194347)) (node (node (lf 3288604689) (lf 8634031073187070640152) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 128655746220096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 118754235842580) (lf 62128917192783) (lf 62128917192783)) (lf 2105589)) (node (node (lf 119307817394313) (lf 8855464061865049227292) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557179428) (lf 1117004865827766348) (lf 3557179428) (lf 3557179428)) (node (lf 50033349713947) (lf 7453367401470543560740) (lf 50033349713947) (lf 50033349713947)) (lf 3293473)) (node (node (lf 14966579351) (lf 8633913994989921583156) (lf 14966579351) (lf 14966579351)) (node (lf 35738289045536) (lf 134700241584150) (lf 35738289045536) (lf 35738289045536)) (lf 1892455) (lf 810733698323546123)))) (node (node (node (node (lf 286727) (lf 981883683873701940) (lf 286727) (lf 286727)) (node (lf 7084274890716363292816) (lf 8043699249423435006004) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13356277955) (lf 1103492972131467326) (lf 13356277955) (lf 13356277955)) (lf 66528037642341)) (node (node (lf 95117487743109) (lf 1117018059967332363) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 1053962166686400566) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 7305604284502109274124) (lf 44535388921869) (lf 44535388921869)) (lf 62129789599792)) (node (node (lf 12013723795) (lf 7527082315773431414812) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 9150639008433912496192) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 828750302701420570) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 102814874558611) (lf 1026915279751790636) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 8855491114249139077204) (lf 12416622745) (lf 12416622745)) (node (lf 1576312652513787934) (lf 7453340383171314171946) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3326257))) (node (node (node (lf 1597587) (lf 954865381221548043) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1026919677798645812) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 630578721601978376) (lf 55531042021381) (lf 55531042021381)) (lf 129207851638955)) (node (node (lf 647185) (lf 918817891968008216) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 105565599039546) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 7453376395475658784780) (lf 936861435992506508) (lf 936861435992506508)) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 8633913981795782049820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 136353669906516) (lf 132503030849709) (lf 132503030849709)) (node (lf 134154714497220) (lf 6272631663363885400096) (lf 134154714497220) (lf 134154714497220)) (lf 3293453)) (node (node (lf 17594132414476) (lf 131952938975276) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276699) (lf 1117019159478976608) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332220182560) (lf 7969903263730184568880) (lf 53332220182560) (lf 53332220182560)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 12482723894) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 7453340364479616499720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8855504637150434525356)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 8486529196882861523002) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027448519) (lf 909823886718533652) (lf 14027448519) (lf 14027448519)) (lf 7986798647)) (node (node (lf 48929945346057) (lf 8486457122796149047324) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691421747) (lf 128658296356966) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 8191264183819008819232) (lf 66526963769429) (lf 66526963769429)) (lf 3293463)) (node (node (lf 6375596059) (lf 9150638997438796218412) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1103490769752735756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 8191264200311683235902) (lf 1876069) (lf 1876069)) (lf 3244399))) (node (node (node (lf 1188959098322862084) (lf 1053958870097805396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 16643981366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 792710503452540940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058031)) (node (node (lf 10805715085) (lf 8634058094784834912280) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8486421113790339317824) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 7453232285785140805654) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17248936159)) (node (node (lf 972878685320454294) (lf 9150620974244193681436) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 101716973740197) (lf 981901273442500692) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033282596890) (lf 8781559996377811468324) (lf 50033282596890) (lf 50033282596890)) (lf 3162407)) (node (node (lf 35736342732825) (lf 8043645206227906461748) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389089) (lf 1103490771094913056) (lf 106115691389089) (lf 106115691389089)) (lf 61029942616103) (lf 1026906483658555403)))) (node (node (node (node (lf 286739) (lf 1053941277911760948) (lf 286739) (lf 286739)) (node (lf 864779649745617040) (lf 9150503893848021368884) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13624729795) (lf 1103492972668338246) (lf 13624729795) (lf 13624729795)) (lf 1925227)) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 126450683084854) (lf 32438747504683) (lf 32438747504683)) (node (lf 43985633099788) (lf 7453205258689818394636) (lf 43985633099788) (lf 43985633099788)) (lf 141303419363505)) (node (node (lf 945853788618670227) (lf 8633886960198017777692) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1450033) (lf 13690994764) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 7453232287984164061210) (lf 1728659) (lf 1728659)) (lf 3260675)) (node (node (lf 120409073901723) (lf 1116987273641377836) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 1053962166686449754) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 7674755355251759988778) (lf 14967070879) (lf 14967070879)) (lf 3309887))) (node (node (node (lf 872488965) (lf 918839882200645643) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1116991671688233012) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565911115702276) (lf 828744803935240200) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1062978719843958954)) (node (node (lf 385031) (lf 1116976278525100056) (lf 385031) (lf 385031)) (node (lf 837765199746654370) (lf 12483035194) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695823) (lf 972854492306014220) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460909) (lf 128657491050586) (lf 12953460909) (lf 12953460909)) (node (lf 14967054535) (lf 7453250305681208459296) (lf 14967054535) (lf 14967054535)) (lf 3244303)) (node (node (lf 87971467575436) (lf 9150503889449974857772) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 8634112179761805312100) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181492323) (lf 972874283515314224) (lf 7181492323) (lf 7181492323)) (lf 3211601))) (node (node (node (lf 73735) (lf 15704580202) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 918839882200645686) (lf 11611185285) (lf 11611185285)) (node (lf 1468216364241534982) (lf 7674755336560062316552) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 62129856929839)) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 9150639005135377612858) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 909831583300042772) (lf 14966972619) (lf 14966972619)) (lf 8121139304)) (node (node (lf 48930482233353) (lf 8634058096983858167836) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691405347) (lf 136355146301546) (lf 3691405347) (lf 3691405347)) (node (lf 1549304248486494232) (lf 972865487422292000) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3244315)) (node (node (lf 10805829787) (lf 98962489393204) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 1103512759985618956) (lf 12953575583) (lf 12953575583)) (node (lf 55531914428452) (lf 909834883848290372) (lf 55531914428452) (lf 55531914428452)) (lf 3342703))) (node (node (node (lf 10268844169) (lf 1117012563415990362) (lf 10268844169) (lf 10268844169)) (node (lf 1035923583015338118) (lf 1035940071326974006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 891789696731086860) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831)) (node (node (lf 11879456905) (lf 1080947480969609240) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 8412670166292385923136) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 972878684648833046) (lf 132505178579089) (lf 132505178579089)) (lf 17181819102)) (node (node (lf 32437673631771) (lf 810742494550982700) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152768102564) (lf 1026937269984690260) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410684874907) (lf 7453340380972290916390) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 53330676293657) (lf 8633941016587685855284) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 1103503965234642976) (lf 106115288670369) (lf 106115288670369)) (lf 131407143526599) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 1105974) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 8634031088580233429044) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 134703731245130) (lf 15235375299) (lf 15235375299)) (lf 60480320978986)) (node (node (lf 774704907479523460) (lf 774702705234247704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831861283) (lf 1035953265466703926) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 828755799320117260) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 918820090991263772) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 131955086458956) (lf 62125695672337) (lf 62125695672337)) (node (lf 46734814781461) (lf 909828290133966874) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 981886983952629915) (lf 9150449846254446313516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 8855464095949909688410) (lf 1531963) (lf 1531963)) (node (lf 1826975) (lf 8781559999676346351658) (lf 1826975) (lf 1826975)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 14227767303) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 9150611980239078457396) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 7453178234893030866952) (lf 125908377247941) (lf 125908377247941)) (lf 15906726093)) (node (node (lf 81605370723245044590002182) (lf 7527136356769936703512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064422562) (lf 131953878499386) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449747535) (lf 101165404733460) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 10671562903) (lf 10469769244) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 15435874400) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967005335) (lf 909828290536620064) (lf 14967005335) (lf 14967005335)) (lf 3178773)) (node (node (lf 10738704524) (lf 9150539918246993887276) (lf 10738704524) (lf 10738704524)) (node (lf 35738356244535) (lf 9150639029324633423974) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 936859785516154954) (lf 15504023779) (lf 15504023779)) (lf 3211609))) (node (node (node (lf 1122439) (lf 16643981323) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 13690830902) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 8781559980984648679432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13503521126143666798638)) (node (node (lf 5435957261) (lf 8855355973274968883224) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 119859653066816) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 972888576092618772) (lf 16040845519) (lf 16040845519)) (lf 140754200461496)) (node (node (lf 101715094462601) (lf 1080949679992864796) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 9150539935839179931724) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026649) (lf 8191120070829955956772) (lf 136903762026649) (lf 136903762026649)) (lf 3178785)) (node (node (lf 10671579287) (lf 1080962874132054068) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 134702925594644) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 936859780147445834) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 125353386082315))) (node (node (node (lf 352267) (lf 126452897726560) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 116554675683382) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 999876089398591500) (lf 129207314768067) (lf 129207314768067)) (lf 16040911023)) (node (node (lf 14027202705) (lf 8855491081263790243864) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 9150539929242110165056) (lf 7449468967) (lf 7449468967)) (node (lf 131955422773392) (lf 891795196571336726) (lf 131955422773392) (lf 131955422773392)) (lf 15973728446)) (node (node (lf 50031738707987) (lf 810742497369554988) (lf 50031738707987) (lf 50031738707987)) (node (lf 279253416822489110) (lf 1117009263874277460) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 120410617757850) (lf 7674755353052736733222) (lf 120410617757850) (lf 120410617757850)) (lf 3244331)) (node (node (lf 87046201075363972919820304) (lf 116560312827956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620231053472) (lf 1103492970520854566) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 130857387704518) (lf 954857684640038923))))) (node (node (node (node (node (lf 155653) (lf 864790088797028363) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 128654940913716) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033746499) (lf 134703731900490) (lf 5033746499) (lf 5033746499)) (lf 62129454243941)) (node (node (lf 81000833945388945089052676) (lf 1080989262411497483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1117009263874179126) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173398212802) (lf 6125012663782550487052) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129856716849)) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 9150611986836148224064) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 8781559988681230073878) (lf 6107586579) (lf 6107586579)) (lf 17249018049)) (node (node (lf 87421711769747) (lf 954857684640120876) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 8634112170965712289876) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 972868785957175334) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244337))) (node (node (node (lf 1335431) (lf 125351036895243) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 8486484157588052852788) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 630578715964833800) (lf 55531042086981) (lf 55531042086981)) (lf 131407411962059)) (node (node (lf 139275) (lf 8412526029114077249560) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 1080992560946430006) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 909828289194442764) (lf 130306155323533) (lf 130306155323533)) (lf 974931)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333661712) (lf 126458065109076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48384216432660) (lf 8191264180520473935898) (lf 48384216432660) (lf 48384216432660)) (lf 3178765)) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293658) (lf 1053967664244621408) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901328) (lf 882802290967740464) (lf 53332622901328) (lf 53332622901328)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 1106016) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 9150639001836842729524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284410613892) (lf 7453277314084833198088) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906676941)) (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 8634058113476532584506) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 909818389160312852) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 48929945346069) (lf 8633995046589074866204) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607889) (lf 128658162139236) (lf 132504104607889) (lf 132504104607889)) (node (lf 118761350283414) (lf 7969885240535582031904) (lf 118761350283414) (lf 118761350283414)) (lf 3211543)) (node (node (lf 6375612447) (lf 1080958476085887020) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 134699569807372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 882809987549134910) (lf 15772442819) (lf 15772442819)) (lf 3309929))) (node (node (node (lf 13745036271621) (lf 116557293027412) (lf 13745036271621) (lf 13745036271621)) (node (lf 56628540203047) (lf 15435874358) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 738667307118788620) (lf 58829979623499) (lf 58829979623499)) (lf 132507192090831)) (node (node (lf 5436088337) (lf 9150539907251877609496) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 131954281152576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 7453178242589612261398) (lf 62128917192781) (lf 62128917192781)) (lf 2105581)) (node (node (lf 119309428072601) (lf 9150611967044938924060) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557179412) (lf 8634103159368411021388) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083914) (lf 7674755351953225105444) (lf 51683154083914) (lf 51683154083914)) (lf 3178789)) (node (node (lf 14966841503) (lf 105565196386356) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 1103469879971020826) (lf 35738289045536) (lf 35738289045536)) (lf 57731273482279) (lf 837755296490422283)))) (node (node (node (node (lf 155659) (lf 98965106982964) (lf 155659) (lf 155659)) (node (lf 725166411895472272) (lf 918833286473154612) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13624713411) (lf 134702925938750) (lf 13624713411) (lf 13624713411)) (lf 1621357445551800420)) (node (node (lf 95118293082253) (lf 1080992560946429963) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166211170440) (lf 1080983764853276726) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 62129386946608)) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 9150666030031676768320) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7453205266386399789082) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 120407060603027) (lf 1035922479140749356) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 9150639019429028773972) (lf 16711622837) (lf 16711622837)) (node (lf 1576312102422429726) (lf 7453367404769078444074) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211583))) (node (node (node (lf 1597603) (lf 1026922976333217803) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1035926877187604532) (lf 12013854883) (lf 12013854883)) (node (lf 11953868503918561476612) (lf 101164196724744) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1071986469458690250)) (node (node (lf 253963) (lf 954846689523843096) (lf 253963) (lf 253963)) (node (lf 129205167038635) (lf 112162668904506) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697804) (lf 7674755338759085572108) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 679987)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 14630518874) (lf 12953460911) (lf 12953460911)) (node (lf 134154915848388) (lf 7453223284083444187168) (lf 134154915848388) (lf 134154915848388)) (lf 3326221)) (node (node (lf 15944663597068) (lf 136350985551916) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911211163) (lf 1080992560946430048) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 8191264192615101841456) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 1026922976333217846) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 7453367386077380771848) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1957999)) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 8855464078357723643962) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966989007) (lf 96764002959380) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 18143619751945) (lf 8634031075386093895708) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 909815092638990368) (lf 53332287332377) (lf 53332287332377)) (lf 3326231)) (node (node (lf 4228112407) (lf 864790088797044788) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 1103492968776024076) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731139018789) (lf 909831585313407038) (lf 57731139018789) (lf 57731139018789)) (lf 3260783))) (node (node (node (lf 1188963496369373188) (lf 1053958868151468043) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912193109417990) (lf 954875276826345526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 101164465160204) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175194319)) (node (node (lf 11879456909) (lf 8855419023669752184856) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8855355995265201438784) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 7453250300183650320406) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248936127)) (node (node (lf 972878684850667656) (lf 8855491083462813499420) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1098979476296319140) (lf 8412697198885266473044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066955) (lf 7453250308979743342630) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 53328528777241) (lf 864790090944610356) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691323553) (lf 1103492970118201376) (lf 106115691323553) (lf 106115691323553)) (lf 65427989127207) (lf 1053928083772227612)))) (node (node (node (node (lf 548883) (lf 1053941275965161483) (lf 548883) (lf 548883)) (node (lf 864779649611399312) (lf 954862083492184116) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161600707) (lf 1103496271203270726) (lf 14161600707) (lf 14161600707)) (lf 61030076801099)) (node (node (lf 112710479093893) (lf 7527046284777389129752) (lf 112710479093893) (lf 112710479093893)) (node (lf 58826892337187) (lf 128649974775862) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336164282380) (lf 6272631652368769122316) (lf 42336164282380) (lf 42336164282380)) (lf 132507191877809)) (node (node (lf 29138736029715) (lf 8855247889082935050268) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 125358016593996) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 7305676349792728727578) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184537) (lf 1080983764853325914) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 7969903260431649685546) (lf 14967070927) (lf 14967070927)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 1026926277217255488) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8486529193584326639668) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 7453160220494521352200) (lf 117111747289283) (lf 117111747289283)) (lf 1071985919098699946)) (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465227) (lf 101165136265236) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 10256632912558071889926) (lf 112160655638556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879686289) (lf 131956025983066) (lf 11879686289) (lf 11879686289)) (node (lf 14967054487) (lf 7453277327278972731424) (lf 14967054487) (lf 14967054487)) (lf 3260687)) (node (node (lf 10738704538) (lf 8043735273822407524396) (lf 10738704538) (lf 10738704538)) (node (lf 104466155389082) (lf 9150621013826612281444) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913024067) (lf 909831590682116158) (lf 6913024067) (lf 6913024067)) (lf 3244369))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 954868679756480566) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 7969903241739952013320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856897103)) (node (node (lf 1140957193) (lf 8043699234030272217112) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 9150666026733141884986) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 972885277557686292) (lf 16040714443) (lf 16040714443)) (lf 8121139288)) (node (node (lf 88520954929289) (lf 1026906483659112476) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 16711885013) (lf 7453232293481722200100) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 10805829783) (lf 1026919677798301748) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 134700912082964) (lf 12819325103) (lf 12819325103)) (node (lf 57181383196708) (lf 936856481612562500) (lf 57181383196708) (lf 57181383196708)) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 125351037239303) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 1053954470104891446) (lf 11879637157) (lf 11879637157)) (node (lf 129206375243971) (lf 909804095509004300) (lf 129206375243971) (lf 129206375243971)) (lf 16040943823)) (node (node (lf 14026940553) (lf 8634103130781108699160) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 8486457142587358347328) (lf 4228243499) (lf 4228243499)) (node (lf 131955422773452) (lf 7453340372176197894166) (lf 131955422773452) (lf 131955422773452)) (lf 17181819070)) (node (node (lf 50029859676187) (lf 98967589650476) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638307680295) (lf 1035944469373648980) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489244874) (lf 7453367402570055188518) (lf 122060489244874) (lf 122060489244874)) (lf 3326247)) (node (node (lf 53330676293649) (lf 8855301945472603127860) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197695649) (lf 134700912672800) (lf 141300197695649) (lf 141300197695649)) (lf 131407143526567) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 442379) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8855392017465150701620) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1103503968455868496) (lf 1613893) (lf 1613893)) (lf 60480320782378)) (node (node (lf 918820095555379332) (lf 9150359763266782461976) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90067113590792198824411146) (lf 1053967664244621366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 7305676342096147333132) (lf 130305886871749) (lf 130305886871749)) (lf 9445818464107209818288)) (node (node (lf 46731190542357) (lf 85768349859868) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 136353133035596) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 7453340374375221149722) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 981886983952621714) (lf 112161729380396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576115739) (lf 9150612001129799385178) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 972870984980430890) (lf 53332690018385) (lf 53332690018385)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 8634112153373526245428) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 7453205256490795139080) (lf 117111747289221) (lf 117111747289221)) (lf 15906726061)) (node (node (lf 1187975) (lf 7822284261949826400280) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 909811792090447892) (lf 5302214727) (lf 5302214727)) (lf 134155586912434)) (node (node (lf 711652314142883974) (lf 125354795368476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833297) (lf 15704342624) (lf 132503030833297) (lf 132503030833297)) (node (lf 14161600663) (lf 7453340377673756033056) (lf 14161600663) (lf 14161600663)) (lf 3195157)) (node (node (lf 1302559) (lf 981879283209945132) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 9150666053121420951658) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 972888582535184458) (lf 15772459235) (lf 15772459235)) (lf 3162463))) (node (node (node (lf 1237127) (lf 1026932871938015243) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 14227767350) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777987) (lf 936823496263729160) (lf 15503777987) (lf 15503777987)) (lf 13503521126143398363182)) (node (node (lf 2214731785) (lf 9150503878454858579992) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 12885688384) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 999910174259494932) (lf 1712209) (lf 1712209)) (lf 1153058410180837560)) (node (node (lf 119307280507017) (lf 1116978477548699676) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 981896875395989580) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204568) (lf 7453277329477995986980) (lf 136354006204568) (lf 136354006204568)) (lf 3211553)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 134704133701652) (lf 35738356162593) (lf 35738356162593)) (lf 1099004218327990436) (lf 128651921014795))) (node (node (node (lf 614411) (lf 128651921014880) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 1026937269984591926) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 76972793430028) (lf 981897982156300482) (lf 981897982156300482)) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 9150638986443679940632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 8634058116775067467840) (lf 7449600047) (lf 7449600047)) (node (lf 131955422757008) (lf 7674755344256643710998) (lf 131955422757008) (lf 131955422757008)) (lf 2105593)) (node (node (lf 85231410240267290920763402) (lf 8633886968994110799916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576742) (lf 8486529211176512684116) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 999919527894007962) (lf 7969903258232626429990) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 119858847760436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027619828400288) (lf 134701315325990) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 130857387704486) (lf 94564442800139))))) (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 131953475846196) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570650179) (lf 134704134553680) (lf 5570650179) (lf 5570650179)) (lf 66527500755045)) (node (node (lf 81000834017446539126980612) (lf 1117018059967332359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 119853210615862) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (lf 62129454063665)) (node (node (lf 5570256915) (lf 9150359765465805717532) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 8855473088855513284672) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 936831192845123606) (lf 1745107) (lf 1745107)) (lf 17248952513)) (node (node (lf 102815008792731) (lf 981879282806997036) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288703129) (lf 8855473099850629562452) (lf 106115288703129) (lf 106115288703129)) (node (lf 1576312652513886238) (lf 7453277332776530870314) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3260721))) (node (node (node (lf 1597575) (lf 131948911968267) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8634058110177997701172) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 6272523563778688778248) (lf 46734412128261) (lf 46734412128261)) (lf 131407411962027)) (node (node (lf 253969) (lf 9150395792063801491480) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 1117021358502264886) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 7453340366678639755276) (lf 130305886822541) (lf 130305886822541)) (lf 974899)) (node (node (lf 46732801122309) (lf 837755299040804892) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 128657088397396) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 909811794104107034) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195149)) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 1080989262411497568) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622901280) (lf 7453376415266868084784) (lf 53332622901280) (lf 53332622901280)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 786443) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 9150666023434607001652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878448541828) (lf 909828288926007304) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676909)) (node (node (lf 1433735) (lf 119856968712216) (lf 1433735) (lf 1433735)) (node (lf 26391299309604) (lf 1053944574500405306) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449862223) (lf 909820588183601172) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 18143619768329) (lf 9150503880653881835548) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 131956697071716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122059885166742) (lf 7674755349754201849888) (lf 122059885166742) (lf 122059885166742)) (lf 3227927)) (node (node (lf 2080595991) (lf 1116987273641721900) (lf 2080595991) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 1103466580496564236) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772442787) (lf 7453376422963449479230) (lf 15772442787) (lf 15772442787)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 116554675683339) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 15704342582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 747674506507747340) (lf 58829979639883) (lf 58829979639883)) (lf 16175194343)) (node (node (lf 5436219409) (lf 981868288093667352) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 136352327729216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418129) (lf 7453205264187376533526) (lf 62127843418129) (lf 62127843418129)) (lf 2007277)) (node (node (lf 119309428007049) (lf 8634112140179386712092) (lf 119309428007049) (lf 119309428007049)) (node (lf 29140413874196) (lf 9150611993433217990732) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083866) (lf 7969903257133114802212) (lf 51683154083866) (lf 51683154083866)) (lf 3195173)) (node (node (lf 1318945) (lf 7527136372163099492404) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 1103492969715548186) (lf 4362469408) (lf 4362469408)) (lf 65428391796839) (lf 85770967449628)))) (node (node (node (node (lf 286731) (lf 98962489376779) (lf 286731) (lf 286731)) (node (lf 864779649745649816) (lf 8412634130898297126964) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 14161584323) (lf 1103503967650562116) (lf 14161584323) (lf 14161584323)) (lf 1621361844068098150)) (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275464) (lf 1117012562409111606) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388872717) (lf 8781343810401557757964) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107185)) (node (node (lf 12013756563) (lf 8412526031313100505116) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 6272631660065350516762) (lf 1794259) (lf 1794259)) (lf 3227907)) (node (node (lf 120409073885339) (lf 1053936877918666796) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614280857) (lf 9150666041026793046100) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070927) (lf 882798992432857130) (lf 14967070927) (lf 14967070927)) (lf 3244351))) (node (node (node (lf 873787397950718084) (lf 12885426183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 1053941275965521972) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512599404548) (lf 909801896485748744) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1071986469458690218)) (node (node (lf 385035) (lf 1026904284635512856) (lf 385035) (lf 385035)) (node (lf 129204361715875) (lf 116560715481146) (lf 129204361715875) (lf 129204361715875)) (node (lf 1062962225558880396) (lf 909804097522712588) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 64877763379250)) (node (node (lf 30238650343447) (lf 864776896805077020) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686383) (lf 125358956118106) (lf 16174686383) (lf 16174686383)) (node (lf 14967054547) (lf 7453232291282698944544) (lf 14967054547) (lf 14967054547)) (lf 3162383)) (node (node (lf 17594132365324) (lf 7822338316140471222316) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816351084699) (lf 1117021358502264928) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 909823888732012592) (lf 6913040483) (lf 6913040483)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 1116994970222805046) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 7453376393276635529224) (lf 1630279) (lf 1630279)) (lf 62129856929895)) (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 9150611983537613340730) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 111063023042580) (lf 16040730831) (lf 16040730831)) (lf 66528440295513)) (node (node (lf 48930482233365) (lf 8855392004271011168284) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 8781559994178788212768) (lf 66526426865689) (lf 66526426865689)) (lf 3162395)) (node (node (lf 6375596055) (lf 12080037940) (lf 6375596055) (lf 6375596055)) (node (lf 12953575611) (lf 1103496267310956556) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442500) (lf 972881980096708670) (lf 57181383442500) (lf 57181383442500)) (lf 3285391))) (node (node (node (lf 1188963496839159814) (lf 1117009263874179079) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 88859811120685952352403462) (lf 981896874993221686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 855760899175251980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194287)) (node (node (lf 14026940557) (lf 1026904284635856920) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 9150503900445091135552) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 7453277321781414592534) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17248805055)) (node (node (lf 972878685320454280) (lf 9150638988642703196188) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 134152768102578) (lf 8634058127770183745620) (lf 134152768102578) (lf 134152768102578)) (node (lf 122610245066907) (lf 7453277330577507614758) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 53330676293661) (lf 8412580087702768582708) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 1103496268653133856) (lf 141300197744817) (lf 141300197744817)) (lf 57731273252903) (lf 1053928081825431563)))) (node (node (node (node (lf 548899) (lf 1080962875676033076) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8412670159695316156468) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 134703462809670) (lf 15235342531) (lf 15235342531)) (lf 61030076604459)) (node (node (lf 112711552835717) (lf 7822194189957278826520) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 131948912312374) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633050636) (lf 7453223273088327909388) (lf 43985633050636) (lf 43985633050636)) (lf 1153054011731837136)) (node (node (lf 29139004465171) (lf 9150395794262824747036) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 126457528238156) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 7453250302382673575962) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 837756402579759250) (lf 9150422824656682041388) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 1117012562409160794) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 8191264189316566958122) (lf 14967070879) (lf 14967070879)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 1026926274868150283) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 8634103146174271488052) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 675614717875765256) (lf 125907840311491) (lf 125907840311491)) (lf 16175177963)) (node (node (lf 647199) (lf 9150422813661565763608) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 126456320278586) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465223) (lf 909809593067159572) (lf 5436465223) (lf 5436465223)) (lf 1859795)) (node (node (lf 10256632915856673923078) (lf 116558702215196) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686381) (lf 136354072559706) (lf 16174686381) (lf 16174686381)) (node (lf 14564253847) (lf 7674638256163890004000) (lf 14564253847) (lf 14564253847)) (lf 3293455)) (node (node (lf 87971467575436) (lf 954857685445673004) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 9150639028225121796196) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181459523) (lf 909834889216999492) (lf 7181459523) (lf 7181459523)) (lf 3293521))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 105559559241782) (lf 12148056197) (lf 12148056197)) (node (lf 1468229558381068294) (lf 8191264170624869285896) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 13503521126143666995246)) (node (node (lf 2214731789) (lf 918817893310365720) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 112163071557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 909835981346619412) (lf 14966972615) (lf 14966972615)) (lf 8121024600)) (node (node (lf 101715631349911) (lf 1035913683048071196) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 8043735291414593568844) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 7453250307880231714852) (lf 14564368537) (lf 14564368537)) (lf 3293467)) (node (node (lf 12819112095) (lf 1035926877187260468) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 134701314785300) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 999906876395864132) (lf 125909316706469) (lf 125909316706469)) (lf 3187075))) (node (node (node (lf 106507) (lf 125353386082400) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 1117004865827602486) (lf 12416508069) (lf 12416508069)) (node (lf 129207314784459) (lf 936825693675880460) (lf 129207314784459) (lf 129207314784459)) (lf 16040943791)) (node (node (lf 11879587985) (lf 9150611964845915668504) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8634031095177303195712) (lf 7449468971) (lf 7449468971)) (node (lf 114912791199888) (lf 7453367393773962166294) (lf 114912791199888) (lf 114912791199888)) (lf 17181687998)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 1053958868151566420) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 882796793409601574) (lf 122060489244826) (lf 122060489244826)) (lf 3162411)) (node (node (lf 87045020344130017658339344) (lf 9150449850652492824628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231119024) (lf 1103492970386636836) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 127008828350631) (lf 11543085067)))) (node (node (node (node (lf 1335429) (lf 116553870131207) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 9150539922645040398388) (lf 3422871587) (lf 3422871587)) (node (lf 46734412128323) (lf 134704133898320) (lf 46734412128323) (lf 46734412128323)) (lf 58830449360938)) (node (node (lf 918828891648401540) (lf 810731499434704920) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884478223274941366282) (lf 1080989262411497526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 7453250294686092181516) (lf 112713566560397) (lf 112713566560397)) (lf 1153054011731607728)) (node (node (lf 29138736029701) (lf 1053928081825644572) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 119860995244116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547396) (lf 7453367395972985421850) (lf 48384216547396) (lf 48384216547396)) (lf 3260681)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 909828291610361904) (lf 53332690018337) (lf 53332690018337)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 14227767307) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 8855473082258443518004) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 7453223270889304653832) (lf 125907840311429) (lf 125907840311429)) (lf 16175177957)) (node (node (lf 1302673) (lf 8633941001194523066392) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 101165807435796) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 1253401) (lf 128653330300956) (lf 1253401) (lf 1253401)) (node (lf 12953460881) (lf 16107044960) (lf 12953460881) (lf 12953460881)) (node (lf 14966907031) (lf 7453367399271520305184) (lf 14966907031) (lf 14966907031)) (lf 3227925)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 1103469878763061256) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 999910180299456586) (lf 15369789635) (lf 15369789635)) (lf 3277151))) (node (node (node (lf 1368199) (lf 1053954470104891403) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 14630469686) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 675616911396077580) (lf 15503843527) (lf 15503843527)) (lf 13503516619794991923246)) (node (node (lf 3288473609) (lf 8043735262827291246616) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 125357211287616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 111057654333460) (lf 53331750412365) (lf 53331750412365)) (lf 136905573990584)) (node (node (lf 119309428007063) (lf 8486529180390187106332) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 9150566957436944203852) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 909828290805055524) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 14966579355) (lf 837768493180338228) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 134705073340436) (lf 4362584112) (lf 4362584112)) (lf 9003074083391570215076) (lf 10201653272))) (node (node (node (lf 1155085) (lf 128649974775819) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 1035944469373550646) (lf 12416508041) (lf 12416508041)) (node (lf 1053955576194228418) (lf 1071933684510261260) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1974385)) (node (node (lf 1204243) (lf 9150666008041444212760) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 9150566950839874437184) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 7969903249436533407766) (lf 1728595) (lf 1728595)) (lf 2105585)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576726) (lf 8634103163766457532500) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1826911) (lf 8191264187117543702566) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 88521357631641) (lf 12080382004) (lf 88521357631641) (lf 88521357631641)) (node (lf 1597507) (lf 1103492970789290026) (lf 1597507) (lf 1597507)) (lf 127008761233574) (lf 1026915279751708683))))) (node (node (node (node (node (lf 548869) (lf 12080021515) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 136351522422836) (lf 106113677861009) (lf 106113677861009)) (node (lf 3615931174303144902723) (lf 16443179112) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 66528037642343)) (node (node (lf 81000834017453136398098442) (lf 1117018060974129252) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 1026940568519524406) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 828747003226963980) (lf 44535388921925) (lf 44535388921925)) (lf 62129789796400)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 9150620994035402981440) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 972859989864153110) (lf 14698586323) (lf 14698586323)) (lf 3162371)) (node (node (lf 120407194837147) (lf 94564442882092) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 9150621005030519259220) (lf 136902151184565) (lf 136902151184565)) (node (lf 12913153249393756454942) (lf 909828291207708714) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309873))) (node (node (node (lf 1335443) (lf 918836583665713163) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8855419039062914973748) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150469) (lf 7453115184498247565320) (lf 55530505150469) (lf 55530505150469)) (lf 131407411765419)) (node (node (lf 385041) (lf 10200989720) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 1117024657037197366) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 7453367388276404027404) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 811091)) (node (node (lf 83417800140907063963435012) (lf 8412553052910864777244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 131955623329876) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154915848402) (lf 8781559990880253329434) (lf 134154915848402) (lf 134154915848402)) (lf 3244301)) (node (node (lf 17594132414484) (lf 128654404042796) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911276715) (lf 1117018059967332448) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332622835744) (lf 7674755358550294872112) (lf 53332622835744) (lf 53332622835744)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 15301640199) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 864793387331960886) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276495052932) (lf 972878683709308936) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906480301)) (node (node (lf 1695879) (lf 10201333784) (lf 1695879) (lf 1695879)) (node (lf 26391299309580) (lf 1116994970223116346) (lf 26391299309580) (lf 26391299309580)) (node (lf 14027448523) (lf 93465468026900) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 48930482233367) (lf 8412670146501176623132) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7969903254934091546656) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 1103469879031496716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8634112179769926238370) (lf 7969903271426765963326) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 1026937269984591883) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 16107044918) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 765688905285664780) (lf 58829979607107) (lf 58829979607107)) (lf 132507192058063)) (node (node (lf 9731940489) (lf 8412697165899917639704) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 7822338327135587500096) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 7453223278585886048278) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17181868268)) (node (node (lf 972865490711134344) (lf 8855473069064303984668) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3557064724) (lf 9150639015030982262860) (lf 3557064724) (lf 3557064724)) (node (lf 51683154018330) (lf 8191264186018032074788) (lf 51683154018330) (lf 51683154018330)) (lf 3227941)) (node (node (lf 53330676293663) (lf 7822284277342989189172) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389105) (lf 134700510019610) (lf 106115691389105) (lf 106115691389105)) (lf 61029942616135) (lf 1026906486007955484)))) (node (node (node (node (lf 548875) (lf 1026919677798285323) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 8633995059783214399540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 134703328591940) (lf 15235326147) (lf 15235326147)) (lf 1621361844068098148)) (node (node (lf 112711552868493) (lf 774702702415675416) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 125351037239350) (lf 1400875) (lf 1400875)) (node (lf 43985633099844) (lf 828750301761896460) (lf 43985633099844) (lf 43985633099844)) (lf 141303419363537)) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 119860458373196) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 7453223280784909303834) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 120407194820755) (lf 1080958476085542956) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526425) (lf 1026940568519573594) (lf 12953526425) (lf 12953526425)) (node (lf 1827035) (lf 7453376411968333201450) (lf 1827035) (lf 1827035)) (lf 3277119))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1080962874132398132) (lf 12013887651) (lf 12013887651)) (node (lf 11953940565910645915652) (lf 74773770174472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1071986469458493610)) (node (node (lf 647179) (lf 1080947480969265176) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027648652) (lf 8781559983183671934988) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007267)) (node (node (lf 84022336846697872777953286) (lf 8486367050803601473564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 126458467762266) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564352199) (lf 7969741125347505913888) (lf 14564352199) (lf 14564352199)) (lf 3211535)) (node (node (lf 88521223397517) (lf 918828888426643500) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 1117024657037197408) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 8781560002974881234992) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 12885426230) (lf 12148121765) (lf 12148121765)) (node (lf 56630151012419) (lf 891787499989942280) (lf 56630151012419) (lf 56630151012419)) (lf 62129856929871)) (node (node (lf 927837191354318982) (lf 131951596797976) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 8855473085556978401338) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 118759604551700) (lf 13893198023) (lf 13893198023)) (lf 66528373178456)) (node (node (lf 48929945329673) (lf 9150539909450900865052) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 8781587015776552484896) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 6375858207) (lf 981883680853508148) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1103503963892465676) (lf 12953575599) (lf 12953575599)) (node (lf 57181383442468) (lf 891820485338775620) (lf 57181383442468) (lf 57181383442468)) (lf 3309935))) (node (node (node (lf 10268778629) (lf 1117009263874179083) (lf 10268778629) (lf 10268778629)) (node (lf 15503581351) (lf 112156629106742) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 882782497342128140) (lf 120410416455883) (lf 120410416455883)) (lf 16040943847)) (node (node (lf 10805715081) (lf 1053925882802733080) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 954868680561950784) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 909828289865531414) (lf 132505178595533) (lf 132505178595533)) (lf 16040845503)) (node (node (lf 1269787) (lf 9150666010240467468316) (lf 1269787) (lf 1269787)) (node (lf 134152566751396) (lf 9150566961834990714964) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245001371) (lf 909828290939273254) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 35736342700049) (lf 8486367063997741006900) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 1103500666699710496) (lf 141300197744801) (lf 141300197744801)) (lf 61029808136231) (lf 864785690750451723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 442375) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8486457135990288580660) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1103496271471706186) (lf 14161633475) (lf 14161633475)) (lf 60480320979018)) (node (node (lf 112711552966797) (lf 8043555118842196099096) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 136347495694390) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 7453232280287582666764) (lf 114912724082885) (lf 114912724082885)) (lf 1153054011731837104)) (node (node (lf 46732801122323) (lf 10469425180) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 128656551526476) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7453277323980437848090) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 981871590655615122) (lf 105564659515436) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1116998273120764056) (lf 8486529214475047567450) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1827023) (lf 909820590197129258) (lf 1827023) (lf 1827023)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 1053947874981527616) (lf 4630585349) (lf 4630585349)) (node (lf 55528357404707) (lf 8855464075059188760628) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182403) (lf 6272586614173472079880) (lf 125908377182403) (lf 125908377182403)) (lf 15906726117)) (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6376005711) (lf 82470351585300) (lf 6376005711) (lf 6376005711)) (lf 1859763)) (node (node (lf 10256632915856606773254) (lf 119857237147676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766673) (lf 15301640288) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 8781442900588476366880) (lf 14967005383) (lf 14967005383)) (lf 3326223)) (node (node (lf 10537353356) (lf 8634031084182186917932) (lf 10537353356) (lf 10537353356)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 909835988728627270) (lf 7181459491) (lf 7181459491)) (lf 3342673))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 1026926274868150326) (lf 15369412773) (lf 15369412773)) (node (lf 1468229558850871302) (lf 909801898499457032) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 110620845065368920025317422)) (node (node (lf 3288473613) (lf 8412634115505134338072) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 936859778536783892) (lf 16040714439) (lf 16040714439)) (lf 140754200461528)) (node (node (lf 119307817394327) (lf 1053928081825988636) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 954875277631717452) (lf 12148170899) (lf 12148170899)) (node (lf 16711884953) (lf 7674611236765148987428) (lf 16711884953) (lf 16711884953)) (lf 3326235)) (node (node (lf 14966595743) (lf 1053941275965177908) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 134701985955860) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820260036) (lf 1071964470836527172) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3219847))) (node (node (node (lf 221195) (lf 125351037239307) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 981901273039798326) (lf 11208532105) (lf 11208532105)) (node (lf 129207314800843) (lf 972854491231715340) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055)) (node (node (lf 14027071633) (lf 9150620972045170425880) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 8855392024062220468288) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 7453376400973216923670) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 140753462083774)) (node (node (lf 50031738740763) (lf 8043591158634331406380) (lf 50031738740763) (lf 50031738740763)) (node (lf 65425170161703) (lf 1080980466318442580) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489179290) (lf 7453376409769309945894) (lf 122060489179290) (lf 122060489179290)) (lf 3195179)) (node (node (lf 87046200935750735069642768) (lf 112162266251316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231119008) (lf 134701181108260) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407143297191) (lf 918828887084204043)))) (node (node (node (node (lf 1597573) (lf 116553870131211) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 981883681256456244) (lf 6644097059) (lf 6644097059)) (node (lf 55530505150531) (lf 1103503968992739416) (lf 55530505150531) (lf 55530505150531)) (lf 131407546245323)) (node (node (lf 918828892453732493) (lf 98966247473176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267570048622602) (lf 1117018059967332406) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 7453277316283856453644) (lf 130305886871693) (lf 130305886871693)) (lf 1153054011597390000)) (node (node (lf 46732801155093) (lf 1080949679992520732) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 14227865684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547348) (lf 882790196339834906) (lf 48384216547348) (lf 48384216547348)) (lf 3293449)) (node (node (lf 18143888236565) (lf 119858310889516) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 9150666044325327929434) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 7453340386469849055280) (lf 53332689952801) (lf 53332689952801)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 14630838362) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404677) (lf 9150620987438333214772) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (lf 16175177933)) (node (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 954865382027067450) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 909815090625380372) (lf 7449731147) (lf 7449731147)) (lf 2007269)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174817457) (lf 16643981408) (lf 16174817457) (lf 16174817457)) (node (lf 122060287918278) (lf 882793494874718240) (lf 122060287918278) (lf 122060287918278)) (lf 3326229)) (node (node (lf 2214846487) (lf 1026915279752134700) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 1103492968507588616) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 111063023288394) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1080976068271767563) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 786486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 693631310173995020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090855)) (node (node (lf 5435957257) (lf 8412670144302153367576) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 126456722931776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434573) (lf 1071967769371164692) (lf 62127843434573) (lf 62127843434573)) (lf 1153058410180837560)) (node (node (lf 101715631349897) (lf 8634103132980131954716) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 1026932871938179148) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 7453340379872779288612) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 12819095703) (lf 8412553066105004310580) (lf 12819095703) (lf 12819095703)) (node (lf 4362584096) (lf 134706147213332) (lf 4362584096) (lf 4362584096)) (lf 1099008066820014244) (lf 918817895927611416))) (node (node (node (lf 42334217805837) (lf 131950455947360) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 1053958868151468086) (lf 12416589989) (lf 12416589989)) (node (lf 1053962173398221003) (lf 7453160222693544607756) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129856913489)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1026926274868412480) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8191264178321450680342) (lf 6107603027) (lf 6107603027)) (lf 2105537)) (node (node (lf 85232590957989897477251082) (lf 864785690750533676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 531458844581478422) (lf 8855464092651374805076) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 53332690034767) (lf 909818391173873702) (lf 53332690034767) (lf 53332690034767)) (lf 3178801)) (node (node (lf 106113677910173) (lf 125356405981236) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 1103489672657010736) (lf 4765294659) (lf 4765294659)) (lf 130857387475110) (lf 1053936877918584843))))))
set_option maxRecDepth 524288 in
private def p33581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c09d4f9f83a6033a77acef5054137f60248dfc9f3b13543004f9b827a01ca7ccc05504cd3e5e1ed8e6c9f2b03bc7c9c05900e53e4607284b701713e3e14182de9f1b056403947338e6602e27c5c15f00e53e2602a83751d553e1e07c8f858992033a7c1c0f91f03132c0674f7f842e09927bec4d7019d3dee19580ce9ef303c40674f778d0613a27bac4031d293dce03c8ede9ee305040324f6f8f3a1c5a7b6ce990f3d3dae0ce82089ed33c640fd4f3f88063cfa755ceab01713d9e1788e709ecb03e47b04f638f3e1eae3eb87aa9ec30bf406747a180a202e439687d50e2e01a40028e7286770cec067473181721cb439887d50fa61c5c3d08067000e11427aec0b90e5a1cc43ea87d30e2e1e847ae84509ebf017417f80ce9eaf071c03b8f569ebb001c0344f5b809602827acc3751d013d5e0818f5586ea3b7a7a9c2a1002205ea7a8c3770d593d3e77487789e9b037425d8ec09e9712cc0288eb888a701442294f4981ba13042f68ec09cf339e405c4f4786120ae239bc73701713d163bc87d30e8a3d027a1c0b90e5a1f5438b80689e8301440a281309e7f18542364f3d877207d279dc59f1c113b060288ec09e730e7c3564f378e5a02e2739ce7304cd3cd63b887bf0e9204da796c0511e593cce1ce83c29d073a0c3bc4f319dd21e0a797c7170faa1d04098406d80a201b2796c03500c93cae0a280db05d63a02794c0511cd13c9e1ed83209d6f167c2764e8180a23adc3df877104ca00440028e809d6f014438f87491d6d3aae755826a8f1f1f343c74e8f9d5e1d42385c01701723a3c3854f258f7e1df23ccc7d30f311e9e3c987a69e471efc3aa4f218e5e02e278fc39d1d2302e4748817a9c1302e42768e090e593c7618186949dd73bac0fa4f1b820604ba14dc07905353c66757875c9e2f1f343bd472b8f6e1e4c3954f15853a3c4e0408f118efa1efc3944f0f81d60b5c7694e8984520c1415c41f99d1207e239ac73501713c361a583629e1703b434f4e238eea388c18e4f0986960e92783c21b1d9f3b3c7384f058c0a1b42781c73b0fae1c62780c34b07453bfe26680ce9dfb039c38a4efb80b6077c09d4ef982be0fa407782089def0a7477ac0b91d1e1dda779c7d50ee93bc60f180ce9ddf0f641904eed8fa61db2775c75d1dd31f4c38d4edb80aa3b6a773c14503e93b7e0298ede9dcb0d2c1b04ee381ee0842770c40b095d3b7e05c87310e1f1c3c3a281369dbb1ddc759831e9db700cc0324ed98fae1c92735ce6b063d3b5e3968775017205dc1504ed581da3b4e02580989da301e402a821b1d763b3e14e8ecd8ed63b2e3eb87769d93054c02280729d573aac3b64ec780aa3aea762c1bd034202e4041872d0faa1c8a753c04d01391c5602280988e131da43b887090e2a1c5c3d28ea69d871cc405c4ec181721cb439887090e1e1c5c3d08ea79d4e01a275fc7d30f413af63b887bf0f493aee10d82669d73100c22c4eb780ca000c0974eb581020c743928eb38fae1e02758c4c7019d3ab675680b89d533aa405c4eaf8fa61d12756c7451d571f4c3984ea98e66387409747878e2a1e1a753c00708a53a963ea87409d0f014c7434ea380a600d406d81451cd3019405c8e690e2d3a863e687529d3f389418e4e7d9cfa1da274ec1c5025d3a6e3ea87689d331f5c3a74e9784460ae23cec7d50f393a5605c87310e1e1e842284e9381723a463a78e8f8fae1cba746c75903ed39e673c87349d1707d4744c0b91cd21d62743c1031d0b02e43988e838e1e1d1409847478e8e1f343b74e81825e019473fc7411cfb1f5438b4e7b8fae1cea73cc2651cef1c543b84e758b5e185a739c77101721c5439a4e7184360992737c107033539b618e8e6b81721dfc734c7d50e591b6e37e86650de508b636085530db508ae115822d0d75081e103833d07f5399e0f585a49ccb02342574e63883612ba730c175034d1b5e35e87010dad397e113802c9cbb13fc2b24e5b83e20f7a72cc6bd06a60e341b64e57840206ca72ac6c10a0a15542934e5383da0f7a728c4db0d29393e1c486c106a60db2726c7030d7a0e4436d4e4b821e392608686ba9c8f1af436b4e4587620ecc1ac82b29c87390435d432f86860cbc0674e41804e00a42e34e3f846238f618482b29c77081404681b49c730c1c15841ef863607bc1f244fb860a0aca215c4ff0a0610ac00b87950faa1c1a279c4f3018213ea71bc6fb0db138d600d8029088538ce1128223076938c61d883b5044638be18382b29c5b14f429b81109c0f10447034e2b899e10442414e298d860e0c1b54e27863e38963b48e238faa1dfa710c6ff0dcd387e3d18e1d8f9a1d1a70dc35306d53866063802c844f089411386ba9c2f134424147bb80b203dc3dd4e1581de074c0a982089c271a5434f83031c23136406746df8e061b7a707c0ef00b21eee0b0807284271f543dd420d842602f41064e0d8d7a1b6a705c4cb09f138263ea87ae9c0f133c23d4dfb881637ea702c4c91c07017c204845e9c03132427c4dff80b2132422f4dfd80b203cc0394dfb892e131c23d4df98d8e37de2a786d29beb118c2b14df38c420c2415a4df184520ac26f7c6470dcd37b623185689bd717dc6ee4de9821e065a6f3c6c70da53796284850b0059378e3698de18d4a0d826efc34f07720e826eec229060a09c26edc3170589) (ReplayFast.packedGroup 6 0x1f5c3c08f6a9f67086c1768fb3194634e406b82bf03423e6a7c7cf8f0342067c6394fb384363ecc15f82bd1f6b0a0c64a4fb385da01e41ce82a10eee1f5c3c08f6b1922035c7c78f9b80f20e74150877d0f7e1ca4766800301013dae1768f6a9f1f32440d18cbe9eff3dfc7a98d189eff086c03c82ed073a0a847bf8ecd02023d4c6664f8d8afe36f27bfc0e7033a1c5415d8f531efd3e2e69c819f19993dfe3bb87d70f020bb469c8f6b81c20f6c18e4f53808a039c02d8f8c9e270a743bb877d0fae1efc3c08729063a02041ec8f6a9d9f0afc15e8c949d9b01e40e3839d1d9a05ea759cd6b1a221c3c69683db01c20e741768eb31add1d6e2cf8d7c8e9f01e43af875b0f9a1f5c3bd874f1ea53ace03c82831aa6086415e8e230541372e75987768e1f016c0e981530276006c38747459e260a7a387c05b02a603bc03943c7878e1d146b88d9f1a36362467982eb00ee086c6e58d3b01c21c3c65282bf03420a743be87bf0e52020401d8f348e1f36cc68d8103038a01dc767804501ce01647cd870e9d9f0af41418d5e8e1f086c17580550e1d372e7678ca51b963cd66af82831b65372e175807704360afc14e87770fae1e043bc87d30ece035c01d8ed1063e090c3018dca9d9f36cc523c04501de01647c547458e8a345c6b68d8519da01dc0e3839d0206015417b821b06ea3eda3a2c2ed0e8a3dfc79a82ed00f2086c5238ce318fe0e7415087790eee1f4c3eb87670eda1e0467782bf01ae086c02a828319ce00ec75d831f0486180c6804a4786ea086c03c805505da291c64582bf1d9d291e1ba821b00f20154176839d148d3dfe1768d6b1a2233a464b8079038e0e7408182bf053e1df43df87551e0e05ea3a2c2ed0e8a3e3c79acd1519d6071c1ba8d870206015479a805505063dfc6aa4f8f85da3e3c6718375043601e402a8e710eda1f4c3bc829d057a343c1418d189f1f086c03c82ed073a0a843bc877d0fa61efc3b68755073a071c02a82ed1ce23eac1ba8f2301ce1c54022809b0c8e3e3a78dc1c700aa0dd478d47458e8a34427c8c0531d051d163a2813d0ea53dc66a98f45850635ba3a9c04500b2039c039474599d2040c02981c71ad60e7407382ed0e8a06747418ed28e8b33a40818053038e0e7403c82ed02f61d443a987d30f9a1d143bd8f1b05423eac10c8f2f8506354a1e3c3c71ae2367c68d8c4919e63cbc0a08cd09e5f33ec66847418faa1d047a04cfb820607143b8c0dd00aa3cbc76d44eb9f2212dc2cf872d0faa1d643d781fb062e13aa387ce8305390f1e1e3870f1ada35ac61f8d1119d201e41ce81c7020633ec0bd819d0ee234b40a28f4501ba014403c82ed05423b4c00280ed1af201946bf871b0d0a1f4c3c18f268ee3067417680e91da61ddc3eb878b00a23a0c09e87709da701e4150829f04320aec7698d5299f703741ce807905da1d443a987d30f9a1c6c3bd82a1000a01447b88cc299eb04dc3a4879107911c3e1e3805505ee1c3c1ba8ce319da30cc6758077038e0e7410d82a10ef21ddc3be87d30fae1efc38d876d0e5e1e2c3aa82670bc233d467f8cfb19ca0f161ed83c499f703740e380e903ae33ec1ec8f23041204f476d8cb49e4701dc0ce817b020232d267dc2f7078933d606e80b91f22130467d8cf71c0a33d401b80688e1f0bdc3878c391a2e338c06e81cb1d02050465d470f85ee015403b8fb5038e0bdc6c28ceb18820374740814119890f1e79183c70e1e35b46b58c3f1a22325c1768079073a037401882bf053e1df43df872901023c1e0d18cc28ee30bb41e283d904191c3e1ba8fb319c50f1e7918f071e461dc403b81c7078e35b46b58c3f19d2325c176839d00a2040c15f870f053d0f1e0e3807700aa0bdc1e38d8519da0e7410d81031f6f0a84387c70f0ef10f1e17b805500ee0f1c7dac39d0436291e15087790fa61db473843c785ee071c6758c411e5603746988e81027a05246c983c71f6a075c52382109f6b071c06e8f2b1a62365417b8f57096215fc25b8a931b223eec07b84f8878f040c17b8055038e0f641e3478d9d5e1e32791cd711b3e346c6c48c49194a015417580770436037401882bf1f620a723b8cfb70ee23c1e6888d171916345402a82f700ea0afc78347719f6e01dc0e38fb5038e01dc17b87711b0a33b41ce821b02060604766cf1705411dc617b8055038e1dc41ec8ecd02060f1e1e3870f0f19291e07b8d910a623d5c25a8d8e8ee30bdc0e380770ee2291c06e8f231d9a040c7958e811a6204f4106819d02fa1d3c3eb878b078d291e620839d0766291a3b8c2f700aa071c03b83db1d9a040c3b88c41193a34c406e8e81006204f4106819d02fa3eb67d687508ee30bdc02a81c700ee0e743b84ecd85ee015403b8ceb18fe0e7473882bf1d9a0a7a7dec63b05c13eee3308fb98dfa1bda7dbcfb71a220dd46714fb780ee071c7d98fb59ada35ac6748c9705da0e7408182bf03020a7c78bcf170ea53ece03b805505ee0dd46768c3319d631fc06e839d043600c41508fb18ef23eb63e9871b00d13cce07b84f68f231efc3c84f2385ee01540e38f331f5a39c23b8ce7103023c8c3b84faf85ee071c1ce8e7107923eb63b687d30f193eae6b78fa986ea33ba3d6c7930f593e9e3ea874c9d3f39c414a8e9e9f4b1f4c3eb87670eda1e0412182671f47180c18f4fa180ba)) (q (ReplayFast.packedGroup 6 0x4c2099c053026504d60298134825f014c097446b80f611aa041c0750105021e03a80868f83138c24742a180f20a82236c07b08d91efe0aa8fa08e1b1f4c38647678fa61d9a39ec7d30e791ef63ea8f368e0f1f5438347b78faa1f1a3d4c7d50f511e4e3c987d08f371e4c3e247978f261f023c5c7930f6d1df63c9879a8eef1efc3e747758f7e1f0a3b6c7cd0f791d7e3e6875e8ecb1f5c3cb47138fae1d9200bc713002d1c4638880168e1b1c3400b47078e0e005a032c0db00a201923b4c0551ecd1d5608180531d391d360de8fc28e8b075477c473b8d7a38da36fc6bd0dbd1cbe0798e008e5b03dc70545d98d7e17621b7c6c306dd1c9602e8dea84e3017413845278d82149a22fc05f08bd04ee02d813a8baf1afc2eb45df8d7e177a2edc6bf0bb5177635f85dc8a571b0429545258d821492294c6c10a510db6361836c86e31b0c1b8436b8d860daa36cc6bd0db11b7635e86dc8e371b0c70d470f8092383a1e3c05d1bb9087e34086851b0235e405cc30f1dfd01ce1e380b91ae2367c68d8d8905d601dc10d821f1a7603840398ca5057e068414e877d0f7e1ca4040803100763cd462440739b3e087c69d8d1b1b1201cc624839b19a10f16711829c873703840de821b00ee0bac02a81010296067c0198edb0e2e1f54383874d0ed2005c1cd8fc280e701cc0ac8db280e70114073805b00e5087e6c4821b1a3601dc6cf82eb19a2087c65280d7057e00e40d18f14843f087c0aa8db2843f334468d821f189200cc6cf80dd0202074c6c4821b00ee0bac02a8c0900b604ec013801b02160424759819d0af20f1405a81c91b9214cc6e386bb029e3b6c38b87190faa1f5c3ba8ed70e760a74474812705760af42dd835f04be357a1e2c03301ba01dc1758055078a053c6e385350a66371476a8dc8878b00cc06e8101043601dc17580551db61c5c3ea87070e9a1da400b817b073705f475d8e710b6614041cf829f8d921ab2133c6430dcd087e074805b1d9102e61e3870f078a02e468b8d6d1b0a327c03b81c705ee0e7410d82a10efa1efc3aa8eb51b3a3f1410ec05b03a6055409d40b985da02e410e8d11191634546858075057e086c7db421d838e087410f8fbf188101967758064843f01dc176839d04361e2c15087770fae1e0465f8c73057e3daa10ec07705da35ac61f8d2d192e0e7406e81a100620afc3a240b9853e345464e8d6b1882071c03b8cc505da099c10e821f1efe068c6b58c4101ba01540e38077006604041768edb0e2e1c6438d87d50fae1f4c396874d0ed21c9439d8783017205ec0be8083025213fc1cd832107721ab413585eb1b2d0e6e24284b10cfa137c7998d9084cf037402a81c700ee00cc1768267029e3d446c942678346037402a81c700ee00cc08082ed1db61c5c3ea87070e9a1da400b817b02fa14041cd8266853f0bb403c829f1976344461c8c8b0066086c06e82bf1f5a0a7214fc07903a60bb402d81c7073a0a7c10d82a10ef21f4c397813b027a05547dd472f85da01e41ce821b05421ddc3eb872f0ef21f4c3b6870d00aa071c01480fd1d9a2f9406e80b91d7612c42f08fc7034600cc00b844f08be32a27e3c5e1096231cc0188017089e117c66a4be5985a068c613429f80f2325c66182bf0202068c14f8f1702f50f161e383c51a2e35b46c28077038e0e7417b821b05421df43df87551b3a2f947e2cd3319923f0e03b8101033e05ea5f2c05b03a6055409d80fd1f350f1638783c7078a34546b58c41038e2f947dfcd3107b63efc6624fc18b8600b27dfc0dd0296067c7758eda97cb2f940aa8d8697cb074c6b58be51d653dfe0a78d930a6a14cc6c78d951e92365a5f2c1d300b604ec6628033033a03f402a81c700ee0bb47bf8d93029e2f927bfc0dd1ea314d42998d8f1b2a3b562608f4297cb00cc06e81c700ee0bb476d87170e321f543eb87070e9a1da439d817b02fa04a4093839b09fe099c10b8ee484cf015400b826504ce16cc7a843c58e1e2f947bf83c51872342c65d83db0382037410d805500f20bb40a58edb0e2e1c6c3ea87d30e5a1dd43ae878301720a740fd81f51e4e0aec15e84e1033a343c76a8d20878b0f143c5c2ed00f2086c1ce82a10ef21f4c38d805502023b340cf8c3b01ba00cc03443c585da01e410d839d05421ddc3eb878b038e0f1465f4f7f85da30fc6888d2d01ba071c1ce83db1986052c0cf874f03e92f9603c82ed0e1e0f1c7bf821b17ca04f40aa8fbb0fa61de4150839d1a313eee38d8c45199a3ec606e8eda97cb086c0e982ed00b604ec013801b01fa3e6c65d8d1903a62f9461c803301ba086c074807905da3eb414e82bb057a0274687821107e61b9c321838304bd3eb602a8fb09f3703a4766819d04153dfe38783c7187e34447bf81551add3dfe0e9805b0276330c01980fd073a071c06e805100f23acc0ce8fad02f53ace074820a8e1f0f1c3878d171ada361403b81c7073a0bdc10d82a10efa1efc3aa8eb3193e3ad47a98d3301aa06847cd82c11ab60a0c6ce4f5380b6074c0a9813a9d6b01dc07e817b03463322759cf531b391c3e1e382ed1d663dfc3878d3107b63eec6c38c9d198a00e46988d150342038403b8eb505860a0c6aa4fbb9ea6361a7d9c2bb0e2b06cc38a4fa580aa1de47d287769eff0bb403c821b0e1e3dfc7d98c8b1a160afc7dbc29d0eee) (ReplayFast.packedGroup 6 0x1a2759ceb31f5a3b5c0258f4d01d23f12764c0dd1d913f1610d82e9199a04047d880330e2e1c647798e7b053a0a8415d8099033a1eea7d6ced7009605547d64fc39cee1c7c0364fad9e9a03a410d82e91df21c5c38c8ef31cf60a7415082bb013206747d6810100661eea7d6cea51f7632d277cc0dd00d93b5e7a68d5d1e9a05546608cfb19cd3ace0ea8ed71e9a086c1748eb3199a067477c4f4d81ba0ba415e8f2e977f07545df43c584360ba41e282bd19823be60808fb100661c5c38c8ef31cf63b3e15087bb9dca049a1e2c0dd04360ba4797829d19821de47748fb082a7002410d807900e60edc0a987bb078a324415f80d71df10f1609e83c501ca035c6138cab1bfa329c651821b05d20a0c7678c95053a010c3bc87670486172c65643c5843601e41db83c51f5a309a1e2c13d076e03bc1e28f49808e3e4a3ddc153027a1eec3a98c3a9da317b47398ec69b770f5c18786f09b6f36fc2f68db68f7701cc0a987bb17ea3112625c30f019e12c426c8735039231525fac0e903aa04f45dfc3e904211eee07484a3827a3d9a0a9c0731da2035c0a98c91184e035c6518319836e1d120a9ced1014a0344004815318763d2410d82e9057a0a743bc8d391d5e3d9c0ac8cbf1f8a33920a9c0e501a201cc0ea8153177e3144144804b06320aec18a809d0946128437383ef042231141f78c4b185a058c629852b0a363d3457a431980e600240a980a501a2086c174829d0ef23abc18c8c448d1f196462c431983aa0fa46168101042205540988c3282a7011407280d100e6054c15d82bd062a0c6404e868f050636ec7b3468f808a33045fa8d630f76128c2508d650dce358429583ef0a362bdc57a868f0c5d054e0a980089807300c6df86e70bd21bac6e0415384360ba414e87791d5e02947e1815302be33346778fc5820204c27e1c04501a23e4a7d0c63b05bd3b4600480731da23e827dfcc911f5b0afc77c4fa184360ba47d68c27057e0a7479287291f413eee0e28fb7820604c27d0cc2717ca3e846164fad876e3eb41418ca3057e086c03c8ef89f5f0c3c7be4fad876e0f1610d83df00f2087c1e282bf19293e8601c80809e9b1bac3174ed180123b447a68c3a9dbb0ba476e829c9e9b32fc0808f4d1dfa067400b8f499e9234aa7a6c04501ce3d2469582df002e191c0ce809a9e930a0c69c401784360ba415e87c3002e0a72768c00900e63d246228c2d02022efc074805505d201e41db83e91e9a0aec15e8c3d00960274768815502c630cc62981c51f42314425184a10dce312c29586eb0a3618bc1ef8af49f433a1425b84b91f0f31543778c589eff38740984f718c721b9a7a6c3e90202086c174829d0ef23abc768815518661cf60e28130802f086c17487790ece1cf4792805500f200fc7d280169e9301cc7a48a471ee236ee15d8161008a03a404e8ccd03aa3d346dd8c031efe128c25086e71b6a14ac375851b0c5e2c927bfcc031efe18e431f8b4e9eff1b9c375862f0d322d3a7a6c0591e993dc60748f67808a3e4a7abc7690e8e1d527a8c30f019d3d260398f4900113d367a68dbe802f00fc00b8243025216cc21085cc9e9b1a143408db9017237027a4c21b00f20f14795c3b707bd35f61cc83d907ad00260048d2d1afa3cac61f4f459dd201b27a0c1bd033e00cc0324f2b9e56330a79fc409088d3cde0a2810300ce3cce38b8ea50f8d3cbe10c8035053a3d3c0334f2b80a203840de82e900f2067c0a581010066019c38b87190e3a3e9c3de8e7b0ebe05f409481f709fe3c9e2bf85629afb002469680e105d235f464b82bf03423dc478ac03b04323c460408f11053935f669687531ade04f40de815919d2040c79782e9057a08646bdcf91053935de7578130843f01e415e821907890026039821f192e035c15f82e900f20edc78a8d531986068c01c80810e4e1c8c7748ef3053a00247a28c3f00ce05040a78ce91af614cc29a8d7d1aee072426087bc9e2b035c15f81e500f2086477cc3df07891036207840d0d753bae02582db094a027276dc0671cfe1d5210fc21f1add3b2634184b909d1087e10f8c3f01ba01cc6618ed702aa3b246744ed787d23b460748ecd83aa0842764c033020207140a08ec580ce3aee38b8eb99d4a04c210fc0731986087c6b74d7f8ece1de210fc05901d20754174815f0506354c6bf82bd043200fc10f829d0ef23b2c3b3878104860c7c2e580e51ae637f46bc4e9d83463a7275bc5bd00593ad63b78e1d026d3aae3bc8eed0ed13a8e0a287549d3f371c6cb4e9d8202367a741c26b1ce73af422c4e71820604da275c0e509d533d60e78cf49c6f07347414e2380aa3a7a70dc1c91d0d0f1617483c49c0301547394deb80aa3aaa6eec0d51d8910ae280842a9b9301ec7a64dc785d63d22384c0570e1137160df8ea29b3f0bcc7664c0980aa3eba474c4b71d6d1f5e1768f268fab01ec79f47d3898a162a3e8c2f71ead1f3e25e8eb88f9b017c7c347c7837e3d023e2c1bf1e55114e25a84528f870bc4768406980a201a2035c05100d5019e028806682f701dc0bd426580aa0992042c07501090a7603c829c82fb01dc0be418180ee060222ac05708a9020603a808088d301ec234445180ae114222cc05708b1115e02b845682ff01dc0bf426980aa09a2136c05504d909ae02a826a826f014c09b413180a6))) (q (q (ReplayFast.packedGroup 6 0xd2c1d044eb9a2a04041e28ceb038a05043b843c587d203a40ea814d82aa084200bc4eb01da31340208073076e05346b484eb01da05346268073002e06f407080ed04360ba403c83c5029605440a28cd9196a016c0ef85330a6a336c66a84c11c0217bc05c8cde878b0f1402581e501da1cfa0a6cda5029913ae27580e9189a010403987590efa30e465d821b05d20edc6b2477d89d603a43ac8c4d00e6005c0de80d100aa0ba403c8daf0efa052c0a8814519b232d429a8cd5096a3d723bec77d01a202f405f82e90d0a01b438b8c4b0e3d1d660a98d0a89d71d64626804100e60edc6d28d690eb2369409e8c4d002e13ac02583c49c4f040c3e344eb81c2079409e821b09d63d126d7c39b19ad369609e8c4d04360ba402081531872342c7a681551a1e32ec6718f13009600cc7d880ff05761c5c38c80991de639ec0ce8ece8eb331340208073076e05343ac8d69987232ec10d82e91acb052c7d887171d363bcc13282a11ac70d3c1d14759829a313403980170eb2006c0258efb078a052c0a28cb49ac3001c22843c59e9a0f140cf8cc0948f1af437347598eb21df61cd8cdc8eb306f407081e504360ba403c873f029605440a28cd9196a016c0fc85351c0217b466a473f89d63c4a0a6c07302a62efc685404180e605343ac8d6d1b0a36b468b8753199204045238d33033e056467681651b5204f40de804501ce358415d809d090a12846d080410a360a0c0948d5b0e7e172c3be84309ac30bc47e24a4781ce07541f4815f04211d660a6804501ce016403987591ad634545238d31037a03847c9813d02ca05646628d9319d6067c08082831aaa085c01f8d971ac236540f184cb019e0c3c6cc85e905d622f47cc82bb0ed6027473d84a10252146c6c54d618b3a07dc78c8130917b0bac2f486811c4e3e623acc04501ce0ba4626821b0eb2291c6858f93027a056465d88bd19c603fc14e81bf1f2131360048d10829b039c02c8073029a35b468b8d851b4e0154178807718a61d4c09e815f02ca34cc6648da9037a038c6264c53896e314c0f18daa98a712c425c80cf061e36ba47cc5e90bda36bc7d78da4829b039c02c8073029a35ac68a8d9100aa0bac03b80e511f21d4c09e815f02ca34c46628d93037a31360cf85a10f7a3a3247cc4b711f2078c6ca48f9896212e4067830f1b3105363ac8d111a42086c0a648bd857a0a0c687414d81ca0a0c6928d0f0d0a05323acc061002d194e022815303ca00240398f67027a13ac07081bd0436015417480790f860a7476e877b1d963a843af8f21199a194c0cf81011b8207dc0be86ef1f191ce645e831711f1005e0a98009002e01ca0b8c6ed0dcd053615e8edc802f06f410d82e9029a04f400b80e701da30b4628819f02023eb43ac4017829a04f407081e504360154174807902e230b40cf8101002e30f402587610e712fd62bf81311d1e05f23b0c1bd0ef21dec7658eaf1d421d7c790817d03ee15fc62a86ef18b2130c0988c4d0a7a30ca39cc29d09d70aec7eb4171827a06f410d82e9008a05640b28761053a0aec15e8099013a06741418cc119ce359408081711ac612846b080410a3604a475c873882e30aec04e8485057a038402a82e900f213ac0b88d670dde35a23b0c0e1037a015417480790ef21dec7658eaf1dda3a843af8f211d8e12c43b0819f020207dc0be857f002e2fd40f182831acd2fd602c80cf061e04c468185e91a011d867db8cb483f312c466b84b70972336c66f81e31ea1053607081bd04360154174807917ea02fc05e80e701da30b4628819f02023c5c1cc8759027e05346198c5307ae14d429983d9189a3154260859f03f11d6605e80bf01c206f402a82e900f20f5c1ec81f50eb21d843de8683096e3e1a3b0c0bd017e0ba43b0875918971e1c7778fcc97eb079410d82e917ea312c14e82bb057a3efa625c0e1037a015417480791d963c947908f67185a04fc0a68c3318a6016c0ef8533189631542628c589fbb0e7c1be4bf584360ba45fa829d057a0aec0f28fbf9f7e30f40258fd7836602627dfc1e50e292fd607081bd00aa0ba403c87790ef63b2c7768ea10ebe3c847638f67185a067c08081f702fa15fc62a86ef18b217a462b417180aa0ba403c84b91d09054e004821b00f201cc1db815301ba05c47df817102a600240398bf5017e3f5a7edc19d04193f5e10d82e91fb6328c15f8fd71de60a727edc1d501ba0ba41f48fcd0e2e3f5c6398fd9806601a27ebc71701ba3f5601880689fa7019c0188ca29fa33f347e7c71700d93f3610d8ef31f970a847a7c39907ad3d161748ed5853a33ee7a2877897eb05c40a9800917ea04f476a813d02aa3c4c15f8c7319f631fa789c21b05d20a743bc8ee91df12fd6004821b02a601cc0ea8f1302e22fd46514f1381ba0ba403c82bf00623c4a76ac21b05d2328c66682bf1f623d3c14e4bf583aa0fa40db820882e3054c06e800905d201e45fa8171197e01540198141029e33946a385350a6635046a481c91da93f261ff8d409f8f3aec0364fc5843635ea7d6c3991e2f05ec78b82a09d670e640bd417197ea054c7a68d2b00960374004821b00aa0ba403c8073197e04047d880330e2e1c647798e7b053a0a8415d87bb033a05c404c87bd01da351425c84b71a9a1bbc6a44bf582a600240398eb317ea01841464ed79dd2) (ReplayFast.packedGroup 6 0x3d4c6b84d6980fa06740d18be51ad20bc410d839d05421de47768d711c2a0fc46664d71850a3eac3b44d11850a33ba16bc2d70102086c6888d6d9892367c0808c2c9a23002414282d7010213ae6d9821b1b3e040466642d78012020416b8d110eb613ac6b5c285194513ae676819d05e2086c03c80551dfa0aec14e8ecb1e4213ac6b4c2851b6513ae02c84b1019e086c178819d1dfa0aec14e87791dda011404d8f0f1ad2128417882851aba36fc6da85cb008613aa6b4cd6903c20a146de84b71b7135a63b482851f5135961988efc9a230b5c0ce808105e2086c03c80551a2231241ce81c705421de47658eaf1e423c6c2588c331aa7016c7cf4d1181020bc410d807900aa002402c8d11194a0e740e382a10ef23b2c7578f211e3612c47cf8c7e9a230bc410d8efd05760a743bc8eaf066238541428db31e3633ba193c1c7038a33ca16bc19d00120b5c3ad8f8f033a0c9a676c1c7037a34ea5fcceaf1e351eee0ce8efd0eb730ec0cf8c2c85af002406482d7041d0c9e1928efc85af0c9c1f88ca31dfa3112040c0091ad6005c16b8c971a2230fc78380d30062330c080875b01660204033475b9a221d6c61f42918b5a1742040c7170e323e9c76c817b052202023adcf0701a61ce46a9827f1add1a462ae818087db1bfc37942d7801203ac00b8c3f00a2344403b8d6b17f21eec69681bd01b633b468b8d7106021d6c0178035006e354c6b982d71dd6027437384a107da35e41a2869100da360438b82f509721ef23adc0db037a014403b80670e2e1c747748ea50ebe07dc3ad8e2719d1356e0f183d68eb7016c0ef80cf09623b0c17a8d810172021c3ad8d789a67014479387bc9a2f300c38b8067000600146cf4c03873a0bcc7d38ef3180600441504ced833e330a3ddc7bb1add332631f8c438dfa1b9a3ddc7bb002e30fc0048cc30066310c629c71700d5310e688810107e235ac7d38c031ae20c040ea83c519d20f5c0e28eb298070e740e3817a8f7706746b780091a2235ac00b87bb1ae230fc7878d53006a0f1467481c5020631323ddcc3f1e1e354c01a80eb05e60e7476987598ef23ba40354017802e35ba394c30103c63e0a393c63f0dcd194e0f1808689d7086414e8d7f0485137e1ff8450802f0a14004c0170012367205cc1df00b602e2004c0170012361a1cdc40d088d019601881a100c90c667cc801508b1054e17585e90d02195a043c30f1c2101ce2dd863080831d1c1354009802e3464039813d0012086c1758041057e0a74792872901ae01e402a801702a606f40d084eb0e6a1c9c043803d188a36d46fe8db909be3b72039c0171a32002410d82eb00820afc14e8f250e521dec3af80d700f2015400b8153037a06840fb87350e4e021c258848509ba31146dc80f309e9010600b8d19002e328c0a98009002e01040398c44824f300c763407387363332020c0e70ca6005e0398017008235b468b8d85193e0c6469987591886332462981268eb3327c6b682f11a2e34cc0d080d50e720a0c6ad473985823c5218ccd851a2e327c18c8c4319920fa40ea821b05e204040d18127027a053c0a08da919da14cc6d581c91e2e0e641eb80bf04211c9e01880d31e21049e0d181010062034c10d82f100ce1c5c38c8ef31cf60a7415082c10f75010600b807300120bac02087271a2a322c10d8cbb01c2069401c81268e4f1c9c39c8c9d0eb22ff60a58cc48eb300c40d080e1076e019c38b87191f4e39ec66281010eb11ce6175821b0e7200c42754739873631ca2eac5d50d751c9e0708739193a31040d082830e4e00ec6aa4771891a020a393c2eb0506365c6aa82170586020439387290ece3bb43c382431f463e6239cc0e103ca1ce43b88c27007230b247cc5ed19591dc61758f8f0ee23ed401c828319811dc615e8f15007e31ca39cc21b01c20bac2758c271f6a086c17582bd053a3e9465644eb81c20684093c2bf1e21010600482eb002e01cc0208d151916342c10d82bf01ae0a743bc8ee9024e3f5461c412785061d14687819d1e29010600482eb00aa005c039807702a6327469880d70082310409384eb19d633140a78d930a6614d46ca8d8f03923a7a275c13d07d2075403b81c51dc632740188d910ee23d0a093c041188200c41f480d717fa019c38c871f1db239ec3ba84eb19d6055410e8cc5004e006c07e810b0212068c093808106be0aec16183971aaa1b2c12f8d970d7617242dd87390cfa183a275c03100ce1c5c7528fba8083035c17582830e8a35540ce8217058600ec04087270e521d9c776878704863e6418f86031b2d002668880091ad5005e0398041002e35b468b8d85188623e46998c5309d6369c62980db037a0bc410d83b71aca019c38b8e9b1de61da476382a1069e1b241be81031d89359607682f1043600bc01b8da10942027415d8ed498a7052c66444eb81b606f46298ced03be332401980db037a01dc1788f4100ce0f6438b84eb017e3f32629c1031f8d23e66c283c519da33240a0803307d223e46d64c4d9d7601aa47cc0e903aa0bc403587171d363f3476380c511f1312e26484f489d7037c178805500ce1c5c7e687bd018a314a00bc04100e6005c6b58c4109d633123becebb1e591dc625c84b71b321bbc6ca44eb9a2a0edc080803309d634c40cf814b1f621c5c38c8fa71cf61d663a681270e7f)) (q (ReplayFast.packedGroup 6 0x7d60ce85b3050a05f66248c33020b0dd47ab406580120194082817d03ea361a0fcc66b0de107d66628d150066019c38b8fa703f207d467541f987ce077c67f83990e9a34c407a814c83eb00cc03387171d4a040439e417d80ca361c0328081020a002468a8d8902fa327401880670e3239ec76c81c700aa01dc17b87170f7a3a6c13f8d55042e3e642038cc482fb362468a80eb05ee071c7ac8ceb00b601dc02a827f1aaa365c10b80351e5a1c5c38c8e9b0f7a1c4c7cc84b10bc217a42f68d991b1e0c0c06781d303c234c46ca84b71b221a4c7028d8b0b96090c15d834507b23d04662410580ca00246208087850a361a032c081001204140fa80650862019468c80eb06020bc41f3827f1a1e3cb4043871703763f32043c30105e201e402a8f2f1e5a0aec38b83450f7a3f343a281e31a45019603281c9037a0bc4043817d1b0232446a4803100ce1c5c74d8ec70dde35342f7853d1a8105f6043817d00ca06ec18082f107d60f02043c06503760c04178808707d63f42043c0eb039206f405a81bb06020bc46c08d4900b6337404384d51a9a35042f787091d8d05f603281bb06020bc41f38fcd0e2e3cb403380331a3901960be8bf503f20edc1888ca31a720f740324bf582fa07e418082f107d607541e0cfcd0e2e3f4a0fcc21b05e233ec150839906020f9c67f81f904fe086c1788cfb053a348403c805507821c5c38e87bd1f9a1d7c0f18d2b1a22339c5fa8d669a4300d41608c7f1e6e32421e0cf2d00ce00c464a41f987ce0c040ea83d682fb0f040fc8d3902fa333266ec05b03be033a0fcc06d0e2e3a6c1788ec704363bcc14e82bb05420e6402a80790f7a3a94075830107ce33fc1a283d7018607e4080817d026233925fac1f702062fd20fcccdd03f217a43498cde9a3b09fc66043c186020bc41f581d51fa107d608281f5001202041e0843199160bc410d8cfb053a0b04687827f1a310f0668d843107821c5c033803319750f06178821b1d363bcc3b483c1054110c668d8d211a163464178821b0862347438b871d1d363bcc3af87691e7a0a8268ecf2d04fe343a218c0eb05e2086c0ce8f0f1a1e3cbc79682bb0e32027c04c87130eca12140268cbb1a3a349401a85cb048a048c2184d219a320fc40758d1b05e23d646718d1783a60532688cc95034234aa2d9c1d30b65340e0f0813a8b670fc4227c1550411101e7d3840683eb0024040810503ea113c6d9844f025616cc68147078c7218c22d9c2f104363cb438b8e9b1de61da476382a10d923f720bec2f1043601e402a81010066067c03387170e3a3e9c383875f02fa07dc2808d32889f0bc410d839d19f60a82203c10103461c1c0be8083025216cc2278501083a101a3bec21b064f328c74e8ccc83eb0bc410d832719e60e7468b82a1033a1de47748f2d00ce339c01881f4864f0bc41938e8106ea36cc081877d1a0709fc6af41f59e1e31fa082c081001204140fa82d698b319cc3784745898a12dc69386931a4107d6178821b03ea02f407880eb01ea309c61d81a1037a1d1462acc33188a33fc616839902023c5a3a2c1bd06020bc410d81031e2e0e643a24c3d86021d1667b8c4483eb0bc410d81f50e8a1eee6198c450ec3077c1f38cff185a0e64150877b1d421d340a68c3a8e8b31141788745184e1d8461d81a10e7209fc61e476197ca35c23a2c3e70206071418082f1043601e402a874518761eec78b83990ec20a7415d834507ae078c62a8e1b098a12dc62c869318a11eee1f3874502060714178821b0f760aec6bd47459ae206740ea820e83eb07d43a282f1050a34446814d4b8b76175a688c1a11a711d1617883eb050a1d1470a819d1a071ce41408d5c8e8b0bc439787391ae235e2397c1a3199907d63a2872f03e933fe0ef830119ef0f9c1eb472f8e8a1cbc6b5474f8c6a1984317472f80b2077c18080cf09620bc439781bd03923524043872909aa35346a28d410bde3b1c3b987930cae19fc6a5472f83be0c04178821b00aa06cc3a741f59ad60a146c0805906020bc410d807900aa33dc6c28ce51a22078c67f872f0e6a1ccc79287770ebe0a740fa81f705760f642cf83451b7219f434986591a051cbe0f1872e9b0b0a146c0805906020bc410d807900aa34e468881e31b7a386c6c284c5096e0a746e08db905761a4c1e883449a230bc403c8055019e12c468883d91d1533de1428d8106020bc410d807900aa06743dd874f0576078c14e87791d963abc7908fb70e5f33fc26284c1096e340c67b8db90d261cba6c2c1031c6d36060de81c519c91d163a283eb060235fe0ea83d71ea635ce08483b49a230bc410d807900aa1cd47928fca8e8b1d140ce8d111ae307541f5830105e2086c0e2810318073d3c78b474583aa0c043a28cef05e2086c02a81c519461d3e02c80791dfa033c15d84b11ded041604082f1043601e402a8009020a03c407580f501f230e46248c3b184e33b4628839d03421d3c78b82a1180607dc0018ecb0e463c8426e8082820b002408282d7987205fe1428d18820b0204178821b00f2015400482d71ae233b46b98d7f189230ec1ce8d9f0e9e0a8408281f70ef63b2c7508f211e4e05fa6bfc2f10e720a041428d5c9af30a046734d7380fa3e3a6b8c21b1ad235c46248e9d185935c617887391e6a0bc410d839d1b3e0a8407e87791dda) (q (ReplayFast.packedGroup 6 0x16fc75b4c4d83ca136c2d44c498a0e15ca622c18d067714342ba432986520cea61fc66d019d30f618b82c69877048c0d54c39855618b2619c6bf0dcd30b636086e698070ce434d4bfd80f601d43e44bf980f601e43dd4bf587060dc25f2c33107e91f2627184908f8701dc03a81a983da06a23ddc5af0c391df627f85688ef701543d28ebf1cee3b0c0068f988ecf0e741e447619db21e7a3adc0df01a60374650474588061cbe22c87159ede01a2347c1d701ee3e02275c0530f9e387c09b4431806e0f1606e80688787170431543c1806e1164193cf6f00cd0b5e65785ef195105fe0838f52829b14342b9412783b2041c0ca40998c8e12b2043c56d1bd101ce0e58375025d019631b8072802f0af410c8edc801300240328017010e310404c8bfd1a6102666c38087188204f4662814119d603d40a6406380ee015417b81c71cf1005e0328009002e05fc06882d701b6018c0698127192234e4178821b00aa342c09e8715197e053c6a380990ec234ea04cc10100f20e746cf82a1033a04643bc8f0f0ece1c3469582410576026402685351f9234f2093c1271a32049c09e874503a60f046d9832704210f060e9868e824f04f41f884eb197605040938ce285af002416b83c102fe005c032800905e2086c218828501a204f47c98045078905fe032817f07861cbc685814b19751cbe1e1817f002e019439780088eb317147e047398be21aea397c13d0e2a1d6c39787610e2a0bc410d80550e720e7415087791dd21dec0f08fd90436015438a8cbf0eb2054429a8cd88ef733b439c8081096203e438a805b0ef6052c0a78d470a66352406784c5060635323bdc715197e054466c85330a6a1d62397c05504361d6c38a813d0e5e1d8677d8d7319fd1cbe38a8ced0e7202043b081e10e5e052c6a284b71a911d86258871500b61d840a58e9d1a8a324425c80eb1a9a0c0c06747618e2a32fc39781510a6633623adcccd029634e2397c72f19ad1ce6668814b1a751c5638a8ce5029632d238ac141028a32fa1e1c17f00ca00241e18cbb01ea04f40a08d19029a338a1e1c00902fe005c03280f5027a1d6c3a281d307861a3e1f5821087871d6c3a281d30e7203d4178821b00aa04f46d9839d038e020415084b10ef63a84193868f0e290c9e10d83c3064d1d6e07a84eb827a0fc476683f10eb6086c09e81d303ae13ac080814119e63f6c6cf44eb85e201546688cb509d6336a3adc0f5027a08423acccd119b633540e384c101011d1639c8cee8787086c178839d05421dec3c781c707b20f0c7d48ccd03a604047cd473982823332397c4b719b51c5610480cf00b63c8a347c0f5027a0324108417f802e0bc410d806500120f040bf84311871128e34984f8886330ec0de8c2d0eb604fc62a8d6c82ff0024032801702fe0a0407882f1050a128c7c784308783005c03283c1001113ae1ce810306ea33d21e0c0f5043604f41e08c3909d606746b683eb1d9913ae2758c44878305fc09e80f507823d9c0db43c181ea0a14347820903aa3d9c1e0468f87d635941e0443199461ce46ae401780ca005c61f84311a5a052c66145b3882a104c35d44318012019400b8c3f0862330a275c3f1027a0832218c0f5027a05046b78ce9029b0fc4093c1d30421041603c82f31e3d020603c82f3073a3bd2032c0090102019406880a7020a049c62080db01be34c46c88d15029a355413f8d86829b33140198217029a0c040ea87cd1b1e365c2f6806b080f39f47cc414d842e36240fa8ceb029a361a0fac3751e361d1c13241278012021c082c065014a029c06880810012049c06d81051a1632ec019840706020fac0ea81f4880f346c2038ce31a3205360e983f10299101e1ba80ff0ed21d1c09741f59f9a314a082c065024e0204004810501b6029405381f5197e34e4019810106020f9c0358c4d0e2e33940ef8fcc83eb029c0fa8ccd0602075405383eb0202086c0528407033a300a203c1d507d6034410741f587d60c040ea8fcd0e2e09fc0fa803300d507d6660803500d50416032812701b6020410d80a7020a34ec65f839d006607d2082c065024e029c0408009020a333401984071b65041606883f11a2e029c08281010066101c67980a51899101e10d839d03eb1d64150417d8992117a082ccd1020a32d2093c00905ae0194040800902fa086c05380d1024e07d45f28c2701aa30ec6b887ba83eb0a140fa83c59946035469c41f5850a0fac0fa81b71c2907d6651872f1ae233ba093c127185a311406880a7014a07d461d80e318a2040410d830107ce1d846198d770152029c06887790f920a7415d83450cfa1a4c34741f5988a075408083c51866086c61e83991f220a82093c0d1014e049c1428301043607d40ef8d3901c636e405c87cd0e2a0aec14e87c30ef63a8419883d707321d3466f85ef19a907d605180a701a234e40718db905023574677821b0206333401f81f50ef23ecc14e41f584360154776870d1d8e0ff42f08dff1b6d049e093819d1ae20fac18082851afe33ba093c28504363bf415d82d9053a1de4776812682fb0204004806501a2029c0be81f509d50f063be8db283eb020410d800900ca0344053817d050a35b20bec1f51f1607d4622819d1ad205f470a8d650efa32920bec21b02fa328c77e82bb053a1de46d98bf919dd07d60fa82850eb5) (ReplayFast.packedGroup 6 0x182436a47318e6200040078d8ea0bf16ec31b85d8a0bb05147f7505b81ba1c2282cce7f00cd415e1a983b0a0ab0ffc22a5053857a3daa397c4d30612189c33d47098e5e1c227c3c21b1f0d4146286858f0a7d413e2c7833aa09b0c9412f504b8c12181c564504988463692823c5b90bf141161da82cd1c61410e4ff8b21024624ea820c6030c122d3281fcb471b562d022b6c10f0ad940f63a38134a077085c17b8264a073141c2ba50378a921b3a81ac7050d3540ce3138de889f708a427d50319c6e1aec31482b89adb076c1d58307205e041c1eb815d033614346b6853e885b010c2e5842ca05f041c77d502d8c72170c239862aa0570884138502985560b7a813c2030dfe0fda704c2ed01ca1a14704502586921ab27d8c5ef1f61408e2a386d4a04303fc1759018a03f15bc0cb5019837e406280ec6fd0de1406e06280bb071e0d1264bc07500f6325a6cfcd9f0a8540660708d64a02f06fc07f8130a02b07340985013862e0f92808c27f0bb103560d280d5010521e67e48878a01f17b417580e10ef6116400780151f6940367fb855a8bfb017c02e85fc85870dd43e2408585860212805c21704c9402614a8ddea00f017c02d86b50a89401635c8544a007037417590018f7a359438b800300cd3ffe10d8e009ffb08f41b34ffb8bd23eca763c2f11d8d3fc602e8ff08f031c4c3c04ff98d4a0d8a7fbc5050a513cce7998f2c9feb16e42ec4ff38d6a150a7f8c0590511377603b8ddc9fdf0bdc7ac4fe7818602ec7f34fed801e1162675c50519d535061ba82f71a813fae3238097095d3fa610b8fb49fcf058c1084e87838a3a1a7f2c4ff0a393f8636c8fd50a8e3f8409e88431f961692397c015000a1cba7f1c3491e1d3f867ea85570fb93f7e31e85d69fbb1c5c3ce84508ec31d840414fdb8c8a1b9a7ecc11f0a453f5e796871704c61ef21e0c3ff07813f5637d8e469fa7017c02d85050a853ad675a826c9fa3190434b4fcd831a06ca7e5c8430fba07c44174fc980be017433285fe9f8f0f341fc4fc580be01742dc85fc9f831c743d18fbf88a2001c0334fb78c4e18a42fc4fb585d63802384c7091f313ece10b8fb185f23e627d6c4e71daf3b5c3d94fab9c32117a7d4c4d708bd07e637e81f89f4b12747d1c40b08f515b62b6819a9adb0f346b64f9f8abe06027cdc1cf1f230bec1e44e71838a39c27c7c053039a1cd27c6c50f08321aea7c5c56f1c0d3e1e178826c8d331a64371869c9edf072c09b4f679eba1aea7b1c1e507bd3d762698623083211f27abc57502de0e8a7a9c1750ac93d4603f81ac9e9b19943784f458d8a1b3a7a0c5af0b993cf628685731a32151279bc6091e6b173c797c6a10da13c9e0ea8d728a331a9c28c85d08db30e4436c4f258b72175a791c5ad0b9933ee2ec85d7009e33ea78fc5bb054a18b278dc35706dd3c663268f178b62185a78ac647012e0b82789c24f06e13c4620380689e1f1b242d886ac9e0f0edc36d4f03876e1bca6c0cd810a893bf63648ef78b5a1ab2381c4e30b451b6638186d89deb108c2e64eef8846147265ec203036932e62be857a834332f465c81a118d53bae08f83629dbb048c1b14ed58d8e1b42769c34902320d8a767c34906c53b3625f865b0eee1cd2762c5af0b9d3ae62a48cb49d6f118c30b4eb38a963672756c5af052a118c30e4e9f89fe152c74ec11f0a3d33ce2ab86fb19e51d1625d87449d1f0a5430c4e8d869e39ea745c6c30dcd3a162a48de69d03182436746df8aae1b7a73ec5610b561ab273dc295074139e63708e37845e08c435d4e278d7608c41da4e1f80f20ba439a4e1b8976100c22c8f6308d9385625f8e11880617bc22c4e0d8bde115a6f4c33b0905372e03d84bd0f79370617b81cf1d8536fe2cd85889b7b076c1d581949b7303d46b34db781ea075c0674db585fa0b346d9c223056136be3048b4a9b5b1b143684dab8c0e18145a24da98c12174a6d3c4fd0a3936962d785d09b430f1c1444d9f8d6a17f26cec4ff0a3d3666244848718dd364e18b83dc9b1f0c9c2284d8998ee052462e4d8781ee03a463a4d85896a0dfe38a845686f30de4352837e9b0314c420a86f10be2117a6bfc615002d35ee29885f89af317dc1384d778c2a19626b9c307019d35c67158e071adf18e43164d6d8b1e066a6b5c0ff0206317a094cf03025135a6086819a9acf07540674d6580a63a126afc2bf04360a6a6aec1c51aee1d440bd4d4d811e0b826a4c2e9063a372c14d4d478bba190c32280a0853b0ba410c82bd0539351626185e708b134662678d189a8306fc75681349a7b076c1d58d3b860e0f5a69cc3ab1c7134ce03f84949a5b025c0dc4d2b890e168a693c1e50b4934962d685ce9a470e2c1b64d21849e0daa1c2c38506d9347638186e69a3718d43734d198822117a68bc07500f2344611e82c8889701ec03a84928883110400f844a9a1f1c043734d0b87160dc267fc04d093a33ee205844299eb0d241b04cf3872a3832677c5070a4d33b6283852899d710e42944ce98e0a0cfc34b4ce78a921b4a672c25706e1338e282852699bf0aac1da4cdd8c121b4266dc5bb0c55336623a857299ab16f42eb4cd188361492666c18d0ae9330e2df802c99831c1419f83fa997f1afc1334cbb8e0a1b9a65ac51f19471a8c3694ca1849e0dba62ac1f10b51314e35085cc98a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4325828f08c239e4016861b1021222e2a48a06910707b42d4488181be3eb2432c54f0da904160e381048103071c040485f89a640ca42ec6051b59216e06f8fc0906b01546e04823896e36fa403c0df1b0913ae0e684ea8ecf0bcc3b341f585ee07d2042c63b205100ee01d8084900307247cf47fd898638323fdc6051b5d1dc606c87708fef0c046dc47f5820635723f7c0e311d11f5e07087d68fab12ec3ea47d3839e1f4a3e7c0570f9d1d960ee901e81ab00e406a46f78c763c7a36fc6031a491a761868d788ccf0e0c672456d86a60eba248c63719b510be0ee856c880f154c7e943938dfa3d3216bc3930dbd021e0ee808683ef189471f40ab8df61bca051c3051be1012e02586350ff618dc44188070c76200411e807500f20b24400404b8ff6201c3fb8485085e012c42f86451069012e025807700ea01ec0fb8c8b00f2327420386e30c8213ec64b80a3019a0ad41d586f700f601d433384d7195a213c2f68ca88147012c0fb807500f6201c3fb80ab10b6028a055c075009601e403d81f7193a190427d863d00ee322c40386e3017e0acc15a8223075632541a08c8c814701d403d8cab014632a43208079193a201c37180ab192a088c159830905fa1a72055c05f00ea01e403d8c9d0c8213ec64b807719161b8c0558765195e32b434e85e905fa3d847d982b503b2076c3b7839918fe32943c783751f21028e03a807900f6327432084fb192e18f440380a3001e02bc05580ad089a124464a82230566097c184804705ae309c3bd84528923113464b807b00ea124461380590eca0b5c2ff884e8ecb18f4320807700ea01ec6458079193a1b8c3468df306120eac06781d10fdd124605180af015a01ec03a88f90e1107de40387fb085e1fdc24287fd03ee217a240c47f08fa141c2058528889711fc23e802b082e333415b41f7900e1fdc03d807503ee216c403804b00ea01e43fb84850902007c225847c8903012c03a8079100e1fec3fe87f7090a1204225c4d3099e326c2258c2519320a1434c444b814600042258068890301d403c863d100e11f4015825f1926212c11e87f48897003c0578fdc83ef201c3fd87fd09f610bc3fb848508960334184847d082207da225c4fb0fee1214159802b08fa134c26781f780f601e42ff8c89109d052e37186f0814317bc384404b900e1fec203842f0fee1214050885d10be012c07680e901d610bc42e807b00f218f40a58d951b2234c42cf8bf910ed052e05f84fb05660ad41118c82813f1a9c2b4404b885e21743fb8485013a011404f819d01460004055807700f601d403c804b1b2a34546208cc5035e34c40a580670e3a1d7c0fb859f0921012e242809d003a13ec15982fd090a0274022804b0511028640387fb080e10bc3fb848509020304076847d0056007c205841710ba1d94294885f100e1fdc24280a10c7a097c2254481885e1fdc24287fd1d4e027c04e801d003e012c240847d019a131c159844b10bd1ffe0c687f98aea1ae41da444b8fee01dc03c863d08961fe46868d591aae06bc694859f10ee108c43247f9909608f43fc47fd90ba10be03a8079085d120600f8ced09011d9605f80c1056600ac23e44078ff6201c03a8079080e10be44587ff0c7a34444404407900e1fec03a807917fa30dc203842f04660b243fe442f80f601e403a8c9d0c7a1fdc42e84851aaa10bc0758d971d4e362c2e5884a885f01e403d8d5500ea327431e87f710ba1214371842f01da1a74307c64b0c3510be03a807900f6327403b8d150146003c000809f013a3a9c0d780451b1634c46628c410296019c38c871f1b2e1d943ba85cb085e183c411851b1bcd101e61b88070ff62ff442e84fb080e02fc15982b504460d04641c63d0dc601dc03d80751906322c64a83ab191b1fbc07782889907039c1444407900e1fdc3fd885d09f630dc5fe863d090a0034056807b00ea320c64b8c91193e3234111825f056632b4023804f0612309c6538caf086217a42034c9180ee01d403d8c8b03ba13ec64b868d05fa32b465782b30bd2008c118884f1f3a3d82646c07500f601dc64581dd051201644138699190b132c27a482789b20c2406747ef80f601d46528c9f19220fe41ed88270fdd320e27d87f7090a027400e804500960acc17e8288986f201c3fd87f710ba1214051800f000202bc03b807b00ea01e4268847d08fe00ac00f8419082215bc6418c851a2602740738c3700d21c5c3ce8459191316c430e4c8380ee01d427d82b3017e0c2404e8c8d1912320c2f78601109d2ff63fb885d090a217e400864900f601d403c82c909261874119841b0b56176a3fec85d100218f45fc87fc90bb1914320883597f2220a3ffc88b0c821ffa3fcc4230ff1209e11e88348ff7201c41387f717fa1fea42dc4db09211fee03a807910fa18ec31b87fb1a2221da418c18d2071209e3fb882717f220c45fe8876906319145fe87fa905735ec723482780f601e430d807b00ea01e4163868309211fde371807b00ea01e441586370c8a18f4321885d10be1fdc30d861d0c961aa437982c7076e0c5c4188e7b104d20ae68b86e300ea01e442d86470c7e18e43fe888311020b1c18b883500ee01ec03c861b0c3a192c35486f3074a0f344154d179a2e419431d864720c541963fb863917f21ffa831cbf910b9209e1e68826a0c3) (ReplayFast.packedGroup 6 0x247c30d861d0c9619342d586a10bf2339c4aa491f92b215246f3891e9227218c715828f08c2183c4b7861b0c3a192c32685ab0bf225a2307c461051e218c30781230c3a16ac35386a906ca1484119841b0bb9183e4318e2b051e11844a5860f1436186c30e864b0c9a16ac2fc8a168c1f38ac14784610c1e244c30d861d0c9619342d585f9121d183e230828f1c56251c4f7860f0df20edc4e789d1145e1b1c1ee861b0d021b424e7c28f08c215240f68de7139e13fc30e89dd0b560b4424e80951a8d27be4f9861b0c3a192c32685ab0bf227ba4a5c61d0c3616ac2d8864b0bf228fa431c94710c62dd44a58af512d734744b5486390c6255e4ab896d0a92379c48e4863992234c409188631d9e2a4a431cabf09fe218a698cc911a53048c5e94c978816175a648ca2d148628644f6c54913ad25ae4b586f893af379c4eb496b89a61cbc241840b1e49251e1e68c90924b34546528019059f0a3c23082cf0dfe27b44b58bdf124a325c3dd861b128e192c37c8d1d876e394a492c9250f7618744b186a119cd24963dd81230c3a1a9c28f8549124925ae4b58b8917162df4620c6090da21b1c53f496b988225b44af895712d6345e2a490609883048c6208bad17462eac3048cab9ff21b42620cabf09fe048c28f854917a73b3c5524abf973a3a1454449ed8dfe11846418c37157e2f4c4f687bb121927b63dd861b0c3a28e44f686a10a9207b46204bd38f7628da55fc461157d2bee7298946859f0b3c378860f851e118430742cf8dea0f341db82cf16ea252c7298af4859f1bd41e68461051e2afc1ea86f109a6120c68b84170832102c0478cab059e12bc07b8afb09fe24f44318bd316112bee57d8bd312a1345e24180251ae52afe5218c83186e275c2a486c7157d345600c8cae9a2713fc3f24d1182de0ec2687c12312c934362d686030b99336e27f85ad198b0d2414f4caf8d7a1bec37884d30906105c20c8caa994b32a46524cad805a0d6c28886ba9953134c27783350d31329619a801919523292655c6bb074e1bd2654c2d1194f120c20580250546327c27884ae994b0064241802505ca0a8c0478c9f819e32761ea8c92993707b42d24c998a8e14fa64bcaf50f762bc264ac6bd1a1d324e37e86f480332f6c00c4ac98f76186c565864d15912f6e04b81b7188a11bc238818b030e025c5ed82e519260ccc7b04c938046031415c4bdb844609445ed4c918dfe1bd2646c6bd1a39006600c833a9917088c2ee4c418b5219fc3674bfd89e235ca5eec33105c92f6e15c80c5005924a639f8928957f29047408a3493bb16a426d8e630a39249654f896310eb048c76748638a921f96091851e8d270744067418f867240d200cc16f051e11840c780190d2617543f28bdb124a3c2430e8bdd157d1f96230828f13ba28b430e86a907491756237847110ea175440587e510c6048c76788208bab0a9c0c985d5005a2fc621e84ae90eb11bc14784610dfa1bec43a8c7f19060b3c5efc7bb0c3a2dc44a98bdd8d523b72167cba3175a2eac79b8233059d21d643d87bb10e92f6e7848ac48033063c00c869297b3048c1b34bd584a6177200cc57108de2f5400c86fd09f11756153819318fe00b407c825d05c915c62b88019092e17525ebc6c50da5175612985de8ae30a9c0c9801908de11c42b884f9017617525e6c9411067182449f47eb8a922d1a3f3c54916a115c626d857108de0a3c230870509e231fc02d8bdb0fce220c41945d5979a00b200cc01917ae12bc2b884710baa1faa5e7c2530bb123a6353861c8bab1b8473c82b9018a0bf401682e5021a17523f5cbd7088d1f9e3f387bb0fd5006637083ad0ae21aec1538193095e11bc2388019087a249a00cc4470032013c1678c7e906f07b40d3483390661eec41b469391d22f5c5e7846f031e2f5427c81270dce1abc7448f3d17b21a4c2fd4bd985ca088c5ec4bdb8a8e15025ecc2b906121a5a5e9c12303da2f4a5ebc01d00360ae4064819497ab02fc05e82b9004e06525e7cc33031e12bc238844691d3063c2b8846f08e2064c1538c1f18fe00b44748bcd81f2094417248e9895e013c167c33305c9083e5e68bcf0b3e2f1a0c7c57102de11bc238828f08c201f416882cf093a126404a808f1882063c10786e117e231fc47485dd0d6e2ff481848e9990623a461d8924841f05bc147846105761b9c35f8bf118fe320c10788e99e122afa107c16f17e20a3c474820f024624967848924841f310464580c905ce0c24182820f17be2f545ee8bdb17b22f5c5e984c500aa073c0728f969917310415c80cf045206ec0e88bd517a62f745ed8bd917ae015417b80e3096e3e5a474cc4111d1320e51487bb145931fe1518191019d2fc640587e51876218a0c7c2d100fa063c2ef816f051e11845f886ff18fe1eec4a381a915e12fc662086f491f323e42cd85a117e131fe4a581a915e931061838dbd03b600840674c37942a1eec50c418f85a2177c0c74927a00e00b20c7c07d124e063a613c51f184b1aac1b1492782de0a3c2308c2518763c2449487bb124d30960b7828f08c20a8c0c880cf184a30ec3dd87e6984b30ec3f54c1f80b6017c2a248e987f20fd40e8838f0415063e2b888e9004e00840c9818f1ae60ae45fec3090df12fbe30e86a90b5e0e944ef48e99b7a23a437c48f997de167c60f48e99b7a)) (q (ReplayFast.packedGroup 6 0xb04824487d88c2048c43e890b00fe3b3c24984231535242e7fe8b6290fb048c767898c90cf08cc7fa48298a92379c4b84813884639d43258e51091d200e38086948fdb2444481895f047a33d448e4521831a1b9c358857486cf25ec51a8a0f08460b3e03f8492854f016c2a24019992a0d9c00c82a7059e0b4437e83930dea12641db8521143a253c57c87ed16f114864018829102614844a4482995e6148636285210da5204e1ee87ed062229e416f880f86921f62401c9e71216394c50947ed83da21ac1f283470622203c1b0436780320a9c16883670fda200c091896d123a14846f3480397a6148465a47ed9006290a1b3c019054e12641c983670fda24c4496892f101b15245eb47ed80320b3c15386fd0dea0d9c1db839308c221f43f6881312c625144b489210b5e108c73a85cd0d920d24406481387ba0c4416f823306c2378c1a4854912351fb63f6891486cf0b3c00c84990726118443e881302460d9c4148ecf152d0d9e0918eb906cd204e43388130a92379c4e989d5121f18147a2487d866a083a435c1ed076a0ebc0b783b703520f8403e831105c10d9e409812306ce0d8c119834705c60ed403e816f1875204e5148813141520a64148b0310262bb2414c1ed10ce048c41b81ad02de01f41d982e1076e20a2433ca391422204e211849310263692414c31107c1204e119807d05c5203e11982de8fdb243442e890e859f00643f682ce901b17a41bd480393da28b23f6c3350dfa1f0c23e841919f51fa623e87e3898e134c34a47e1876e0f723edc1231d711f6611983608f87131c269869a8bab048c7678a9a89330f3464942cf851e006416882a708c232541c982cf09321eec2ea860f971621745c145d58f76247c1c985210f7632d442e8d0e8a43151c828449987260b3c2908b7d0a1a326424c45218a4232245bd45219912257443a8a98859f0b3c29087bb0ae3217451d4521946a322451944ef824612be6128520893312bc5da849912bd12be30e86a72086147a24cc12319690b4620884cf08f90b3e51c87bb14850a9e0c685750ff2145420b82a708fa386404881b6841f094c16f409588162f52047c16f0acd01d63258e74803311bc00c8c9d0dfa324c1e986e70d62307c1948d4d019d006603a80191586023c03a89510031023e03a84ef142e006203acbdb0033025400c808f0d7e0a3c7108077041e0b3c03a8f0910510b3e03b8f090fc501d603b80751875083e3f0880d0f86200a04ac019041e01dc03a828f08c202543dd886718761fa2107c07700ea204c3f68c3b10d502563dd880e811f0254107808f092e273a047c08f041e02543078095195d083e04a82cf041e131c24c8ca6859f023c04a820e811f025465482cf0906023c77042cf812a00941518ca9193d083e65782cf012b0a9c238833b0326083c35f86e7095e0b4424e8095124e1772107c33b0756083c24c86f5095f15c419d420f8676064c2378471054e006414784610fb200b463f8095095e013c17280f5041e1b9c2b8c5710ba9083e03a820f10fa2f7c64147d98fb21eec3ed496b817e03044b54b6b8c12281257bc483098e12ba57ac54f11912b463608c4295931b047104ac58c122d4221dc43b0a512b0637d86f493df151c42b861b9bce206200cc0190c36025c4f78ac09587025c560cac11586066c0db4ac3804e00a415c80cd09052b0606480cb12d52a8e350861c944b009c0cd49ef8c3600646528951944a27bc04b828f08c225445618ac0944b2a8c4f78e2b051e118451289510f762b1478c861d0b561a8436985490bf22e82562cba51d0a2a72551c951154627ba561c9dd013d2a8e715828f08c232bc5128aa31e3218742d586a10d5216bc54f8bb30c021be413083b706f52a8e3dd8bb693df27bc5518ac312a22df2561cc4117112a8e4a889ef15462e8c5d58a3f15252a8e2a489e10daa18246f38a9a93c3379c5514951854e025c4a84025804a27824f7c09708c232bc5ce89ef1715285e04b8a1695831eec5b54abf8d560d8251fc6091da9289604b84d30906105c20c81b7075a0eac35d86e10de928860fe80ce942f324c1d581b693df1df44eec16f036d25464ee843512a22786063848293bb3fac4e7c4c70bae10642414951886a10f40168929831206da492c6ff0de1186e00c892509de24a44a88a171d1238ac147846113de1eec4e7809f0c36187432685ab0c022b240ba895c939f2dfc4b089dd1595254650b8e891c560a3c23089ef0f762e6430d861d0c9a16ac3008b969253006449289e112a2285c4e7828f1252286e1db86f8939f273c1478a1b15822b4427f81230a3e15245624951803224944a889e0943705d47844951958625445b681231e1913be50b86fd1f720c1c15c802b0906032c2778c0307ad285e269830912d5027e04f861c93c3006449289e113df27bc15c80cd090627ce20c8c9693df08c411185d893c30a3c2308c3713c21eec5f789df144205d448649e193c2289448889dd82ea1df24e7c6fb0dea1bc418384d312d70ae40158482924b329400c8d150c1e24924acc3471a2125562a48b3a929b181c7a2494b8a922cf248fcd2912d9244e0ec8863820e065a307c863128e38ac14784610c1e244c30d861d0c9619342d585f916e625244b58af29227251c5bb894d12d62bda307c8631c560a3c23089130c1e) (ReplayFast.packedGroup 6 0x118c24784930b360b04474856297bf379c52d471182f63a843884a979bce297a221cd0f1c62283400e802b0886176a074c1b3036e03a404e4a4789fe37b23f1c7e3056626de00e802b0885027e5ab8b6916ea118c04f48718da61a8c28e483f9a1e38c42ec480984b2177a2dfc5bf0b7a3262376c58f1889009621c86ed111620fc012904f1a3a343c32186bf0bae106c21a88088ddb20fc012904f1a3a343c32186ed1a1e190c5ef85dc8ddb10d4376483f887200948278d1d1076343c32185d70bb210d47198c98818b10d42ee40258c8632fc21c86bf031a3474012841b086a03144db86ed1116202628e84fd09fe1aec4048c928ddb1bb420d84390d7e20fc54b8d1509fa13fc35d8871192520fe20d85d9049232644218549107d1bb67e286ec936f10e40c68cbf0c8634740128435018a20ec376c9b719310a9e68888d0818b1ad435b85bf0b720a9c06286ed075d00960c68d1d0c8630dc0128a4719aa32625f8c6c70d8a29f2049c64301262fc268ec643003e024c21e8af69a2b147453487e706923c3c5a64a97952e2ea460f8fe3175934462a58b3e84c309841a486c706f5343e35b85bf141920fe7f2883e983f2e5427f8b78911727f444589f8854f062460f8fab054e326267dcc93075d03160628c98818f023406740258176031c01284f9094d339e2a7889e99b7395c75381b6998711fc65dc4d109a62bca65ac35304ae0dba657c5b10c9a1862062c0c5056532a664583b1193f07540d9482f8aa63f5221cc4391fee10fc21b8505183e326461b80c7105e0f3464f83ec994f324c1d84ca58afa251a64fc0c51f8a19ea21cc3d91fee10fc21b84391caa141460f8c990176030c75382110371327628286ba9933324c0168c9783122832649c35906b600b2648c3cd07ed322e0d981b701d2084257bcaf70959320e54a89871b26295263fc6ff079a39141d983090de5310e37186f298830ebc0fb86ba98772a146f68a6e986f1afc31e8c429867102c23e4c1f8d7e0d642df86ba9807138c5994bef840a0fe25efc2331c620d1c1b04bdb8c7a32525eac7d90bb521a6434836095f7141457d4bd382de15a25dcc6a906c11b762ab86dc97630f940f281b29733279c4e04b978c961a1a493c317124d2dce18b868896db16e42ed4b6389c6220a57dc5530a492bce37d86f095a32d3c3048b42958710e432185d693cf08f467a8a92803300644f381f90901291e2df85d694771b043934a358aa61b5a50cc23d1b49285e11e8956942307c42d24a0d876a38bc1d849ed8d8218fc65d49e7803218fc568495792ae17424e7c119035526de12485d892e33fe4369424d8b7e09342ec496980fe06a24b2cda512af106c294491d8c822b422eac0e11fd115c66f384998a8e149a00cc019123a25a431f8c950ae212641c985d4929f18f44f9449992d2204424c48038c7a200a3f1c94f0565126624c87e2831f19040c747e38ae2006437e895715f21f8c2b88a5307262bcc3638f0515e1255e37e80190fc615c400c86fd12ca0094230901d0c96134c3368483081625c437a8e75076e2bec5b8474d8e9a0f7a3f4c311089515c600c86fd0fc600644db801907261fa42b889cf12ae2ee45528cdb1739255e00c87e912d20e4c2b880251c5607e4241901d082e102c33689710a7e151c65a812312ad273e1c98bb5174620345d84571946a15c452149b783f2204423f47e38c7a1f8a3f4c7e90032247631e86fd0fc51fa637e89690c7e291c3f448118c7e32523f4c91d003225a40fc8393004a1184241840b203a192c33689711cea1fa440849718c7e327406784f11cc9247637e8461123a28a451c896d9d0a274a4b4c01912cb07e423f496388463f924afc203037125462118b16929f16fc645494982de0a3c1da49458a9224b611e8de290d30d1c1d74813823e32d23f1c9f30fc6120a3ffc549151d1fb611e8ec48c1f1adc2fc45d58c1e2df200cc0190dc61b9431f86f503f21bc423e8f5d082e15d41d486ba8a431dd43d242918d560d9200cc6fd18660a4437e852100324074336846f0ffe21a44a2452187aa1bd200cc6fd18661bf429080190baa1fb480e864b0dfa148423083931cea204678b895c8bab0a4400c881108c224b42ea8c95102521f62a38fd49027048c43e8813139124b680e864b192a39d43f4c1230fd23b3c54f48118dfa11bc49688110dea0f4c1ea8945819e13c44a2492d8dfa0e4c23086f10c9624b24a2c3410d3d24b673a892c9287177c2ec843d198524be19f83f4924f07b41f2491f9e3a1a7a48cc549127124462ab8e46921b01f41654909952e246c4e249038682033a480c08d036d21f611e8bd890273ae44e047e9824632d42a48ecf151d112e0f283e48523006437e87e90522112c3ff89b714fe246c5be47ff8dfa118448e83930dfa11844938b7a88971bf43f4829108c2286448e8a1486cf1b2478242918032112c1c983670ffe204c4a1890312ca257c211823d0521204e230844b07261bf443e88131232240243ec92712b91ffe22586fd08c2242448888131219112e3ff81f908950d9e00c836710fa00641b384610dfa24740918ecf14c10d9e230836708c20e4c37e891f102624b651989278b621bc4490c64b0c2d247e506891d80ea1bc23f4c9f30fd1246648c891b847a33d248ac51b1b49242e21187bb0926))) (q (q (ReplayFast.packedGroup 6 0x9456e8997047a0d841a48a4e94130d4c69149e9811e1bec35e86e70c7e27644f18a0512e60c5c2c0889e93670c5c6c983b7172e02aa4d6c4db09511c6e1ac83a70e3524062d7861891531bec055889389b21bd23dcc7b9141a0ed41d88023060e0f5448080ce8f73164c23785768e9b017c7be408f804a023c63f894702de06342be82d70702224c3a68b251cba2cc23a6c74d16261a9c596474d8f7227e43a686a71366246c53b48a388c639d2449c6fb0d7a154c37386d70c9120c611e83608f731ee44188a47118a267c08f8ffc9063397458747b993ee291c4fd4381879a0d4c1c3856d0872088c1b5408f811e224c01283808887395445143818df62c8456e8fd50a8e15642a888c8811f276450489d911260e042d787b9115226b40c6808f0886141c418857d19de151c2d281f1142e22424d6ca5d1236267a221c443163922a637689fa8f732b6456b89e3132e141c50b474d94d6246c4d6455183e213762d2857d1e561bd21c0ca0f0aba330c365819d07322fe44f4846311521a9c3dd8e75068e0d6c0b7828f0c960bd41d98af3076e0f542be8df50d46140c5118a27027a1fd41c084dd0aa21ee474c874d06c513762d185a501c613740f38e90870301541c08816944f39d43258af30afa1eec17a8bf9027621f42d185a501c613740f88e871186154c67e4a23905e27e2507c5af15ae278c56a8997047a22a435c8956912727646798892941329944d3891b140527c62cd848e93d3266c52c891b13ed224e012844311262cb44ff89e59d3e2322449c89313f6252652e88c511af047c767489389fe224c211894911ae14724a4c42308c6242c7f2854b1121224e4498eb3023e27da46bc54b119922a623187bb12921a9a450c40d0889110e0c68443199a1654645489391ae2284449891b115127661c5873a92f7108c7a0471b9c7a02aa0b1c3531c620e2c38d408f9faa058c39d40258dda023c65f86fb196a00924bbc5490da9023e61b808e92eb032c27a4439879a15b454482b2811f10e40478cb513b227f436c8975141e25ec52089f109c62dcc3258fd515e6151c409497593f21bec4ba8a0912ee289c4f484e316e6192c3268af3144620ae2dc882a92eb281457389e512ea0c5c39d839507ca07c44504ae789fe138c4f1897316e637d4549c64b0afa2bca474c8e90d8e2a4a544c30907d929462a58c5491df0c5c4774903870e1cea477cb7307ba192c1db80aa91d70c5c2c048e98da6153446988ee91b30d4c469c38906d922e6268847e912f0edc82b45bf9bce2a22047c35f13b21b64376808e888706345ea42c189c62c9a047c9d90df632fc04784390e763f5416084430b7d1f8e2be87df876e2b022dfc54715b21f8c60185a90b4607c42be8ac1076e0f741ca88eb062e225a221c5bf0df632fc39d8fd5088605bc35387df0a8e2c3427f8e5d0a3e15f408f8ac1076e0f741ca8893062e2362221cd0f08860d1c474483f81d2202602681b68b7f3f542a38b2509fe147c08f855711990b0616089d9087216fc31e8fd50a8e1cec1ca8b1d1012148c08f88c49013106c2ef880f14b91f8e5aa8a6d06920d8c08f839511a516fe41f816f0d4e16fa3efca5115ce155c1a48eeb11711a9e2318ded0ace1a9c2be86170c962bca2dfc63d1faa151c39d86fb197e0e5458684ff1fca147c20d811f1012175c3ef85be85832764047883f030a2b8439d88511faa151c1ca82c109b616a40f888cc858318f437d88030d3e247c3358902813f0c5c343408f93b21b644ec809f0fc61bb437d8cbf1faa151c39d843916b60d241b183610466023c08f8aef05823f94523841b02de343c2ed4aef872a2352047c9b516ae2bbc5bb8b69062e118c1ee83b7158215f40478bb096b729e45378a85190613fc1db8df50afa2b023f1c9d90e7610e45ba8a9306920d8c08f839511dd027e4ec8fd50a8e1cec37d8cbf087218f43f1883f02de32645ad8c3b06920d8c1b082330bbe106c04f811f1fca0b061ca88e4813f26d45b4809f08c60b042494c3b94f230ec27f8a8496b72d5c5378c4516b532665ba8a931722311667a8fe50466106c2ef4bd58d7232a20b1c16303652a5e27e8578907f343c31e883f0bb20d1c3ec47e3831a18f462287e30d7215e44a784d108f91f8e1da83b1060e1f8a4ecc6ed004923a607481b7009a2f52420cca51cb9206e6f389d8902715f42d147e78a9a204a2dbc565020315f437a403f99ea00fc1a490250b6e0402388c63d0bbd05b61c7816c8b0307c41f241019bea1ab46f681c90b6a04043884025804a281c0128439111610766f389cc824b32942b14025804a04920bdc38f204d04961cc819d11d2210440d8b35033a13fc58d812514d21f9c1a48df513563c3c2be859d169a251c1c98ae520262d4a092c4ff0732147c7f28117024a1074534885910aa26ac5a88df51bda16040bd87510e1a08d467a481b8a92206c6f38a5c90372a5c27f854907323f946f38425083a206c40b8a651302147c6f68df5022e16040bd87511bc608d43864a978a92379c52c484190822cfa422c57d0725210654b895514be2c4459589a11082211423183490d8e13fc3be836306c237d43568101024a08d40e485b50e2123a621c8b1f16522c3458e8bdf14b62674592834908c60d8411988e90836177c2ed863d0b722c9c78c8b2291d3) (ReplayFast.packedGroup 6 0x246c52a423f807a08fc4c38083007a08fc37689bb06a61b0c1a88a3f138633244d789630a9a234c44c423f86a2020c376803d0a06415c0b78adb047e2e4427f85650afa1bd437c86fd0c962eac304809e847f16bc2b6828f033a186432586f30dfa08fc5c984ff084108fe3dd85af0c3212fc30483171bb630f47a0868b047e03643b884230e56139a281c3530dda2b6c47483b706a61b0c6c98503199216dc2a685688b6f26b46f38a6e8ad315a44f488d311a915a646988e48a072a5436386d30a9a234c4784439879a29021a8c03d163d020e376803d007e2e5460f8083007e2eb42d783510843415c2b6816f051e0de62b283790c31020e01e803f01060d464848a30810700f401f8b790dda00fc1e68b010d860edc4e28a131b2633245d7403d8dda00f4041835108421524414843908cb15246f18fe50b961b5221ccde7130910ae3048312884300f41a88549010624b42a4841c86a300fc4d5803f007a020c50382d7923629a2164c6fd0cca0e4c34b87290d2908de48681b881070d4c0f3823706a2020c68b854912ee18146f3898f0db6262a041c23706a215b4147905702de1524376819d1a2e0b5c21585bf12ee3f9421184210852172c16482c50efa397418a857f010611a43d48722885715246f389010c961be4379857d0dfa397454542d785ae08da1a8c5490d861bb468b83510b7e3f946f389e10846332453943519a2e0edc2a483530d861bb416b8de70daa18144d6835109fe0f7c1b6836f03e238c40b785650afa10ac664839314e110ae1c488ae86a32a2c6648a6c85af25dc68b85490d861bb43028ad912c60b5c1a8843902de2b8c215839288730d4c361808f076a1ad427d85fa86a32c146648ae885af1bb456c896305ae2bac3328ae885af1b0c6648ae2846f1bb401f823720ae15b41a8816f137a0b5c37c842b8afa397216bc2d713910d4611b856d051e415c0b7803f0dda0d442158b9d177613fc37e85b688571bb4480864b0df21bcc2be86fd1cba2e7a1a8cae50ada0a3c1a987f11bb508de11b8239807e26aa11bc03f076e0d4c11b823886273b1434382bd120108e658483df03e2234c47d4237876e1bb41a986c30b5e08dc11c83dd07be10e418981f10c3a240432584bf08561bf466486f10afa1fc48248da505920d4443084291bba3972215c42b06d910e61a986c307ba0f7c15e81f120920db42158cc90712236a215c38911f90d465cf8cc916b908e657e8b0b199227a45764237876e364c572403d807e15a401e899d14b6379c48d888a807b0d4c01e81e7879a10e201ec56906a6079c1a8856d051e415c0b786c30dda11945298a7f103a207c53b87bb08c62404535864b19921be4540857d0c1230f411c85651e8200f411b842a88cb1b1c232836717061b4436d860917111196363856d051e1b4448086090c961bcc37e8b2686f315f432586f883cf0d4c0f3835193061b1c4698df71129079e1db835306a2079c6f3854f11a623821a8ca5307be07c446988aa83cf1bb41a983b710da1b0c1cc86c71bf22fe436981e709fa1aac281886f011e0df41bd83dd07be05bc175859d203211942b341e78b5e1b1c356835117f237e40ce86d310ba21bc1ee83df062a079c2ce85650ac61fd42328fb506f121be46988ba90db29dc6f3854f11a623722b4c03f137215a450e823d19ea2a0a2b4c6ed16de2e2c2b486ff079a1bcc2b682d78c960b5a2b4ca8306a61b0c5c585af10de21b44dc8af90ad213f4281850111c60edc1de83bf0ada310414786f30c3a1bf42328b8d1bb6404c11f823703e61c2a471caf907be07c446988e28ad32be41a9836f13722e2c1a986c3046638c40b78ded0ad22d6411c8cc9171929061a984398ada10e41118e28943f379c4e84a13975a2e544e289e916c121de2718c5490e719b41978bef019d058e2118b188097108c588403f8db229040258025151e287c520804b004a29e45af89bf15fe2e8c43b8873033a0e643768b8f08c6284c27f8a4702de058c514834919ea0d8c15e8aa3007d29e6025802514822a3c025802514822bfc4df8811174a0c5c3768b8f1426287e4178b70942713fc5098a2906920d8c08f8cf311d9284e1ee83b720ae05bc37d85b693cf279c5164a0b90fa3f924dac9b5141641244f4823d143d282e505891b14dd26d64da8a129483276402589a113fa289e48d8a5e9447009c64b49b5936a246c53c4a0f82de06ca4acc3b712b127a6231890a935b41243f8c23306dd1c6e27185a8893f0c5c5b9859f07c90e062a5835f823e309a16bc28f120108e62308317059601f46ed8da50c2a106c4d68b72823b06cc64580c903aa3912047ce271419012e012808f009631fc1e6894702de0634055857d07023f8416b822d023a08e44648b2d1d3e2c8211cc239133e39744ce4239847a08e455f85648473231452e88d7163908b637d8391045904764fd86bd1cba15944fc84fd15f6310421d84331925012e679808f0df61af4373863f004a27a4507849f009626a45a2823d022733d4533404b8096268c18b85811191012e1af804b0e36267c44889a713021fc40f8834906c6044c08e836107be0f940f78239076e0bb41df80ab0c9639d43dcc46508ce1c2a38dc23d062e33d41f281f1114d127e37d86bd0dce06343dc86b90e3615e41d9849f076e3d8c0da4a0f93d2)) (q (ReplayFast.packedGroup 6 0x3f5a4abc0551a8124be03d8ecc922b014c754490d852e388a38ac71508a124262f78e731f6123ce3b7871d00ce00147cc485b828a216c70e87c70026000c6c748f180ee3a1a023c0471cbd23a61298ff491cf093c17248e58cf21bca471c63d11c30b2436d48dd81ee3bfa1f0c31707c119ae3358c3e91b713fc46ac11b0a3d22ee1fa88af860636da456c3d1079e033a455c955164922966678c47028233c244ec0a30c01226619686690d31039e073809c887f3a6438c4437887e10da44ac5070a16066a447c1d1033522260168189194d221e15e83dc910b197c316487f814617ea43dc63d0bb121e651282b0877f062c1df487385fa0c0c316486f817a25d2436c04f0bad21861a9836c90a30764083813a9083076c0cd4829852a3c22410c40b0059207e558854915592076098800b0f79206e19c82e4882f105c23d481589aa117a405c5110221061e0c385748ff3296c52f854914d11fd601a88068fe3102439547b98d6e0daa3d4c5d90ee31adc1b74731934215244ce472b86aa0d5c0164437886e16da391c7231186153c58f47238a9a1524463468d80aa400a336c30d04e10a9e1538b288b6f3c6c1b78355005907f60dc81b703fa066a2b4cae515ae152456d452580ae1cc224cc2011441112e2dd863b179d110e08485428103086c040442b811606d21dfc5150ae902562dd863b055618b41df80950c760aac04b825305c50efe0c687f90dde0eca04ac2ab0b7618ec318862d09a6025423d43799236296a1a8c5431a0614fa11cc6050c1228f211ac4231635023e18b844a81070f540c283b0807f108c587403d87a619b43794025807a0094047803f174e020c547811d8a0a15c2047c03d007e00940478bb5023a15242a78b7d1caa23ca08ec025007a023c54d8025007e00f40478de71769023e11c803d004a020c72a8af5023a023c35986b70d19047604783510105023e04783530106009401e82390dda39541a386b9077e15c452b8989150e22b472d83610a9e07c408e83b70da60f940b786a10d460de2047c235004a020c36086ed047200f42828e550d76023c2d5816f085615c452b88ad0a9e07c472d86d31bc60f941db86a313120de615e837888572a1c6fc88e6846b020c11c803d004a08d41dfc9d31bce153c22142359446020c01e802506de212411a4239804a00f401f8b46807b0efc01e835304722e645164239807a1ae404184990472020c2d783bf007a1ae450b89a0847300f41a983bf143e08e21dfc03d0d72020c24c803d085614942b4834706c208f41df45698a4a10ac01f85b713911496215803d06a600fc4eb8a42885700f435b86b30d7208e42b4842b0106395434685470a9e149420d8a1911211a3637f83cd18fe251c37386f3030a15f42cb8d2707f20c0c346867b067a17f4067442b810615a411c803d06a61acc37f83cd18fe251c37383ed030a15f42cb872312e6192c2158d2707f20c0c3468815067a033a343c705065e0fea2b4c239007a020c34386b909321ae42108e550ad11a1e1a986870e47395467346879caa0d4c6f389cb113a07c483086d30b4a206c362857d072627520f3c20303cd08e63438083007a1ae430982388d0f00f41a9803f140d184e2d78a16847f118c03a403d847e26840418505084200f22dbc49f010500f62db803c8477151c671403d847e288c11d8a2d10f6184c01e423b810616bc11d823f143e08fc1b782330b9e21743048686886710cc294468786de288c11a887910fd184e11a836e847708fc01f8a31047e00fc0418bad04760dba11fc23f0b6f151c6718082877f379c4c6423f81060d440418e550a0a08fc1df84210ad3379c4bf888f0da607c483086c50b4a263c422898a847f0efc2b4854f047e16dc2dfce55113d16de2b4823f007e222a2b4c3bf047e1072281c705125d127e2828420877f020c1df83518d8214141a84421847a10821dfc0830a0a3954360803f047e0efc28286c1084208f44cc889b03e2396c1db8c4119c61be42a384398afa1692210c3610d52255a1dfc97d13ea22940f883df076e0f9462083170de61bf45224351879a31041f6423f81060dbc511823b10a208d211dc2330a0a259211ac255048e1b0c0f98de5081a14a20f9c24704aa00b20f3c38f1981020e01e8083004a2cda041c083004a00f45908549022f379c5304083807a00fc0128b81010631fc0b7818d10822e6a041c025007e020c51c8ba7138e2ed43768b9b09fe079c5818889110a2a7c1a48cf51e1e0d8c11d82351766045c36d8bb7062e364c1f283bd077e07940f981b302de1ee43be41e79606221c1db8a9f1b260d245db8f0f17660e4c164857d0c7e37d45b2408386a6079c3618025007e271c5da8ba716061bb45cd84ff0106415c2b6816f051e291c3be8e5d06f22d943098cc9093e2eda041c353076e0f7c0f888d311e900f6376803d01060d4411f8c7f079a251c1f6816f030a15f42cb8439084239744dd442193ce192c37f842b0a0621cc405891b104108fe1a880830dda00f411f8421138225e44dd85af09fe261c3639024884300f411f8351010610844f385b713a221743638a2b0da21b6c3048a2e884308fc01e89e70dda00f40418351047e10844da83b71b26140c31f85b710ba15a22dbc23d1ffa24546f1456990160b245154503952a246c517442193d6) (q (ReplayFast.packedGroup 6 0x1b0c28d8b2913f22b5c5908f3515d208cc4ce8c0700e2016437286b1050a057c0ac8c0105be2fcc2a1854107b6135460581e31ae500ee0b686bd0d822e0c5c5803b181e146c59480d59daa296a01dc6e10912151c358803b01aa0554396854081ab1b0435f8441094206e42a38167092e121409e86bd0d861ac40358b7b0e2e1c643ce8ed901aa14f45b485731116218c5c7819f0a9224d206ac44901aa1d82224cbc913722f2a01dc6c10d7e1104242813d007626bc47c8cff170e112247cc6e511f212aa4d7c5470d6205542a148f98a8e1af436086c30d62059c0dc888b16f62e3c29f8549135e067c49a403b8d821afc22084850a8e2d9424486bd0dca1b0c5c2801d009a013c2558d190076059c0dc853d111623e45c7cb1f024624e201dc13d02da151c35881550a82307403587190e423b643c58bf7171e09e434e803b18012e3e3578289115e17ea01dc03b1d922f425c5c16d180d12260b6848891f3151c47c8b8b17d92e1e019806b0e2e1e745c389b9182616842598880970f304460b85a1096a2202224c04d0d7e1b045f48bbd006601ac38b879d13722e1c2248bea971716742d08c1a88931274224476197d226e45f5448980662f0206cc0d9137212243b04b8793720ff42058451096a305a5c1c16d17812e0611189e696f71af436086c31652281c5afc1231281275600c85728dc305b4370491f8b2e07e2370c6c10d7a1fe476a8b5e84032cdc3f58b2082db1afc37086c10dca1b0c0b68b871716247c1a082010d2e410c302866516721524591491f8a8e05b448f8b650dc21b944ea8b810a8e1ac409c85990a8127565b286b11706275248fc6e10dca1a7c1a08b7b0dc21b9434a891f16ca1ac470980cf09ae14fa5bdc13916d22dec142816897172e1c5c4c6c10e452e1e5af816c970b1afc3608f3e96bf1af436086c31652281c091811f128223445af82018dc21b9410083411e1606e25afc54716ca1b8437286b116be2e0c29f84c909ae1a525c1c0cb0dc21b942658e1296bf151c5b286e10dca2e0c5c480c916bd2e0e2a38b650dc21b94358854102722e060678b5f865a19ac34b416d8a8e2d9435f86bd0d861ac45c08b83170a146c5a98a07168e41040918941167e05b45c3857d0b3a166c29f854108ba13e45f68155180905b62a386bf0d7a1b0405f80bd018201c41008b5f02da06e42b4808b011a26ac220831717fd2e1e2a38b650d7e1b043588b870a7e1504606845b08ba04e422380cf00de0134027826f037205541454b878a8e2d943578b871712117426c85f89713126406781dd03652e1e357826f0cf217ea5c2c6bd0d822ca25c1cb830d7e152459b860916792e0635f8b8117061534467860911912e0e35f86c1164218245934b818d7a1b045bf8b29023e2df25bfc6bd11a12df635e86c3140d2dee35881d703a615025bbcb81171a180c5c3416d840605b25bac6070c122dea5b7cb7f0c0a2e125b4c6b1027215040eb816696cb1ac402d805f0a852d86457869496bf126406780eb03712d767d48544917718ec2e0862c81cf18d433086fb01ce1a52401c63d0df6200c073c0e70d2d22a61e688a9158202ac37f88ba96b70eb40438c40917722ec4ba4b598b822d5e337862c96ab1af437d86e6961314c42ff4b0587720f7257dc3cd07e92bbe71b82b295d7192c7814ae9847a3cd2573c66f0bf12afe11e8ee490571bec4158af2915f13644574aa38cde2bca54dc5990de929be33785fa945f03743428a2e804700ac011801d19f5294e5298f2c92bb18244ae40e795e61ca40554045808a039a536c5491fc923a632288e88ecb18ec15583b3075e1adc08687650c6122162e08884834b06945368a6e952b197c1e14a8b861223720d2c1a514dd2a0e17b826a94ff3af482a4a798bda288a53bc5ed05ee3a0a539c6270565028626180a081a7034c0344893912619ea538c6ff115a1bd20d1c6091e81067e0cf8be3034a2f120cfc1a3033e2f1a537cc8f033e321a484c21b09862422536c1a31a110d961a5836494d738dc1584a57857e0ba418e4a559c6e38e2529cf31063913de05e80cb09ed291e2638c32947f006c51f4a458052006c31c86370889290e2f78b4a9483086415e8d48843f31a4631821f18cd28fe0148444947b00ac014835d081928e60df8f69025d04fe09f8c6a946301e417482bd1cd928be1748320945b19142eb4a2b9916074c0d94a2597422dec2a48bb28f3717a47d987730f36182a511c77b08b2003c510c0151c01287e31e8ce8931b18dc4c64a1d871e140a50cc4b309d1285e13780ce94271bc42c789f589a211ea4f5c54720c11f0e147873e8cc71f0c331862a93d313c477849e7809e20820a6c58f029927867ea85470fbf16942be87df07bd275e175905a93ab132429f49d183a203dc75849cb81ca3dda4e4c5371c6d270e0288f429383121c21649bd81e601640f18f8093770c1406749b9897626d6201845084630ad415882310c5526be083876487df0fbc37349ad839a04da4c7c0f3190926362dd862c9317198434b49898cc218b2080c3b70201261e313847c930b14342c7854493070d3c1dc837a92ff1984248497d8c821c1419c869692f318ec61c4767838e1d9a4bbc13f202d25d637f8c90910b18d4442403d8dfa00f204cc097013100ee06b803a849b1914126496580aa) (ReplayFast.packedGroup 6 0x28dc63b4719843208cc2fb8c7118f6178406880c1006a01a43a287170e321c7c6398ef3100e1c4c3c38c6905d20af414e8243063e18442448685081631d424b847c900f03e463a8807096a12e463885f718f9201e07c8c75006a1784603880718e1301e07a8c6101a2014403c85f718fa0bd46e287bd18ba070c5c54b69978612d425b8c7116d231e2602c13d028a300e09d8c5c978b0ba415e8a531afa0a6a0bfc1cd0392070c62e8c5f18c205fc5e28c2298031e7439283c718e2178422b4bff81ba1c5c3d7806d02a231846c384b70b362ec25fdc4b71e752fe60a8806c8c53017c3144bed99ee31aa4b5cc6b04ea318a314c3ab085e13540f18d7317862fb4639856f12d6066c3148e4897db13540f18d7317da2fde2988c7697e7184415c4bed81a2014c259807b0e661d7c0a385a103f60f6469e4be985f203cc5f48c710992040c5f682418bd231ea081c0590ed61dbc76587131c3a04d409883750006040c6b58c6b18da0a0c0ed8d7318c6033c6338301048231a25f6cfb317d7272c63140138026005409887471f312fa607982f90bde2f8470a8aff18e631bc2638be3892e13d25f0c7a30f4a387473b813117ab00447cc481d8f661ebc757881c97a301647bc4bcf83820bb43de498f82aa31aa408c2eb05e231a47b28c668503016407781610e1e075c6378531102231c463a83ff096a31ec14084d9019e0b9c184830d18ce3b446324811931e382c408900c973706fc5cd4bcb8a6631da5e4c21705d612d407284d909a631e4639807b179231840e18bc71f692f2603d84b500ae26e475f8ec3039a072462e817f18bd2f1e2f68c7a978b31a4072803500d21c5c3ce877918fa134c4dc8c72978303bc6c38c23006a148232bc4c10cae31e25d6c3f118d5148606f80688503114463b870f18de0ffc63e8b7d0cfe31a4140852082bf057c635445181de016425a805708a2003c2018c7317822eb42698bc50bda319418680cf0376075c0ea8c7918da166c7048bbc978b12d422b445188a22f0663e8b7d1779114625a8451175b03bc02c84b50f4a3afc73b87b317822ecc6348bad17612f0675f87b3096a136463c859b17622ef66348bb3850a31aa5d8c0e50d0a13b25d6c59b18f2075c06782e706120c346338c65043617b47cc4bab96fa31ea305c2bd063d14862f384891a8a14843054ba38bce185470d4ba180f23ffa5cecc671a7a317a5cdc53318b92e265c98b88973317bc2618ebf1dda2e5e22c8b95802a3ec20b2c16518d52e4e07282f90141291e6378a33892e291a4dec05901e6194a32bc4b5137a31d20a9c0a50bd23b1c3b987930cae184430a8c7302a638aa32bc6810bd20bac32a42b58d0217a41758a0d00f201dc0068c6718be22f47cc83ab060e0aec3b982b50f26184432b4a0d85d6015470087351cd6085410d87770576319c32b8d391c7218441d38a0c8f6b17a45c38a3282a706ec05a815309b62e4c6c38c61037a070c3da4b93899e017c34085e905d635cc633821b1d8e22f43b98e9b057a1e4c38b8c630cae1844168849718de10c45c4cc2313970a0c63541538d0217a405a81bb05d631d45be8c7100be133c2088153172631b45c48d7318ce3b1c3b9878b0f26272c32b84850c2211f25c9c1cf038e1ed663c856f18bd054e20884cf0d02381c24184850c2213a40a987770f692e2663a8b7d18e2133c02f868105d62e2462f81c503922e4662e8b8b8a7a31e25c4c5e9016a15bc63c81cd038631746308107171236f46338ec70ee61e4c32d4b89817e12648174b87800200347884b8580f612cc3d04b8398ba36247ac4b7f841a31aa5bec68305de179c25a84570f4a1fd63bb865a8ef331a417780e50142319410ec21d064f09d4635421d98f6179c3fa8c62841b06ec1938c61043a0554084810718be071c63683e9177e02fc1eb8ca904190c9e0dd81bd0386070462f8c7918da214409e81590a7a308c63883271d7e3ba47df43278a7a35b463388510ef20c9c632830b04ea09e41c78c6318d20f5c10c82bd07320a6a193c53d1ada319c638885102b2308c09e832712131bbc63e432792121ff4003832696f73ec463847cb85f612e422f853d0a6a178463c8c77039e196c411876d0f952de60ac8c6a95ff17bc1ff84c308b1090610c82bd04823c0414d4723811606e2153c723054d2bc62a6854f16e1069657f854915e106860d281a096d314dc1154b6581b63b9a574c6fd1535122e5748cd7091631d2574c48d090e31ca573c0df1dae286251bc4b50b4213b250cc487143128ce17c87a0935f0bd46bb49718322415a4a1c41708f605b435d4195821a065247cc24920bd039e33080e715e615f47f0486380fe048c0d64761823225c2396c29512011b8619a869689430af4634448998c6172c63744498f9e3db4400434d8b822b9a11cc6431285067e68c817d095505b6015802906b9026e3208c94810b0aac04282e301d6026a0b3c58f0de104561a6811506c501be11c8a330c0e28da01dc06f0076059c08f8b8916fd059e5be86c30a9a227a037c06f0d7a1b040b3854f1651059e01d86c1118501be360803b0d7a1c8c5bc403b80760e3c5c5403b82da00ec0378167170a1b0435f84470816301c09e828502be09f40ac8c15183230045f98bfb17c201ec25d902082cf05b4607803b02da151c35f86bd0d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae238ac5c10c4e17ea387c71518fa02a43978c79098231c43878717097a31cc034803718de125e24b886e8e5f018c63281bb03c2078c0eb8c5d0e5e31b238ac0a9016e018c63281bb098a2eac63c81e103c62e0c636426b816e018c63285ed098209ac63c81e103c631741ba8c6c8e1f3a6c7d38ea5016e018c632870f0bc23b1c7cc826b18ce0854008871518ba0dd463681d50f8e318238ac1bb019603240ec81e118be31e425e8c730822189c348c2b909060e64348470f9d4a02a40318c6503761c54636870f18f207840eb8c5d0e5f4174630471583aa077c0ed8c6118ba35ac3e3470f897a346463940638376018c3878c6102be07440eb81d51846317c63c8c6d050201dc63e8c6b04f209d46348c6301ba0bb401a89c3098212f46388c730bee3462387ca7700c606ec0a282f501b6317463581df03b2078413a827918da317c63c8c6318d20bb403b80350a6a31c426089c280c729fc03185e381c203742eacc6102be308a031c5e303760324635827d04ea308c63d8c6300a21754031871f18f21e1c3878c6d05da372c639871518ba074c63083db20a63dac2508c67057631f41148a728e2b31ac13e870f18f6018c63c85e31d4a1c5463081d11ad64052387c5e31d4a17ae0dd81df03b631746b581308bc71c5c2ea8a7689430bbc25045d59df229fa202c1d303a231743aa8c5e848b07540ef81db18c21e6c62e406383c6075c38a8c60808731dc17a8c230376032c064815f18c2051c62e8c6b03b209f4142828318be319463d8c6918c601dc02a82f7042e0f6c0708bcf1c02018c5188f210ec61dfc2f085eb0bc60dcc63387ab0fae19f4342860306c619ec39786ad048a1844639840500861254234415183a6318463581511846076462f807703c231e40dd84c518f609f4142828318ca31a463185e90ba911463b687a285eb31dc6c4815103a63182140c2f5050231ea17ac4c5175631e40f08d8885030a0463282f90bd20bd462e814518c207440eb81d51ad631e4636837504d61dbc70e89ac85eb0be40dd81d318c2036c3da428180a201840dd828105ea114462e8c6d03b2074c62f8c6100ee036c3de8c6b0efe1c3a5d5c4c3098a31c4529c53118f10a0614081d518c2294c0a28a7781de308a140c0ef18460a0403b8c5f03a231840a28a768503308c63682fb03760a040a28c6b18c209e413a81d718d2318c63c80dd006a13144e14281984631b417d8a7718c207440eb8c5f18f213145d5803518c609cc14080dd18d12eae0eb8c79098a0bec02981bb1cd2037453fc71318d129de38a8c7a94a703bc0f18c79098a076c62f8c2301b60bd447847158e261c523cdcea318bd1c5638a8c7d019231a43c0cc2318da0f6c17680db064e318c01a8a5305760af463382290e4a0f1c1598c710bc2189c3a28c728e2b308c06d8c6d0e2631a434087d70f060c9c7748f2d18c51c4e13c8c6a8e1f09e463483db09431a04190428180ee06ec1408f2888a307540ef81db18c2317462f80db028a23c217ac0cb017a030c61180a705ea0bec1778c6718da31a479381df03b6318462e8d6b028a09cc7998c6282a7017c0678d7306160c046338c6518d201e410d8c0701ba054c7da43ff85f212c432d43bd816e029c1738403077a17848158c63006a1c521dec0a70e8a0a0601a896a84d3138c0fd83bd07b9090e07a8d5282c309ec5d58c6882bf0394077c27d18d5039663d80ef18ca1e6c0af8c7702c21c3c0728c711816383c7a48c67003e00bc631848904361282072c15f18ee0a0463c870f18de1e6c6328c7b01de01642f683ff098211643d28ebf1cee1ecc7638c670612090c62e81d31aa623742698c7518e62ecc63480e50d0a2862121cc6518f617b40af8c770e1e31bc1ff828118f2130422c87a51cee3b1c63387a31c3a1e6c121837518d631b4141828503aa318c5e48c68848709a400889ac82bf1e6c6328c7b01de01646088c6f048631d4266815f18e20ffc2288c671e4e0c24636868f1aa631e462e84c106ea29da228cc6518f6057c63885ed182231bc53f8ec6848730443cd8c6518f603bc02c845118e2135c6058c670486033c6a981d503a231746368c5f06ea3022121c79b18ca31ec1818c6901ca1a144e5821b05e231bc631848900860af430587810485057e632879b1816319c10d8c7b182203bc0af8f491f26318c244801f005e12867d485e11d8e1dac3898c6b04860a14250479b8f3630460af80491f291e6e63d8c6518fa30444e5879a982331ec3408bbc8f37318c244879a8083010409a4c0d88be10246374c0b89ae03bc02c8f27061231b40678d5305ee074462e8c5f06ea39c43a48e7720162faa5e4c30901de01645458c751792033a603c5ed0bd231c47d78c7c8feb0e740c0445b98fa1a0c25c80e50bc20b9c066845b18ba014c0e58b9b18ca0c1463387f51c3d2e6e0e5805306ea2e247618edf1dda00441364b898016003475a47cb8d060394173830b060e31946338b8918c63b1c712860a88b7116c3e54a3780f2086c7da488585ce0bfc1808c6518da086c1ba826d0e8e39c2403cc7d019a02fc25c84c3098a12fc63a8c7118f231cc403888509f1201e2c78e2a8e3301e42fb8c7100ae31ec06880c1017a02fc38c8c2301e603bc5e88c7518c231a425a868505d20af4735831f03861e2463c878b1736) (ReplayFast.packedGroup 6 0x9e4632420d89a6188c6f441f585de0ba463e885f18cd0786059820c83a717a417c8f990ee61e4c1ff41bb8972130c63a87cd18e105a62f085f708a631c20b2c27318c5054625c82fb1d8504e6175815f18c2038426b81bf00aa04d42f0845f1a3214c41fe840918e631e46378dcb1b321e542168c7a826b0bac07081bf042e3e643b78e770eda14c463c84b71f1e167c5d0807b18ce31cc3138e2b0aba160a095cc65042e31c47d887730f4e1ff2081c3031dfd0396325844d0bfd038e6338079057a39aa031cc7b00c610442048c6f01c612a424588c102ca31d40af8c6118ee168458840e380c6007c0798f9301c62de462e40e380c61024021853100b2135407980cf05ce007c7c9841502be3184095816905060a141c784890bb631a456e83db18da26f463e815f18c206fc13e828318ca318c0818ffa80c713540af8c6100b2010c40a85310a7a31dc62e806318ca17dc63e8c7b01ca038c63a80f3142d038e25c80e281cb010c17382ef0269038e0df805301be168433f881d09d9018e071806318ea13540af8c610086039417382eb026b2f4463440e5902a178429e8c5d037e032463680df174223c4633862918bd038e0318c7502be318429e8c5d037e20542f084b918fa032406ec6ef18d903261ba903d1505018e0af8c6109aa14f462e81bf102a178402c804301e6018c63e89bd18da0dd4067813506121d2463380739cee3e1a031c15f18c231740df8be88087037463a80df008612dc63c80630e5e308a031c0dd18ea010c25b8c7902a231c45fb806318ca037463a8043096e31e40f18c6d03c231741ba81d718c207746b580df0b42051c1228a388087037463a80df037604e40718c6100e6308c0218c6d03be076c0f18c5d1ad631e40fa80c918ee04c43a58797104503260398c2302ca01cc61180dd18ea038c630804318da078c63c859f01be04e4072806318ca06ec05e8f491f26318c024821718de380417c8c7d18f6074c06441f581ca037463a80df00c631940dd80bd027a04fc7a4828518c63fa4634404381ba31d406f813900e6308c07280e318c20544638806318ca01540dd82f70e661d7c0fa8c5d03c231e42cf824503f614d4021424587b62ef2021c04318ed07d60318c6501ba31d406f80e503760bdc7c440e581ba31d406f806318ca01dc0568c5f03b2076c62e8b9b18d901ce0718c6101ba31d406f806318ca039403b80010016317c0ec81db18ba31b40a2905900e503960718c6101ba31d406f813900c631940dd872f0f4231e417b82eb0b3e31b43b1806d0e3a1d7c1ee81fa81c7037463a80df0272018c63281bb01ca07440ea8c2318be31b403b82f70f41037e06f80e30ba9056e0af8c60827317840ad81391845074e0a88c710822018c63282f705e231b463381db03c6217a064c0dd18ea018c632805503760324639848b0802139c3d987b10f5e1e643d587bd138211a417882eb18c618446338c6904460b34159413982be31840a88c7101ba31d40318c65019602f422f8d19003e10242098c7309523e4c03d8d99027a04e462e895718da076c0f18c5f0af631e42af8b0e82b717840a88c710376032c0e9845f1a3210246398c6f00f6056a0e9c06318ca0bdc1318c6d0ec60bd4122415b806e270a0a8c0dd18ea07d462e81d318c2038c25a81d918be01dc0dd806318ca01540ef8c6d05ee1ef43d781e118f2167c0a88c2309ce1214399876d0196161c2ae855f18e6270c7d1803718dd05460318c6500aa037463a81f518ba074c63080e3096a076462f80770376077c63682f71d863afc05e815102b63e4c02484df18dd054606e8c7503ea31740e98c6103c231e42cf81510272231a0a8cc7703ea31740ef8c6d01ba31d425a80438086054463e41f581ba31d40fa8c6101c612d40318c6500aa06ec2028c6d03b6317c03b84a304d617ae7618ebf08ad09ae0318c6505d631a406e8c7503ea318425a80e310b609aa251c063178e3192202c0dd18ea07d463084b501c6018c63282f7178e2e6a0fac0dd18ea12d40318c6501ca07440ea8c2318be31b406f87d081bb07d463480dd04d72ecc61141f5819602f427c80dd1846057c63080e100c631941758c7b00aa06ec05e867d1396318c10b81f51bfa3e4c2448711003e212c46484050f061dfc77687bd1f3209ac2f08dff18e1101663080e100c6319417587d7064231b40f481db036224ea0fac06318ca03746118c7b1396318c10b8311050e057c63080e105d601540dd80cb017a04f40ac8c5d03ea1e0c3eb8c6d03b6078c62f8c7900ee3b0c081826b097a3e64638828198e6178468c41f580c631941758eaf1dda09941ba8c6d03b61cf20c8ce1d0f8d037663d806318ca064406d8c6103a607440ea8c5d18be31b41ba80dd080a07d470e80050e3a01aa06ec19101ba31a406580bd0502128c63e41918e1e018c63281bb032231c42f68a2305ee31b43b185eb05eb39fc036419180c631943978c790e1e06ec0c88c7300f61d5417a876318da20d4776879b0a6a31723cdc2f706ea09940088ede8ec707540ef8c61028a31723aac19118e601ec387806318ca1cbc63c806d0e2e3ba475288350bd631b239ecc5f1ad61cf224bc2f90f690646208806318ca1cbc06580c9178634642f0849718de00dc03487171d363b1c63387151c5637a428681911c6e)) (q (ReplayFast.packedGroup 6 0x9160af80a1184505f60988c7d097e008402180e5019e03440568c6500aa041c62f8077021201c47168c79039205f2098c0210086039406780d1010231b40568c6500aa041c62f807702160424038802917861bbc35d8c79039204c463984bd02fb157c12287328263188c21f40e5815a3194072813118ce086c258810718be01dc038817d18e2135426b8c7918fa07241208e0082fb02b463280e50262319c2588055020e317c03b807102fa31f426c84d318f231cc0e48f7482fb086c258810718be01c47d885ef0ee62e843d381c904f631e420184d118e503960568c65020e317c08580df059a31d463e84c90996131c6388c790af631cc2f7855f01ca2cba098c4b100e22dfc25880ad18ca01540838c5f00ee01c439987351d861cdc7508e771d7e1eb40988c7d02fa133c63885ef172a09ee258845882fb041c62f807700e212c40568c6500aa1ccc75087370f5a04c463e8ec31d7e03f40138c7302fa0ae41cc880104f505f66398c7d096201dc03880550e6e1eb47618ebf0c2212440be855f04f731e426a8e1118e105f62588029003611b42358401090a11146374131896203f401384d709b2134c6388c7918e6157c400840304f502060568c6500aa041c62f8077021201c407e8027076e071c0be82cd06423a8404084b109ae1364269873718e231e463987ad0abe2004201839d07fa11b2040c3211d4205f4166810718be0edc0568c65021604240138bc30102178439c8c7108a6071c03880fd0052086c1ce8ba11d8e060425d876b0aba31cc76584830c220a82040c0210086033c1908ea102fa0b340838c5f038e0edc0568c650216042407e8029004e1014228808118e610540988e1718ce15743fa4081805205f4166810718be071c0568c650212042c0108043019e1014190878f1d420edc07e8027178602040988c67073a1d9c35d818106ee0dcc73e408180aa2f0c30886bb0c4a0202228c17d059a041c62f80ad18ca00a4084810b0042010c067840506423a841db80fd004e2f0c63c845118e620041ce845398ce098c098445198be105421fc5750905105602a86110c4e02060408c66880b2f0c2028c79097a31cc106c20d0d7510165e1853d18e212d463a8405097631ca202c43f09e23d9a190c17d059a041c62f81c7015a319402a80770216042403880290e66105463c8321096a14f4638432180520424085817d020e317c0e3807700e202b46328055059a1ccc01080430962033c20a8c790f0a1dbc1db8027178631d46c38f8318c231a41ed83210cfa101463884bb18e610fc2f08ec718ce189c098443f8cf610b631186ba880b2f0c20244159786130463884058e723ea2166c0210086034406f80cf099a31d20bec10718be02b46328021008631f40be80d101be033c63a84c90996131c6388c7918e6157c16643fd8c2204c463342cd9c2a11443e9417d98fa041c62f81c7015a319402a807700e20b3415987331d861db475f817d18e217bc1d8ca2108b105f60838c5f038e00a429e853518f231dc411817d18e90b362f08c7d020e317c0e383b7015a3194085810900e2009c5e186bb0b8204c46338ba10567042408384c5098631e47168c7082630ec415c40ad821604240138bc304e202b463880b18bea1aea056cbc3021604240138271016231f42f0810718be01c409880ad098603f401380df18ea131c2658c7318f231ec201855f08b22e8c3cf8c671d321eac400827b88da0e645f940ad81de02b461141319786042c084802704e202c463e80210086033c0988c2302c203cc63a41318042010c06780d1021604240138271020e317c03880ad978602c463e84c30bc201dc5bf8ec080e3009c5e182e7015a0b3463e827100e23174084810b016101c6173802100860acc1668c7d004e02b41388671019e31ec32f85e107fa31c405b80b301fa10140388c230262051422b8c6b18c21e9c13a87211782318a038c15f04fa09ec079807118c231a463a813f0d0a233a202c2e7004e02b413885e107fa31c405b874b0f4e115a1ffcc751b0e03cc6308c23028a01b21fec0ad066e0b3463e4337804e1a72166c2cd01590bee01080f31f090ace05682b318fa0b361778a7e856702b4173802704e219dc05682e70042009c02180cf05660ae463382e918d20b3438c896a859b0d0433d42b385ce008405680290036009c5e18c930a22056e13880b18be61aea056c0a705ce03f4014801b0042009c0218c6505f20bdc17582f118fa31b46348c6704d631d405687f717a2318461180b10732324c1d58c5f02b60acc822832918c61bbc33d803518f2167c166810b0a2a3174241814518e63cb421f8800859b178405b80a717861aec39c8c710e8a220463984851eb9056e63282f118ce02c4014802100360be463e80271786189465640b198ca0bac634804305ce02b417b8c6d0042033c1788c67004e38e419b83d6815b319417c8c7d09a631cc26b8c710806136463c802104d631d41788c6705d631a417b8c6d016e02cc05880ad05ce03f4013867305660ae416683990756318c62f82170abe20043a887570e1a1e5c01a85871846167c0ad426b85f231f402184cd1021098e31286ba83eb12dc2be8bc3205e3bec62f81090a2214d463886bb03ea31cc2af89b90f4609163b6858a83eb3bec014902f03ea31a41068c7d05f2) (ReplayFast.packedGroup 6 0x12d42f5427780360204166806284db020462e8077038a03f40388ede818305bc00d8c7101023174010804300c60c3406084b1096a033c63a8d8701f203cc6308c69184606f60a287808183020400d816f00c60c3416685e1010231740e28077003631c40388c6b04fa3b0461140638c1e17e435a81108037020462e805300e22f0c06085e100c6006c63285f718fa31ec0208c5f00ee07140de87350eee1c4c63481c78d02196a0dec0c10036319413780210086034406f80cf099231d2020c10d021e02c200dc1bd184603042f08041010231741ba801b18da31ac05281bf038a04b46308c5f07d234f46338fc31d8d006e01480210036020462e804106ea31b403880c10bc2018c120804318d6071c63483e707ae324c3e68c7501be2e846338d3d1015071e0408c5d008231ac1ba8c6d037a308c06085e100e203f42f181c707d231840a28f7f11e5071e060826d0be201c403185e101023174020837518da0904014801b0042009c0218bc3038d09b62f1806301023174020837518da31f415a8c7a84830c041838c6918ce178c5d041bd8082020462e826d0486010c0608063010231740af8c61037e06f417d8c7501be17845e18c6b050a0a0c6348c6318f63fa415a807718fa317c2f88e4a837b1784180826f060e31a46328c670bc628da031c1bd184601040408c5d0482018c136cc6d06ea090e0778c6480c706f461184b1018200840218063019e35cc187880680c703cc0318c75096e31e2120c1bd1846057c63080c10bc2020462e801b027a051c09f8f9318ee0a1413e828301e62eac6348c6518c631d409a8c7c837b0304020808118ba00a400d8021004e010c5e181bd1b1205145d58c6b18c231f434e85f118ca0dd4636830f07d2071e65683d6837b06f4054806c837b02d40408c5d01fa3aea099c08118ba00840218132818300a4060845e82671ca407c8c6d1ebe0dd4632410b806e037c57384e918e612147c5410580e20f1c633807913850306020808118ba01c407e801b004e033406084b109aa133c264827118f231cc63a8c65039a01ec06f837518da31ac6b2813d1f262efc611814518c101060408c5d00e203f402084b109aa133c2648c7918e631d40e6807b01be3b7a020c08118ba01c4014801b0086117c2f0810518ea042c611815f05f603cc6308f93037e09bc09e804118c9042e0858c69020a31d4014851108be020462e80fd00862f0c099853118f2073409b8e1d037a04f40a28c6b18c2361c77184f909ea0fcc39341bd8bc617840408c5d00e22f0c4798c65016217dc0868c7d18be13144784133821631a42f18511010215046c482f50265042e0828c750052117c0108043021603e43e681031ec2201a082c02908be17840408c5d00e2037c0de8c790a6231dc1068c23038e04cc6c48c690e9238740828e770e3a3194033800504d908360af8063028e31820e3c1bd18f214c404081331c3a362438e817c837b037c014845f0bc214440408c5d00e203f45e181cd096e3b7c03b8b8918be319408680b082fb178c03641058086042c17f81bb020904ce0408c5d01fa14c46c4813282632e1c6f5410b8102317407e802902160bfc18082fd18ca31b4633845f0bc23dbc097c7471f0d042e0408c5d00e203f40108043019e2f4406880f5184631840a281bf025e245470e80010e3a019a083c71318c9041619b8c7c81cb1d44776821b015b0dd4132408180e203f40148bc3020e04240858c5f00ee020405680e518fa0c0c1878309061a31a46368c6718ca178c1ce8055020a31c429e8c79041a31cc40084bd1d25041604080e518fa0c34632830918ce086c0388105178e3e62082c08101ca31f41868c6500aa041c62f830f18da0c24633839d04360c0c63485e3015a033403b807101fa00a43b58eed1d963a6476182a1030212ec308810481cb04c43b5808101ca31a417f8c6505fa319c10d8b7b010203946348107060204243258e2d0df104c60838c5f01020394634830118da0bf4633839d05fe319410d80ad019a01c407e80291d963a6415081810c221854082c55d090631ca072c10518e203946328081019a00a4137845e820b03946328131184601440838c5f01020c2c636830518ce178c05680bf00ee01c407e804309861cd40828787033a05f41ec83db18c2113c635417d8bc6128463d4131820e317c04080e518ca0c2c636830518ce0e74636815f18c20f6c2f18a4104ee318a072c5e3015a041c62f807701ca31e42628131184609042f18fe917d504c6056849718f5039615985e3015a01540838c5f00ee01c4761853d173231c2056c081017e041c62f8071004202940e481bd038e31e46308c6d0ca6057c1858c7d1846319429e80a118e102060838c5f04f631c404081c917150206010804301ca033c0be8c611b0e04c463e824318d21a0c25c80d1010231b40568c65020e317c03b8321141905f60988c7d0566041c62f81bd064205f4639813118fa008402180e5019e03440568c6500aa01dc03880fd0052009c39987351d421ddc5d0865d18ce18443484321826231f4056824118c909ee0988c7d0042010c07280cf01a202b4632810718be01dc03885ef098609ec63081bd0ef60ec20bec13118fa008402180e5019e03440568c65020e317c03884bf02fa31c42f7827b18c206f4511427b81a2))) (q (q (ReplayFast.packedGroup 6 0xc035413381b631842f18c6901be31d4021813d175a3b8a064cc2301b63184064812f931e041600d80430275032606d8c610bc631a406f8c750086317463583f1019204f477140c98bc631a417f8c65060231b41818c7d0bd2029406441038086034406f8c750bc631a40818c7d0f9a033c63884c71a8a100c63940fd80a20f1c8158c6718c601e417980351cd1030631d82e48103010c02e89bb18ce1c5c3db80cf1ebe0c346348c7d0d0212fc4d740738386372a038c59d07b607ea031c0f9020500866308c23028a008406e80a9016a0174029cfef18c90086021802106063e0a010cc61184631a40298c650dde308c01081bc80a70b0c06e4021861a0c3c63282c318d9006e5e18029003631c40318c5f021a043c01084b10986130425d8c7d18f231cc2b7842d0905008603980c118f204140298c65003631c40408c5d00e2008463081bf0301008600d8c7100a6319401080fd18fa030463c88af18d2057c6118bc713ad03f603980c118f2006c638805318ca17bc082808118ba01c451181bf048a3182039c05318ca006c638808118ba01c40978073027e31f42f78b9b18da0c041838c6918ce1f2c7638c750ee61e9c70a8aff18e637ec6374073819a014c63280c118f2006c638808118ba03f405280df0bc631d4634813306060bf409b8c7d18ce1d242f78072827f014c632808118ba01c407e830f061231b463381cb06ea3dca097c05318ca030463c806318be020462e807101fa15bc639807b025e04fc63e830f18da072c7aa413f825e018c62f80c118f215bc639855d00a6319400d8c710102317403885ef1736386c6368615060e319a097c0cd018231e40408c5d01fa029406f85e318ea31a4099830305fa04dc63e8c670e861eac0b04053825e0c14633807900e20bfc63485e301023174029830b18da072c7618eaf01fa056c6308d650f8e04fc13e8c2282c3018c62f801b18e215742b787d518e5056e09782ff18d2178c0408c5d061631b40e5830518ce01e418680bf00e203f40218d65027a0fb4108412f80c6317c087810d004e2f0c097815b18f904be09781611846006c10e8c7082c3006c0b08c70825f030463c810501023174010804318ea1a3c2658c61019e06fc0798c23028a006c63880710a490416010804301a2037c06784cb18e903964928d3c81830304632808118ba073400d8c7100e21c4c6348c6b0bc609f413a8c2318c600d40348721020a270c3d385e11fd903060608c61048231a400d8c7101ca31f42f7808118ba01c4635812f01b609da097c1cd144503061208c69003631c40728c7d0bde04bc0408c5d008608240c980c106ea2fb4636412f8102317407e82fd0602319c6368375025e26b2104c0e518fa0904634806318be020462e80fd07320624104830118da0dd47cd878d135908261208c6901ea006c63880e518fa17bc0408c5d039a018c62f80710042010c0c980df018231d41ba89d118da31ac63983e70f9e082409e8be081cb0904634808118ba07340318c5f00e203f40218303059a03946b28edf04f604f41ba8c6118da0fac07a83d703120822072c06318be00a4013807900f6319c0728c7284f709046348303059a020462e81cd00e203f46b28145027e09de1428c2284db17bc51142418bc6064e0408c5d039a006c638807103032f1c51140e589a6189c15c81930905018e031824118fa020462e8077003631c4038802100860c0c16680e5019e2f4407a80f91846318463a8145096a3a1a072c24118fa020462e81c500ee006c638805300e212c4269873718e61e9c4da4063848231f40408c5d038a01dc00d8c7100a601c463485e303021cdc3d3806309a626d4639406398d2178c0408c5d038a01c403b805303021cdc3cb806318ca03941ba8c6d048231f43778c79010231741208c7d038a00a45e186eb0b1615742af8c730906187c3734181810231740318c6501ca0dd4636824118fa006c63884c10dde31e2072cc6901ca018c632801b18e2020462e802100860604636826d096212d432b80cf1b0e308c3e28c6084db31a42f1826c830303942f1806318ca020462e87d1003631c40408c5d0042010c25884b5019e31d40798d8718460b0c63040e58bc6090463e806318ca020462e81c5003631c403880fd00520334187830918da319c1ba839d01ca09b40c084bb0aba31cc33a84828483018c632808118ba071400d8c7100e217bc261827b054231a42f1827706ea090463642a184f6006c638806318ca17bc0408c5d05fa2214633427b803631c40318c650bde020462e80fd0042010c13d80d101be178c06080cf18ea31a41ba84cb098e31b46358c7918e60f9c7a7844884f7006c63884c300c631942f7808118ba071403b805300e21cd439b8e770f4e2e5a13bc01b18e2130c0408c5d038a01c403b806318ca17bc6f540c1803631c40408c5d01fa008402180d101be033c63a84cb098e31e42758c7280c7009c03180c10bc631a417f82708183018c060808118ba071403b801b18e201c413b8c7d18d609f463d8c230bce3b0213bc063004e19b2060c01b18e2009c261866d18f9018e0b780810036018c13d8c7502de03041858277010231740e280fd0042010c26688dd019e31841ff80f30e2e1d04611427b82de030418582770bc2020462e81c500ee006c638805300e2) (ReplayFast.packedGroup 6 0x2bc02d806b0976001c639406b8026005c63282eb0bc60602003c06b18ea010c7588013002e319417580471846178c0508c7d18f60c242f68c671d8e1dcc74d87a70e2e115400383c4815f01ac63a844d0026005c63282eb008e308c2f18c5d18d602bc2f080c918fa1c242608c790042037c636865307d23f9c7f985fc81bf0dd4541876f1d36387438b8f6f00060f12064c013002e319417585e3019102be009801718ca0bac2f180af18fa0326261826c815f31740358c750026005c63282eb008e308c0218c7b099a17b442789d71b92371c6398c79004202bc6338ec71d361c5c2188be318dd02be4268a8a80d7004c00b8c6505d6011c61185e3096a015e5e38708802f004c18880471846015c1868c7d002e31d403580818ef231c2035c057061a31f4009830b18da0c1463382e70bc6011c6118c7b00d609bc6318d19010101ae03c8051006a0af410c80690e2e1c7c7798787053a0a6c035831d0776193c3de401780ae0c14633830d18fa004c2f18047184631ec340832718c6005c03586110c2a1e0c6398ee9146610c463740818442004c0238c2300ae0c14633830d18fa033402e801b18e61854040843118de013c0168409081e31c431985e704de2d2202bc05d0086015c63a8eb118e603240578c708193015c63a805d00863e12057c05718ea017402180af1f0231e2057c05718ea017463d84bb0026178c0238c230086033c2668c7d0bce0bbc6e4806380c631aa02bc05d00260c440218c7b019e02bc09b8c7116fa015c13840af98f602bc22e8c70815f17840238c2300261a142f1804316fa31f426c84d30ce231e46398f4b0f4a3afc3d387870f661c843f7806d18c204f410883d9145e0c8c63382bb09f501ae174860a80c707840e68c5c802731a40098c7a80c330146304013820e004c02185e90bda31f463883030e99004e0238c2300c2016c02e805f002631946388c6b04fe318c10b803500d21c5c3ce8e9b1f3202dc22b406180c631f40238c23008601ac63282f900c23d840678c6701920c047638c6d1d361c5c036813d020a31746c481cb06ea2eac098406b81de018c63e80471846006c0218f5f08ba31c406f8c75098e31cc2018d450f4e1c841398c63006a03cc03580af0025037e06f80f302c903be077810681e7011c611803509620dfa077c06318fa011c611804305f201847b080cf18ce03247638e9b0e2e03bc63884c30e1103be0238c2300d200dc606406185f2011c6118043019a12c4030870918e21f3426a84cf18ea31e4639867f170a074c0e481cf0436317c6368c67075636d410b8c6280c3011c6118061002502be09e813a80c7011c611804300c60c0c63a80cf01be12c426b84d309b231c46398c791e9601ec3d28ebf1cee1d1401a8c6304e6319441a8ec718da319c3398db507560e9c8224055881210446378a1918e5011e5de89cb015e31f402c804718ea03cc02180550992033c631824318f61a0417385e302be31842f482171f3222f477682bd0f06319c3eb830718d902be02c804718ea03cc02180550992033c2f1831102be318400d830d06120c3c6328c6718da0f6c4e58c63050e087c520890d06ea31740ac813a80ab011c63a80f302be318402c804318e201540578c7d099a033c1868309061e31946338c6d1d8e3bb43c1905317d502be4e58c6301de04aa02ac0f318f6016402185ed0bce319463e830d1dfd011e1218c7b0d0a057c630804718ba04fc02a8c71015e1e243c587ef171502be0af8c6100361f5c6368c6b02b23bea02ac2eb096a17b45d887b31d7e3bb418c404785d6178c63d815f18c206fc0238c71096a29e2023c15102be31840df82eb00aa31ec34285e3008e02bc63b81350e6a1e1c3eb8c6d18d60ad41418c7d0272318a09ac4b714a502be023815f18c206fc175805518f61a142f18bfb041a31e2023c15f18c206fc17580550bc631ec057804718ee051c40e8bb0808f01ec639841100ee317c03c8c67015e057c63082eb0bc6016400d8bc30a62346429785e1008e2e6c6318c6d026a03920a8c15f18c206fc63d859f0b4231e463b8151015e14c48078c7082a3057c63081bf1396057c63085a118ee167c63c85e318f6318c10b815102b714c46384151896a17b47da413f82be31842cf85a1179631e202bc31118fa134c63984d918f2100c03d805701be12c4110822918c6319c174817f1d2904de63486850bc6135c2678c7d18e609c4110822918c635fc63341038e2614c463b84d500ba01440218c690a7a31746c4817d1dd204dc08180ce826f037c1858305061a31b46338c7d039601e40a84103826e151c00d804318d231ac08180fd84ea318c38f87870e2e3bcc00d813f18da056c62e87bf01fa0704630415b8e2e3bcc09f8c6d04ea318c38f8787039603f606880bf01fa09c41e38b6918ce361c8298c60827f02fc13a8c6301a2010c13883c7042a2f14633413792d600d4099c0d100d104be2f1801b00863ba40368103827a04ec6c440db976231ea054cc5d03962e0a053c5bb0bb902966de8c5e80c3036c0978c60802704cc62e85e318d2037c63a804300c203243e68c7101520294053810318f23e0c02e8c650bda004c5f08458820704cc62e85e318d2037c63a804300c203243e68c71015204dc081845700ba17b463241378f461e9c70e8721202a)) (q (ReplayFast.packedGroup 6 0x1ebc07a8c69000203447cc82650bc201ac00b8c7b18e20ad434280551f5231f2002c0471846001429040638002011c611801318ba015c635814518c20fa400380d100a22f0c74d80110f7a01ac0e281cd04ca1da462f8c79042a319c69c82d302e1015e000801318ba001c06880471846014402b83d900c21c5c38e80630ebe31840df8b650f7a01dc0d5406387d231aa02bc05318d200040098c5d000e011c611801100ae07340df8c7918c2361c03087210f16018c6388b931211018e003801318ba06fc6308d87039a31e40e28c5f0176011c611801b178614dc0318c6f02161a1463d4063809e102472f4061800e0344023806d1845015e0298c6900263174023868d1845014e0008c6b07ce0034008c07900ee2e72006c01318ba001c07a8c61037e03440238c2300a24002000c01318ba001c0688047184631b40e5800118d203d4630814500a629fc000c00701a2011c61180510026317463681cb00023b0c7768eaf001a31941ba80ad00223dba006c01318ba31b40e580471846014400380d100021ef438b800b18de00340178035001f318c1108007017e02ec0238c23003609c42f0802d104210246398dc918e100360098c5d18da072c0238c2300a2001c06880010f7a1c5c02b400b808e308c01b800e800331b40098c5d000e02ec00d807900f600040068c6718e6002c631822313ce31bc00787171d3602b41938c64801f001c06880471846006c02180b900ce361c030400b8016004c62e8c6d001e31941ba903b0ede38747b7400f800e018c6308d8701ee011c611807918ce003c00083110026317406883c70bc201c40a48c7b0d0a01a438b871f0f3a1dd40b4860d0d32379c41240718bc2011c611800f000e034479687170f3a1edc0b48c7d038e31ea031c0471846002c0098c5d000e03440a28f3280af011c61180158266001a009c013020e00541098007002603d463080f918ea015c63885350a7a31dc63c81c31045015e00a879d000e004c07c8c75096a2f1c22b40158026041c38b8007002603d463080f918ea03440238c2317f231dc29a853318e231e425a81c300da005c09e82f718d607d46364013800e011c6118c69002a31c429a853d18ee31e40098bff18f5004e00a8c710a7a31e429a8c77008e308c634812f0f66004c63a84b70b36036a009c213002a31c429e8c790a6a31dc634801318ca0bac0238c23000e034402880f718c2070c2ce807318e616242c284c50aba31f468c866f1c550056634801318ca0bac02b87170f3a3a6c5e38f99002a115202bc0471846001c068801b008604ec09e806c802f001c06881808027006c021813b18d2001c05f804718462f0c0098c710a6a14ec29e8c77045631e4138869d0bc231f463d84c505de2ffc34087b70cb5004e09e800701a2011c6118fcf027a31a400380d1008e308c00d879d18d61efc13a80fb1372318c6398f2d01fa178422b9055098631bc63e8a330e32189c63340078026178c0038c7100ae005c03884d500c631e2038c0af18da005c02b800718e2017c0238c230086028462e81cd18f2194c0388c7c8143028463a8057000e31c40098047184614d429e8c7718f2166c09787b301b502be00b8007015e31c200bc057000e31c4009801718ca0bac0238c230bc6037c637803713862e1c03d828081bf001c638840901be319c0508c75000e31c402f8013008603bc22f8d73019e31b4184845a81df004c00b8c6505d6178c0238c2300a2015c0038c71099e31cc03d87370f261e5c0508c7509ae31f43418e6b0576135463c80cd01be319c5e188230cb231dc308852f15dd037e0508c7500ae001c6388013002e319417580471846178c02880791742387c76185e10eee3ba405c8c6f081234647d48c7318fa18543418658817300dc29040a180ae001c638805f0026005c63282eb008e308c2f180510086132405080cf0612319c03c80b91d862e8477485e10862381463740b98142001c638805f0992010c067830f017103260df8c60814331ec0508c7318fa001c63884c900ae004c00b8c6505d6011c61185e300a2010c34085e902a624bc05ccc6d015f072c0e78b908143001c6388d190bc2005c0038c71002631f40508c6d00ae319417580471846178c5cd8c5d0a7a31e40e787b518f502860038c710992015c0238c23008601c60a98c7a80af001c638805f0026005c63282eb008e308c2f180430962015c03880a91b1231b46b98c67014231d405780b918fa3814637803700ce1c5c63d8e9b0bd23b1a050c0a118f2004c00b8c6505d6178c0238c2300ae01c40548c6d000e31c402f84b90ca631f205cc043000e31c402f80af18fa12fc6398eb10962004c00b8c6505d6178c0238c2300ae01c40548c6d1ae6201a057c0a118f2004c00b8c6505d6178c0238c2300ae01c40548c6d000e31c402f86528143004c00b8c6505d6178c0238c2300ae01c40548c6d000e31c402f8043096e131425e8c7518fa31cc1878eb080e312c40038c7100be010c5d58c7d00e231e425b84bd18ea31cc7588d190cd213e2038c00702b5015e00d8043027602d40038c71008e308c00985e3027a14d429e8c7718f212dc2628c7518fa02e40978c6d0eba31ac0aa807118c1001e02b80b5000d01ae00d8043027a04b46014057808e308c00985e3002e31941758056800f) (q (ReplayFast.packedGroup 6 0x25c3238af6839715f46fa41c99bea118c4f841c79c8e151c6ce41c58a96236a0ccc1dd0331070627f81751cba147c2ce8e60821741842a3810a821315f408441bf8cde0f0a0dec1d5153506ee49181191165050e1dc834f0d8e0dec1be83df07ba1b440a1897701c20bac3a48787063e181c0af41ab8d6e17ea0c9c3b91ac506465b58a068303046461288d482ff05fc69a86811a9d05fe342867f1a6d05f6286858f209e049c2a04171911a24ac0f8893882d33cf40b2c533024e0cea0b1c50d0b1e059c8278c49024e151479e866f05a10586330816682bf358c1d08fbb0e8e3b1a06dc5c101b503f67b880fc82b70bac6af41598d8232720aac0d714ad054e31a8662826704cc36d41518e0a01820a7c6471d1505261c48f1281a7170453740318062034a0a3c6351311051602e89ba827f190440d41398c6e352a09bc635152904d60ec8e6e82673f241644131879e2a22097c409082614a2096c04d08161274222412b872601b436d410b8da21a8466885cc820b152408241098a9e399a083c6051691041627f8fe51a56158a081c5a30ac6136c23084a681fb37bc01240738dfe01ca07dc4e31025001e4be8007008503e62c981f881e705bc2bc40ef8d7e3f6a071c6450662083a06fc123034d03762c986731249036e33783c30c6618ec05140d182120d72003c4cd0a06330407b800681932d8434f40b9871a1b7205bc30b04e101ce03986f4816b0f3403989468167286c1f140a78c6e029a057c6ff15f502b62c7850d19b102a65dc85ce814b058c59340a18e021b82040c6d900da17fa03dc8ad15d219aa03bc6770de101ce37f83f707ea22bc379407180be1fc2036c30b1ab501ae6dd86f480cf0a54657406387163482030c6411859015e33080558dfa1bca029c63105c6134c7d2402b80560ac415b8309205901461c48370808f18ec15582e280871c1432083390d3d00de3b885da806b1b1c542402f8c8e0b92010c25b002d006e73d899e802b229400a8cb3029e30c200ac149028630aa009c3490fb2417a008c4750e0d003e0168de50865003631c86470049002e0e8886110f1001e1878d66800b40fc3fd904116a5000e24e8ea68003002c6328713001631940098c5d008e308c0028c61028a000405b800701a231a407d82e90006319c63883c7077a178463983c11f6e291a005cc6b00020bc463382f718da0be463e8007017609ac63a82eb18d2004c62e8047184600146308145016e02cc06883e70016318c01a8f2d0e3a1c843af878b0dde34f463c8c5f0b3e1fbc76d82691101002e00082eb04fe31a2002c001000e03d463482e918ce0bbc63e82eb18ca02dc0028c010e2d001600380f518d200041758c65178225aa001c00105d2319c1778c7d05d61c9463240018026001c0688047184600040068c710006361c25b84b9001e31e463e8c650a6202a406e40038002011c008800701f600146398c61001a31c40098c5d1846005463280030e2e3a9474d8d190bc22f543e340058026317402384bf097a0012001cc61002a31940098c5d008e308c0a28011000e03ec000800d18e20344033800b000631bc70285e1032223ca00ac96b002631740238c23028a0044634800701a202fc0218f2d0e2e1c7c77987870036319c829801518d9006e38f87870e2e1edc0088c6900020034638800701a20f1c39285e118fa31ec340831f057613ec30886548023000405a801318ba001c06880bf008e308c02180f901ea06ec63a8c6118fa12dc007814518f231943778fef18d9003e0068c71008e308c25b84b918f231f42fb8102801b004c62e8007008e12d426184c118ea361c002cc7d004231e2000c00518ca00040098c5d000e034405f804718460144021800d027a05146358c6104ea0fa46c380f518c60f5c634800f0022005c1cb8af318f62f0434287171802038a00bc35306dd0046000800d000e004c62e80471846051463080f51b0e36243778c7d0ef2056a007c0471846004c62e8c6b000e02fc021814518c20fa41eb80f51b0e07140e68c5f18f20ea43778011010231f2006c01318ba003c00680c88023001c6c3801318ba073463c804718462f0c081853701610036003800f00c21c5c779801318ba071462f8001000a3194008800d18d2034405f80471846006c021801718ce00544b540179b7a081469e401584322f12007c001000a3194008800d18d2001c068804718460144734802f006e00d40078c6e8023001c05f801b00862f0c03c807718ce317c11483ab1b7a34e4744863b0e460fbc1eb40058002004c62e800701a202fc0238c230036010c0028c63042e005438b871d1de61d7c635801700a631a45e28c6700220f641f48c61037e2d946e2819d00ee0292008c0471846010c0028c63042e001c06880bf0002005438b8e9b04ca005c779805318d22f146338f99002631740088d3d12ca071462f4017802631740028c63042e005438b8e9b04ca31ac000800701a2011c6118051028a01ac63087bd07d2004200ac00518c6011c6118035002900160098c5d000e02ec0238c230036015c0a28c611b0e018c38b80b918de00143b98e770f4e005c03c807b18ce2e046394017808e308c003801318ba05146308d871b1203447c78c790a6231c46b08520800b001c0098c5d008e308c02b814518c2361c0318717000a) (ReplayFast.packedGroup 6 0x1df4159846104ed016602c8b1b16262c541b38a5880b3001402c82f881030d1c1a5836b13f10166004800508820c1402c808081b73cbc77a408188460bf202cc135084605bc02c842f021e37540cd888f09ee34fc6e9859f04c501666868b2f09fe147472e85470afa1502004c0810d62036c37d837300122a8c33781bf06120c7c02c863b139238e2004c08101b613f41a280db01021bec1b986b109fa00241178b1d164e2c84591829d133a0c8456b8e4d05ee0bd2190c6031a1a23bc24382fa845f036c190822f0642036c19b8b32845f108c19b822e86430bfc06d42f58a5a2bca10fcab306422ab206dc0810d6a0bd4337821f037e036c37186010a6e0aca10fc417043a0334065821f0df10c661a680d31c0e036a17ac0050632001417a82f886e7105c10e8c5885eb020400284fd05ea108c17e8d0d0a3a2d342a48b38868b2c4c58a85ad16321b7c1198d0b13ee331452c43238326296a190c42306422ae217fc323165909fe599822f9a1a2cba040c22f08c2381c17f86bd0df6020413f8b0f161a13fc373861f15e615f42b142fb813e2a4c2b14081954619bc04080aa84ff005465d847b08321bec35e82fb164e0a744ce86e70c3e02ac57983b70afa0d1456b88ad12860e1c19e8b1f07f6138c13f43459b262c9a17dc34505f62cb21a2c33706450bfe17f833996362c645868b130c120c0c193c6c714b10bfe1178e07069a08bc00282f9000a0bfc23082f508461f0413142ff96962d140528f2284c7343459c422f845e0c7c13186fb053a002458c899b162a0bfc56a8b130dbe08cc11e839106e227da17fcb130c06027c36f864b046608f4319833913ed002618f86fb053a0bfc18f8611064e0cdc5568b27133a0d1456b801516461b7c119823d072227e41b5834706aa01cc52d83b7016e1b241d180090ac23bda1a2c31f1646180c18b88ef1a1a1234165809f046608f432589f90c660ce61c587b8866f108c505432796420c8e27f89d91faa33cc4ff85471d3a232214ec6bd05390c866868ab484c708bc18f800506320c7c220826305fd0c7e2e0866f0c65098e00282f505f2108c6c682631a3e0c7c1ce8dc30dde18cc2d585cc863f2aec55a86c5063b40dc5584319963636b458a4305800a2d1c122cdad168108be11782450d7a1bec05582f78c421b9a122c22f06120014182822f05ee0c2417f8245061319bc62181be848b110400282f505f2108c13182450dc6188437942fd9e462d2a122c0a31aea303c37386e909e629ac1228dd71ba6033417e85c308be368c6e7868314850bde31d81bf000a0bdc182cb1b161a2c543628303a06e2c4217bc63b037e0bdc17fcb2d163a0bee5998b2f007e343217bc63b037e001422082f50c7606fc17b82f9965236b459142f78c76108c60782630dce1ba431585ab1de90bd60028b21168e2d0436282f3a06e2cda178c4231a1908be183822f0dca18ec53542639baa37442af8d1e845f0c1c22082f1056208c411786ef0cde098c35e82f285e32d5422082f10d5e18ac377866f05e7001460c8be71842303c2af8b2d007e2c72178c3b7051e1b9c375862b07861adc65082f10e7e2acc5568aaf1562119455d42f1940e222c502894d14010bbe43980eb068908d65948235168d0bae37e816085d3227c11e88c885cf24b44d042d383da231a166c0150eb10b265af8b288587155467742bd87a619d437942b78b8627d20eac63503a90ad63308a1e856719bc37842a18b1e2b020b2c58f02ce05f40b2866f1e790a7631d86e685371bec142c18700d50a062c7854082d71bd437883b70c960e84354861882971704337814b0c59056e44781b880b73aac0ad40598b8218ec44e8632802b016c02c83910029016642b805902d6210a02cc05910ad09fe0f285a682d71f742a7861a8187346c01240bb85a6005a02fc35303f1017631b86e680b7016c00a805d071627ba02ec01502d60e5c4028407107620640b588d70fb9016e02f805d00b6367c42680bb1faa215a05dc16b0fba05ac06180bb00be01744218fcb0422153c6978d430bda354213ec3b9110e377a0b5c01500b20e5442b4059802a0a0440c816b002a206413e805900be016c13f887b1bce151c7f940599092017402c8cf5046608f414483350fe50a061c4880484fb2064363885304fa3374424427d802a20641c48805101e005440c86c70da2214c02e80590c0e0a2442688e9203505ae4078ff0805f025c017401584fa016c02c816b002a1f720b5c05b00b205aa13ec73b13dd09ee3208e8a84ef1b8c3154273840a10aa137c6eb12f109a62aa826884db164c81c426b915a01ca103c38f040d09a61c286b90a4d09965a18e7b134509163158631061229aa121c3b700e5090601e86fd00aa1a5434b86f107aa3e0a03dc07b115a0152115cad1176a2b145dd422983ea26aa110c6431fe9087e49283d6843b15ac268841684371b4c3518565193600d210ccde50a51085e2118494842b1aec28a85130059084e5538b0b07722b4a07dc4e30d12192c7ea8af30a8e03ea107cae3127e07b459e420d8c761714154862c806301a40188033000108261558fbc83f7134c4c341118a2a04420cac1db075206520fcc3cd075d07d62a489a083c31bcc45786f480f301e41748ec283b31bfc7e341d58dfa262a0e9c6b90a12142c0f9836e839b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c1178a07020226ac13b86ff04c61bca13bc23d076e09dc59f8e9f11a2080c5078f0084ef0b241b24263847a1fb436f8b510cde2d32080ca070dfe2cd459f8e9f11a208fc72e81011e0108fe0b781751282025c65e422f8dfe2d4c3618a69069e37bc4d5821f16a208ae31c8e8a843f0c4c5758e7a831f05e409f818e83bf16bc08341d58dfe37ba0e5cdef130106c655d831d0d8e29220bccb4705e61b1c5304035806a04d609a8b26826f377c52d413596420356594860901a901d66ed85cf051e16ac3164035806a2cb45998b350c123b5452e403580ea00d4004813502f208ac06d813714d20d3c1dc81b11cf608cc4d58cf5049e281a09bc0050bc2182409b8a6682f3002401a8075026a05e45728b511d8a08cc53481b1869e0ee46ef81931cf60a3c0ba89ab1282068e323809705c505e60bc818f92961b520bcc075027e04d20bbc2c7085237720afc15f18a61b4209fced5027d057e655851b20c104fe3fc9060826b2d1c56e81351b56298409bc34f07721b1c4c18de706fa15340af4135968e01e676a8a6080eb01d4559403580b201e45998b350c1204d468b8034826b40dc59540798012016403a863900f200141a685c1037e19bc6b8828f01b6377c076ca670c1229a206dcae30c122b9203cc00900b201e403a40a18ad2418203cc4ff0c7201e405080db15ca1b1c2b486ce81b7377c1478ed516b22d32050ca6314d217040df866f0c5a118414785630afa1be43fc83b70d9e1a941d0407989fe16b403c834f053d01e653486c5206e297a03acab91576207c830405994c22d1c00dc0811bcd002600d86d90036002402c8b0f15562c3427f8075162e02845558a5900f22c5436b866502562c22050c4ff07262c5452c8079869e3c3a03ac66100ae2bcc0f18d3b007d01ae183823106e6295202cc01b0012016458e8b2101ce2c9403586ab08c62ab456b8a5b077239ec73a899d0c961904050406b8396118c03a8af280b3006c004805901ce01e419b80db09fa1aac59885af15b21bf452e83b900d6166407680ab1cf60f5c4cf83011fa103b6598864b0c320a5404d899e80d72b64560806b03be15042ab8b2b1cb6231206dc42310fa147203cc337155d016659684ff00b20e4c18c857d1bea2d0a02ccb2d09fe2d040738b430b6201640e58af280b3118c490403f8e9e0adc0a3401b80362c3458784ff16262aac58d803f06322c5c2d783270d5a0d3c52c403f96362c4c58a86c50c0a0c0a00dc00900b200fc03c86650db60edc06d80ed166229741a7897d003503b600a86db079e0f441db866502ee2c9452d834f123e01ec1978e7b133a19040c780ed027e3a5c1704107869e1b1c3564079820e01e458e8b35165e16b43028ef480f3005408386fd00f204d4592813714b60d3c48f83ed00f6249458f83b70afa39ec4ce818f040e136c15385a2826f08fc5924135826a2d44451864b12fa3ab44d54135826a18145a484631146192c4be890b1349041e59680791686041c5a086650db60edc530834f12fa0992083c4630b623adc325861d052a25f44d140db8b8204dc70385f880f318d43308ce8807f01e45968b1d166a00fc595854910e101e602c800900f2036c0838b251652118c2d7861d052a267442e864102662c8a083c10702ef0e4c2be84ff1bea0e4c2be8b51020a2cea083c4ff026a041c5a88b4d0b5e118c30e8e751bda0e7c2f286ac820f06c40834135884625ec7918b4881b7002406bc0150c6a198437e869503aa1bc4394805680f301640048b21168e2b7427f80791686118c6f68df50afa0e4c5a086c50b623ce464440818fd62cda03cc1d506222c14530405995662aec5578aad0846207c7f2400980b200245878b0d09fe3f5439d8cf30a8e23041c58e9d13ed002602c80d700122c7401f8fd50e76151c679838b0a46231408f89fa8013035c00480590102036c19b8b2700f21b6456b4079866e20e441e84631cea1eec325864f05321a9c579817702f215f42b18501163e1f0407d842706361c3403c40db81ae002402c8b2512a2282a06bc00900b202045908b43165a118c27f8b451096211c37d8ded1bea05dc0bc857d15e6192c0b5861705320a5c59b85b50f8215fc3e480fb084a035c3854081956e2acc5568aaf1572118c211813512f5016619c800900b22c74556883d164a2c9c41c8b211652118c0408ad71cea192c5938b211652182458e8b2508c6249445c84f3163e138c6ec40818c12118c0d187bb1cea107c2138299052e192c327808101b637b42b386ab0afa286c1d140db82ee05e4385408189ca0c6c34540598012016404080db16662d3c5a981b18b5e118c27f84230a3a3d046f687bb0d9a3ce206dc00900b2020421180db166a068c59840db80120164040842301b608ac2318135826a39d206dc4231e82036c5a841358cfe123a040cb43168e2d14596846309fe37b40b7817512762cdc2a4871b0f92079403e81b080b32adc5598ab9157618244bd4009801201640408b0d026a2c3c27f8344810301640048135043e08bc1318ad716422c8c593816f0722005436f82330102090c1d14263845e002410f816f064508be0048059026a08bc211827f045e108c5058058845f0bfc02c421f8012016409a821f155504d635e8aa30b8210bc0ee8d690d75016618c8058821f19bc2e08e5d0afa) (ReplayFast.packedGroup 6 0xe4c0b4817c815b006c37e8009013f14342c7828480771b0c68d401b8076006c06a80fb164202b404f899d12062afc4fc40ad81f6035400d803b001202b459286fb0d7a37bc4ce8295026e2b5a07dc01b0db2035401d801b0df61af46f780fb168a2cf44d4873b022e233c1c68abf1409045e1c0838b140903ee00d86fb01aa00ec00480fb022e1cec35e8def132e0e2c55f89e2822f002400d80d50e761bec35e8def022e0edc15041179b2626841ef81f1072a224207dc6fb0d7a37bc4d1858f015a2d0c14a816a81ab006c39d801b0722006c00480d50b1e14345718b3d0536083c4f040d58012163c00d80d515ae038658f89e119e607c446140d5803621f401d801b01aa2b041db811715aa20b456d842301f61c0c38d851d0a461f0407081c30d56146425e8a310741045e004803b0036035456083b71b26045c4cd80090a1a00ec00d811715e6192c37d86bd0ae61b9c230863b1cea2c5a08bcac1076e108c28e84fd0d563d5a06ac01b15ba2cdc4f08cf303e2232200dc03b0012006c06a813f0326163c08b81d503c5045e3588cd90ae6249408b8b508327064c57241e393561434056857316a2118414a87ba8327064c53441df9a5a31347f54193832605bc827413f827e2c9c4a581c19bce299a08bc64b022d04fe00d8609027e06c676a87f8827f418400d411788c239d206ac01b022e035459341178036045c5a9811f814a252c43841178012040c58d8235167e1f04230814c8207182409f403595aa2b9406d803515b502a608b8b4680372d1c00d8b20813f191c646403b80762ab455889d913b60e040d8403b9576292440f8de6806b108c6299036801300ec36c803b001200d40548b210c7e1af437e8e8b013d02a601d86bd001200d431f86fd1d1637bc081811f015213fc0e08abf002a13fc47089a513020d2c77e41c1802a238450089cd01ce0d3c7878a02823f2b744ff8a6106960ee40738264820700545598aaf13b6238427f8ab50b5a3314524403b802a002401a863f023e00ec0818aad1642267448f807b09e20d0c81a864b0cc21cb45924179903e2aea0bbc57d121e041a0a9c1331671050e2be81068077047c01a8009043e054c0bb803b163a2ab45908b29126a328c0a14177802a1bf4153891f040e01ea0a9c63f02a638820a1cf530afa243c1c98a6303be2d2208fc009006a18fc37e8103155a2c8408f899d157e3a2c4fc411f801200d40818aad15ae087c49a811f16522c7c58e8175057620dc0a18a5a823f2c740ba8b2917ae086c4228b22820f0e4c53141038076002401a863f0dfa3a2c0818b2d166a27ec4cf89451655040e00480350c7e1bf474581770076040c4458229157e0202081c1070c7e1bf47458103140e2afc4d5410389fe3f9420d890f0206119417341038c7e1bf474589fd1402211408141078c7e2d1c5eb8133168100ee0bb80350012016408f821f00762cd44fd8b2b0fb624da01dc1790c7e1bf4373803b02a6041c59f81c11281054e00a86610c7e1bf4357833500ae1bc40a381530d36078c5fe421f8dfa0cd40178f150446087c15c8f47060e1bca10fc0150dfa37bc19a8f150d5e18fc330805702a60a9434d89e90de105e627f8fe5083605e40e5c097013206dc2308bd2838f05d40c98a68820f13fc4aa85af020e1fe20dfc57d0726243c56f41bd8dfa09ea0c7c16f051e3c220bcc1791a2625046f186d50b9614720bcc4ff140e241c7a9857d121e0e4c5004177801200d45598abb155e2ac408f846513b5047e31f86fd1d1502a64fd8abf133d01d631c8b56806b00d436c80350df61af400480751642276404fc9f91bde0de44ce4075806a1bec00480751faa1cec2a3809f13b202a45998a05038e047c080ccf3119d02a64ec873b015204044fd83951291040635e86fb1faa151c39d8def0202278c0e3811f072a22da080cfe50b963b944b98d9307722732054c6bd0df637bc56e89a3031e298204fcaaf09fe0e2c1ca89db1d3a22ca03ac035001205e4080817701522cb45998ad913f6267c11e809f0fda192c598863900e902a60de8b45135202a450241bd89fe06f40df899713c602a611e80a8837f1bec4d98973037e235c4888890837f13fc37d86bd139a072c17d823d0fda11846928a6514c618e40df41bd95ba268c4ff82fb013e0d2c230864b01560edc132823f0e7d05de37d86bd1bdd0406080817716662b644cf8a5d031f0ee46c941778df608bc0bb8ae31352299c804822b169d05de0bb84ff031e05dc27f81bd0df60d3c47f892b013e0bec10f8ddf0c96118449e823f851e18e431741bd82ee0d3c37d8e8b0c7206f44cb821f15c106f61dc819302de364c37d89a71d8a08cc1b881b3071a06f464541778d7a1bec27f8485149e072c40b809f062e0bec745864b097e18e40558af314ca0edc2be82951e8219441f081771cb908be5a28add1366268a0c7c1751ea61f8c6b1417995722aa40bc89db031e047c0d8ccf31165063e7678a4882f304044d989928203093c6854035826a00d40048101031e2aec5a38179032229a40d889ab168e05e448d81908363005459a8abb167e3a7c468823f071e090c6b14179802a0e0c0bc807313560edc534834f0dfe3a2c31c8e7b16a1063e00d860914ce18244a58de68037006c530417987063c4a080c035001205e40d8818f166a)) (q (ReplayFast.packedGroup 6 0xf6043819706b6310201ac9410037418449f401988820164669823520c20292005c3cd20ae017c1a98383015e25d4690832b0015003600d85471faa006456b8b21001a00245948b1f10ba2c8c36d8133076e18d43208e53004a24d200dc01915ae2c7c00d800d0dfa154467988c2805f16943f18e52803700645ef8b288033006c00c802f13c633cc52788d7116d00be4ec801b80322b942b48de7149d006600d887d003200bc00d800d0dfa002401a858f02c214344ea403580121af437e80fd006a1bf448889e103da018a01ac9fd16562e3c6ce4019805e006c35e800d001200f402580e7006a163c2868ac1003215ec0ca86bb123e1bf44888fd510a23602025cb37162627fc49d81ed0136218c4d1403d80121bb401e80358dfa00d201ec0090dda1bf459b89ff165a24444f2402f93b2006e0068009003600f4445804b167e00bc05c8941059220dc76e89591ca5005600a8218837b005441341b1802a1a4a0d3c01504d5064e00a8214830f00540e9417d802a07820b5c015115101ce00a8072816b005405a40c9802a0322003c015000d01ee00a807a82d300544f3400f802a003a0afc01518a1054e00a8cac829f00547bd4147802a29c209fc01511c5047e00a8802821f005467d4107802a22b2082c0150cd5040e00a888881f7005441040f9802a1caa070c015086d037e00a85b681ab00540f940cf802a324a063c0150471026600a832e81030054067402d802a00b2017c04b0102002411a802f09de2502017cb3f16361bb459a84ff03922d44017822912361fe2025c0810a92297c48d80d50c8207d201ec01b001a002401e8b3f140e012c05c8941059207b4441883709b605bc76780de8097002411a85231fca0b243768b34807b006c004800d007a247c37e804b0132038405cc0150c7e00f448f86fd01fa1bb435986af0106033c278808d1cca12ac2058483088e015c0a383ab1011026600a8b3713fe1f6c3f3893b119203f424c86b30372020c063404b801203e407086ed0096379c52c80b914b9012e025809881f32cdc58989ff0fb624ec3768b2d0173379c5eb81430209006e00d80b881ab0d9c0a940b98172003437e86c3001203f406a8b3f128207b426e40d58012003436186fd017203f406a80e19bce243c083857d14be326c48b40b98172006e00d82a68173003405c80d5037a03844d58b3f163608d44a082cf12d23bbc7f28c9b08c205bc27e8cb9166903864878de7020e15f42c780fb1fca297206acb47166e24ec0f68439072620345a040b9802a002400680b9004a198431a824081730054006800906a6020c48f83290c8200f4067808b11cd00be37e8661055600fc378400d801a2b5c070813480372364004400d801a006c017892b0172278c0918ecf149d02e605c88b713b2278c46b8a4e805f006c56e800d001233cc56d86bd0df603f456a8423116e152c4ec8fd913c5006e017801b001a33cc06a40df835a01f42d285230a3e36742be841b09fa12a452e847508de11c421f40d580c6035444f81231d9e229a06ac1e90236069c0b780d50702152c7598e6711aa27ec2be84fd0ae903564fe8ecf14bd018e48389390702223200dc02f001a002400d8b45127e2cf410780630172233a031c11b0a96018c2a5811b06a61bec35e88370b4a23540b7857d09fa0ed457986bb029e07da031c0a50a45006e00680b9001a0024031801b01aa231c493889081ab07a408d9013034e26840b788971ca5018e017800d001205c400d901311fd0166091811b113d00be031800d0d7a002437d80fd005e1bb401ac911006a2c444fb8381118100d601a80d50702016206ac33713f502667f28b2a80c70034504800880b30cdc4624035866e2caa017c6bd00121bec07e8b45166e2c4c01789ff07022444464402f89c6396452888c880370d4c031400d80b2006c02c802f001a002404c8b5312822cfc01a82a701aa222c1648ecf14d103565a981ed202603544d54035928207b444185a50afa00d40508a070592037c6ce816f0167413c59a40a183da0d4c80989ab0c8e21ac155828f12022d4201ac64b0d0602ca017c00d005e00d4006802f001202845a98b1b046a250459f84e3110634cc15389ab01aa13bc44540d586a60e2469040a18206047a017c08101f1003602c800d00372b8c0508ae4801b0164004810f001a02645a98b3f00360a9c46c888b05ae08a4010ca6919ea08cc01787e91a59006e00486ed166a13fc06a8a070036008204cc0590132252c30481b08133016483081c080430094361835300420e6c04c8f8d0399043e00486ed00b204fc5a98b1b046a2cfc59a84e31a1a1f0410b8b4d08c601f45a889dd021d04fe004813f0a92252c025860902d2057c4454169802e08cc6d4413f80121bb483080a5167a29b45994137859a25e207ccb4515ba2cdc49d8b631625035628e841b03be02b616b89aa80370d4c745801b13560c5c809836f03ca08cc11b401b812e008415589290ada0b3413740098012006c06a8015015a006c09b800901f201ec09dc205011a06e209bc01b0012035400a80ad0036002408b850d0b1e247c0a68393077e061c53882d11e7a0814828813b02ba1a1a08bc0150dfa198431a8d1b0d5e03e402b89250c5622b42b78205036502b600d8009015a035207dc4230096326c49940d58b1e) (ReplayFast.packedGroup 6 0x2bd459b402f801200bc56e855315c627ac572402f801200c40248035000215642a38039005e016c46381e907be0edc80980ab15822684325876516762404147856d14be3b4c4fe4039801200d40008559007100d60048555006a0124018854700d207045a940698732418442c885511a22cfc0f488831cce1c6c72981ef07ca138434181cf16360bb40508735140e1e4476983c8806b151c01a404981062cdc000893b168a151c02481ed11061a141f2402f841e00bc59e405b83da1f7a01cc547127205c43ef4035800200d449d40318012154c0008547007202a40768de7006100e60008547007100860108a6680731b54018cae5167e250400dce53001f2aec57283b914d1003633786f880030024671800f001a006c007800d00121b0437f80fd001e003400486c10dfe1b9c0008649006206e437f820503fe251c15e80338b2e0202018c3cd0dfe00c40ec80eb036606140a786730de500c61028ea71fed0006006800f00020cc40ec4001801e002436086ff0dce0034043863b079a0f640ce8517040a07fc27989470dda14c41f680b500d2165c299847f037a020416e88e5050600140198001185e316c6148c57189e00e406c40018eb600c402d871f0002332c663878702a900ce65b8c811a0a340467c8c3500660362043c3cd05b20b540ec81af07650036007800d1c9a0034041c553001101a637f83eb02f9016e07f803300d20504094400d8012003c00686c10dfe1b9c31c805b0a52129424d81b70372053410281ff111e35a435d8e4100ee020408388e480ef165c03b405b8d821bfc37385070a1601ec252852b201a080c02d81b280f7056c0db400d801e002436086ff0dce003432486ff0d821b9c2828529148a20fc025805f829a187c0b3405b908210bc37a404b90822a6c0cd400d801e002436086ff0dce18ec02080091fee00340db81b9147e223a006c00d00121b04048804a801b003c00486c10dfe1b9c31d800d008305340b384d309010036004800f0dfe01040db81b903a2223c6b4800d1e350106004800f0d821bfc37382db17e9003e004882f001d008602d88a6801f002472a802100820024007823b015241844688b3f11d626aa007c00f00832b7457288b701b6219456d400f801e00865a988cf167a153c0e0400f801e017c0048041047641840104041801208ec02f90610081017e5a388c9166e2bd40f886d507ca1a142d4400f801e01ec02f8a07113e064443289fc80f727fc02fc3531941003e007882f0011016e52f887714b1012e51e8444801f0024007805b00be3954025407180323b92025c23b0095018e30488cf0a9e2cf2025c0db0afa012c30488cf167a07c421c8b3c80bf002472a8b3715ba23240f88b37168e2bd421c405b801239540048505001e002429385470afa408c572804b967e284446840498daa2d1a021ca07084226aa020cae516a6234458d8877167d003e00780279caa002200cc027140d003e0048505001e0e5c00486c10a4e14a451e804100b61adc004852900b2010c025804900320f5c187830b0bf5012637c85f70091016e00486c10a5228f41cb80590086012c058804985160a1c02480f11f25012e5ae845f0df2033406583d680830e5c113804f04be00b422286471a5a025c0218e0f036e067c0c1804104220ccc146404380b21512007c009030e0024021805b0a52234c1aa835700be014412a8169001e012c62480bd013a07f202fc0090086052402dc6c1030e14a437c80590a8a04bc7d487390bee01c4026804f009220240dc828909ae03d433c81b080b321445154043801200641eb8043017e0334187830b0602001427c8187035617ec29488d306de0db42d5841b177e08cc2e88b4515ba2cdc46481f102fd010e0048e550085012e00780fb19b631240cd4043801200641eb80bf1916084444a81b90a5204b420d8c4910823c6c11985d3168e2cdc43288c8804f08f44d5401983b6327a006c6c11bde096c12588a100290026004800d0032006e1c8816a8033002400683cd0086287400c8009001a010c013801a8087006409a401b926a230c52d800b1da627e200cc009001a0f3437f8019004e247c02b894707da2ba400d80990b1e0fe407b83cd0dfe032402186e518fe2d6c0cb835b03f1009e19f83cd0dfe2fbc00dc91f00f50066004800d0032012c1534019801200340258019001200341e686ff0ab6016c4a383ed1536163c013801b11a225040c08a0680370024006855b0032016c4a383cd07da1bfc54d858f004e017c00d88330c12016475c8b3c80370024006801900b6156c4a383cd07da1bfc54d858f004e017c00d805919c1017e59b90431d71009e1e686c306a6017c82b8913032e021c5ad8543004e00a435d87650e72171a02dc3cd0dfe03f435983af0106251c379813b03790066004800d0032012e1c780b48033016c004800d079a156c4a383ed0afa163c025803500320f3437f86c300be415c74580bb16b5002e1e68383001602bc4ba8971067a082a02dc009001a0f340bd805a8097012c5a3405b801200341e686ff0ab6251c1f68a9b0b2e0f3437f806307f22fbc02d808111ca0012031c33d029d016e1e686ff073208140be81bd01020ecc1868851035e360c6588dcd1a0e36c46cd837500b5012e5898b2d09fe158c369846108c61b145a183091681))) (q (q (ReplayFast.packedGroup 6 0x190c03b8b0d133a296c3638b1f05821b4c699806b004d01de20d899d161a1b2c58f82c10da634cc24a8027054e01f44af406980d2000412b806900022db4365841b06e221c41c482a680e3095c110406b8d961fe445585690e620094804817880d30004365806900d601cc03b888a80d71524365888b00e208cc5b6841b171e12ba034c41d00d20004012802f0b721afc5b68ff50836190c4db8e35010501a6000841d00d608cc034408386ba369c35d4077901e2db47fa8643107e05bc39886cb11560094414817880e71b2c3fc407197b233d448b406b9bce245c09182910fc901a65b68063883621c2030c13f0001016e4c680650ce611ea024c58f1e7900fe321803e8087095c01b404184b20924016403f8bbe10d4063403b91da152446f4035846218ba018c18b022100be1198de2804f246449a400794be153c003400b86761434004c55b10a21502003ce55114d001637e86610c6a001402b40018002002451a80010dfa00240138007005e0f344f68b1b008626ac035894100fe015c63f816f0016281c4e78a1d11a1002e01780270002002c004402f800e010c4d58abb168e000437e80090d8228ec68d8b1b16a229a414a834f074a05bc75680b2800f009c0038001079a1b6c01880350076217402d802e807700040138009000e002e37e8041001500d600080270012001c37e8041079a2cdc49d803513fe28740504035801209a45308df9119100c601a8026805f2174531400b84d2002a003c0070062009c0008009005e067401a803b007e01241a78071123627ec2838061140616bc14a861d074a118407940618dfa0592024ca5d139a26042838420807f2abc0318a488077009c0188007005e067400086fd001209a451d803b0d8e058c5958df7118900d60008151001100be0008027000e00c437e8009005e018401a8069007e01246fc80711236079c44f4071933e018e2838570806b1bf40308a5d122e27344c081170a0e184c532402f804e0004004826900c600bc01a8de680c70004004802f122d016e500891b134901261a78048807f23fc48d8906800f002400086fd0062001c021803f023a0022024c9a1106227f201fc6c11302346c51d8a651d5a296201dca5f114e153c0f581770b49001e01880270002292401d803f13b6246c0248993071e001a01fcab10d8e009c00482691bee22ca01dc03100021bf400480611326246c01789da80632acc01889ff0086268c1a580010dfa002436086e71a3618fc5a18b13052a3c24132816f076e1b6c5a086c5191216c423084630d5a2a5c5964031804e00241348a610d8e00c43694027804e2d1c00080090076281c48e80ac807700ec013803f0106234201dc027168e0004004803b140e2aec48e80708077009c00080090dfa2aec030803b135629a40078e8d16a1009e01380090a0a15c4527404180c201aa013c02700e601040008009123a018c42e805b00ee394c1db86db134a246c5314077944e2682031c00900021bf448e806b120e23fc48d891680b727f402d8a008083009c039803f0012393c00088c700c60102039c027007e000437e8009108e212c4648b37010627fc02189a300d624ec0f68e5307ca0edc17683150db6015c02a811516822d0c32586f50b62186430b857d0b1e0afc14985a7165a06a40d684b308ce05cc090870a80d71b04061406993b6127c4c9405b9e0e394a013c02700b600fc0008009116601a448e889080d3227c1748ee480b7009c02d8001007e22dc46488c700c7394c42e83b70db6232a02dc03f004e0102021c0010dfa0184004404180020024017888c807f0004004803f0082010c5728b3f00b601a4503405b83d21b041a98505123a0f7c1db8c4100a9010601f804315ca067400086fd0012010455d81c71669010e021803f0002016c56d81eb0a9e06fc2d2405b80021bf4021803f03d20f7c1db885d0db61bd40848b38808704f401880a8808328ec0b1403f807e0104004823b0012000437e80610086379c4d5891b140d010e6f38b468083002400086fd00c204f402080310a0a00e402140418012000453086fd00c2141403180410842281c487805a80c7265c21089e280b71bf40308041084227f40f881430b4901062a889a0807f04f40008009005e250401a8de7122d00be37e86c1007609ec37380250c7e01042828529147e0066025883e800b01ac01f4001801200bc1168005005e1bfc004806304d200045a98a0514ce0d2448d836113520e3c1198be506620a1c1db826080030024017806304d20014000805b128229a4503834906c21bfc00c838f17ca081c1db83cd020e2aec6b1816f02ea09b459a405b8012016c0024063800a01cc5a98a670d8e1b4c03186d080e70014004807700e6016c4688a071da629a202dc60900b501ce03b80a501322aec0178a6901560edc1c18073005d02ae6b1816f02ea02ca052c0050c12418436886c70072229a04cc02f0002002a03cc8930de501de002800112822f3401a86d4800b02645a3802f0dfe01e4002838f00ee081c0d34099800224ec5a3809913fe028646480310ec102660178a610012026413488c8813337e459b40879daa2732017c02f19c60022041ce4f001101a608c8e5b06c6256441b405b8a0a042a024c9db149206ec76740398a9e297a01ac941111a153c49c4031968e) (ReplayFast.packedGroup 6 0x170c07f406b81d61b52030c16d1f190166330898c80ab163c4a34053879a1bfc31b85bb12ea40441fc40518556014a026c5110161011e042804d008d010e0ae8544806f417c00340338b8201d42e086bb0296087418f40318cde2632015cd191f5218ba006c14b001a19bc07240198cea19cc04040178daa01dc368400b8272001a004c1311b65001600489d9000a01440004005800a33940004005802e163c00580170b1e14340028cef18920064074824f0a8a03c422e80550901006600b858f0a1a00140798cef19da3124074840b0a8a117400c80310186012c2404019800a005c2c7850d19de03a42a2845d19da106c07983931892413c09a86c3003208cc123825704aa0da40c985ab00650066078836f0266120200bc01701ea03cc09a8005018e00ac01b8001000a03cc03880188057001401080f3000a04d4021823304ae04b41b481590b56032c20d85d1005500ce2e880328087010c000403180620dba019c9c70066044202ac0050c7619bc45d831907861c5423b84790111012e03680d28093143435d40058002001412b864301c20dba022cf8d095900ce0198b02806f0a9c05b8931117e2be446d8afc800b00040028ce480672b341dc8a9e80572c0c54f8bb5159a40244e3401f8c6218ac33a8db2803b016c2058064800b001400bc24f01b20002002c005001303d400b400580920e241c58009006e01241c4838b0d86007437e8005023a007c1b4802b01aa143c2ad80f680571444721401f87121b0c00e8005006e1bf408e8061071604d402480f306de1ae41aa835700e601ec022828906220cb41a0803300aa15041db854707ba2c0c5768af912c62bf200ec38b026a012401b80f30712007c04f804b0466007408280bd03e200ac4e2827d158d012e03581f1175204245d7401d81e604d41c58049006e007c04f81e500c20dbc35b835700b2011402586e3003a0bbc6d0404b809606ca04fc3df0286084a00fc01f161501ae47e80fd11ed01661ab807a806f01840798257003300dc1b786b706ae1764371809f00310126030838901e6032c035883f00b2012205bc0c101f501860008061026a0e2c12b905f01e60e24082806b016e03044b782131ca62eba05bc93115f2046c06f402b949a2a7c4c88a8d1d5a2a9200ec36f0d6e005c371862d003a00aa039c271016e01ca08ec6c3027a04741ab8e42823b340c08e4105916a226c45888bf201223ea06fc1051331030606f8d9301820f7a06fc1430256037a00fc01f1605050e1ef9013132a0ee44c8410592622bb40828f50803f2c1c57682f115f1007600f801d0cea19cc158847b0c610506316862f0b8611ea09ec5110a72047677d86f481bf22d41dc88b08183047444d4089811209e406040898cde22ec1b780df0d7202240a28595001a03942ba413b97e21b4a09ac00104ae028e82f803880db170433780a3029618b40368c42816b2a743038a9880ef1b143638076813b412c05a4049809228fc03d804d013904ce0ca800c800b1bf433082eb000a1bc2097c0d70071045e3378116825b09d4069412b83e207a44ad4105917e04144984129851e32ba090cb511636118c59a411d83d2241208bc5c110fe35ba088cbb71b262c0a074c8510a6640e205ec1111579027604e807a80570d5c03d802b01d2027604e80bd033504560c6851308f215e2088caed14ea26c48048b6681d73b54075410b96de2e32082c1eb03d22c0207cc2d3116d00ae1a980f90056041201ac45f1f523464066803482131b7c5d341058d6e03e407fc4730e0d03f636f88f481f725bc5c68b9f11fa07145d740f78b66150a07ac257000103ce333800081e3156c061836e81db2d4c58d84e3167d02ee46788c109c6231a05cc63b17b901a603482e4813f1bb404f4073861a1bca01cc0bb007201cc05c40399caa00e2075c7ff14f5039e2868280816702cc7f240e18d6e0d5c1aa85dd086a10f401640398176229c05c80bb0071036e2ad83508067166401940d98c8a1ea2065c1870a51017e371805e80a7014c31640858c760212004c50d0b1e002482740c985ca0b8c19282b8818f1bf433280a50db604ac1eb85ff026602fc44c863f189500c601880d481871ae4219843b01f102ee0038ed48173001c36a40b5959e181456540b38836072a058c4430d7502b6056860712b902be6b189de815b259c302896081572a743028aa081532a043048a7a814b166437840a18d8e1b1454c40558dfa2a6c08280548133254c5b88a8f10ea28a203bca910a9229f201dcaf10075018631e82570f51001e0308083000e047403b4061800e020c013800700ee1b1c03086d2810730dc000407f9bce01de531860714cd01864a585490c0e2ce2013cb230c0e2c9a003c007004323a4000400780c201fc013800100ee141472a8571149e001c010407f8002199c041807f004e0184000807714ce29644e6898114ca009452f800714921c6c38182951e1207942be816f207206d452e807d08c61f2203fc07f01070474013407f804e0184000807714ca2604533891714b2297c03f84e30f9234cc231841b19da297201ec1dd007901de2dc8ac280d7095c021c0e10085014612b805080d31d4c1444027800223a40008069004e095c52d86c70d96014415386d2804f01a452d89f9101e01a452d80610d8e00045b68ff50836)) (q (ReplayFast.packedGroup 6 0x2aec3088025007e191400b800d157618440128009128d005e308800d15762cd40908ac9024a13fc594400d8106011c0798a07001a26ac000801716a200664148ee502de08cc0338b4d1fea2db4321883e802f03cc5038001002b004c534400d81e6281c04183311dca00341198b51012e02e47d08b1b01da01f404882a920be125420d8015046900360418047000223a4071800b82522d32004c58d0b22002c0048940801706340638273010100260798a0714d23b4c43a806905862ca2001c0390006002c004800501ae003403b8098801b1b2c006802b015a1f6c03c400d80ee01d2005c00b0c6e16ec35f8009000a00340388253003e018402085470c6e16ec35f803500990036004813b00c604e2005c8f90b7618dc35f800b00ca034c4f981528017000c00282ab0b7618dc35f86cb20be034c2eb8153081200a421a89f3081a143c7ad8491075a036c37386e90a7e40142a3804302ae068401789068013000435f85b9007219bc0188491208e104400482af001a054a004c0390042001c02540038012000c01c80711c66000435f85bb04b2005c00c801d08120d34005401d807204e400040198072000c03880091c66000435f85bb04b2054a00bc115019e064a004c0090002003612c80a28013000c0c2818900ee04bc01c8005059a01c4119800900f619bc00c808d005a1afc05a400980e200e40018189031a002402081390d7e10341d6801c801704bc05b8047002e181c005802701d22ce2004c077025e000c0068039000a027c12f805306b200cc05080090da500b631c818900da0abc1d680450059003601c82ab0c7600ec171820906660944006403b81160244006c0cb0312061406a400380ee000c01e8049001a1b4c03b803d0075003601c80a1001a413a024c58f000500f600180c5007218dc2dd80a3003e11e4020858f077d000e00180c5000604bc03b8039007a014c36986c7014202a454380b3063100f603b803b8d960802004c6cb0011000e365812f007201dc0018053007602843698009807a28943038ba4800700242a380390b761afc00280030272417c01d8a3d1b6626343398e03009a0102004c039025e1b5401d807e800700e400280bf019a19d4024804f00aa1afc2dd898d09220ab40048093010a144435d810d036e000c09c4055800e001401c86750092013c365812f00ee014c01d80a1013601e404e86d300de15240d2827d137d014e03b806a809f033431d820d054a1bdc0a08f151fd6068c027904c8093033405f812f09f100f63658549019100be0178070805701dc122400780021bfc0778006801300140784007800202240008005014600240038233017a021a004c02b0002028c01e80090d7e001431b85bb003e018402d403d80021bfc1e689470de600f401282bd00a60814055403d80021bfc1e686f3128e1afc015803d00ba31fa022c40d008900ee08b83188057163c37f804900aa081c02f80770056012437f82b3014230b401d86d280ab03740a3404980aa00ac03b86ff000a012402c816f0dea0edc05280af13a502960038ed51e02292a02cc6ff0aea24942bb851309a61bd423e8e3b020d012628680550aea049c003902301cd00ae37f805502ce053404480a30d7e001403084d308fa3d740fd86370cde012401580b11309015e2dd8fdf056a25fc4a7866100b216ec37e86bf00ae0294509830707ae10f4157815281cb138c5b9905f0c9608cc072403396b21b9401940b781ea000405b8b35006e297207ac00513f502de41786fb163a03d448888c5016e2caa07ac6d915b103c6030847a81bf2db45a640d19e3223a45a640cb99be0aac1ad83b307aa0352064c079002d02ee0648a68816b0284037c6d1013633d403740ab83ae034204dc0ab0c1202d203cc10b16ea2dda036c18900da3dc41668639021e1bac3164069914e001444f8069119a004c000407387ba3b9418882330f860b7a034c0df0c22000407888b700d2011c08f813f0136231c32588cb112216c474788b3004a032c4f040698002037c034864b0c9a20ac4654069914e001444f880f01be000437d806900f22244474824d00e501a6034889100f3037c00086fb197e03c445b867d01762dca034c0f501e222dc33e80df0df6000430888e90c8a01a419287e100f103d606f80010df603c445b86bd062e3f6c44840f18db2037e30888d1000e001444f800101be02f2075c5bb158503a620d8a6c8087010c2ad403d807a0662072c98d051e376a01bc6c719ea08cc01b40e195ca0c5c4d540df8466028a01bc0370da1036637d80ee81ab006409b40d390da1762063c2a307960eca059c4ff0165025e04b80c70345034626c8080819703e444640c99d9e281a063c18f036d031612980a2807f112c06280970c8a094c126803f12520322062c4350b7a28b2061c28f076e21a2060c005140d029e05380c080a31b2c02840898d7e1bfc13340518112222a023c001008e00145028b5300a2028a053c43d014e3472060c64302be031408140bd9bc21b42028c2330225011e05e8100802319142dd80950556029c0288011008d02f65338005140a235c4178b26816f152c2a840b1844a034204fc223000a097a01fc24d005a097401f40898b7e153c4fe408588e600b203dd02d1ade0abc01640778b92000203ac96d142901c6051800080db) (q (ReplayFast.packedGroup 4 0x15c0038009008e002c52f8003001a26040728ceb14b1003606280088017001c0048047000a002c0518253001a004c4b9400d8012001401b89fd01ca27da005c009000a03ac363800b0da5001e0048005000d002e01b888a800f001c36386d3000e00dc0284007800e293a004c0c10002002457280110c8a002c55d800f00e5002e041804700162504008800d012a2d4400a812101a1005600586ed12810046041804700122b944d5808f13560024041804701c20044119800b1282417c5a8801500322aea00ac0090106011c4d5800d01c20044119905f16a2002c4a08b1b1f9a06e4090807d09263c6420d80de8023020c023800915ca3b946c982c501862aea006c083008e002c4a0800915ca003455d8001007e26ac0708d9320260edc0f281b903663f3403e8189187a0b2c14782330046029a006c0010c8600344338ee4801b2d340088b511dca08cc006401180162504000803f1356020c0338046801b417c000400b80160e640048ae500362cfa005cabb14d2020c004804715ca002c4d58927167d002e0008349167e19140048ae50106011c0f6836104660f94008831116a223a400582de801300244a080f3140e0034594812301e602ea006c009128203cc5038a691d9e046472a8068801300040798a07001200545a84009801a) (ReplayFast.packedGroup 2 0x441780028003000c37d80050002273452d8fd51222151c1af806880030024005800700061bec67980691faa151c00088d70aa22c7a000c003000233cc0348bdb008e00144b983170b0227f2003c0050006278c56b88d7000d002e00180d90001002636c8002800f33cc0344003800600e400440038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33581 : (runProg 6 (evenMask 217) (s33581,get4 s33581 0) p33581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h64 h69 h74 h84 h91 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,(R (R Z5358 u36 36) u100 100),Z795,Z795⟩,⟨(R u1 Z1666 1),(R Z6526 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2665 u123 123)⟩,⟨⟨Z268,Z4679,Z268,Z268⟩,⟨(R u84 Z1008 84),(R Z5470 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1922 u69 69),(R Z6915 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2885⟩,⟨⟨(R u1 Z392 1),Z4926,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R Z5636 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z7281 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3301 126)⟩,⟨⟨Z625,(R (R (R Z5210 u36 36) u91 91) u100 100),Z625,Z625⟩,⟨(R Z1367 u155 155),Z5777,(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨Z2405,Z7622,Z2405,Z2405⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4342 u91 91) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5391,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z6702 u116 116),Z1720,Z1720⟩,Z2749⟩,⟨⟨(R Z298 u69 69),Z4788,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1049,(R Z5500 u91 91),Z1049,Z1049⟩,⟨Z1963,Z6987,Z1963,Z1963⟩,(R u57 Z2939 57)⟩,⟨⟨Z457,(R Z4964 u91 91),Z457,Z457⟩,⟨(R Z1207 u20 20),(R (R Z5666 u36 36) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7383,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨Z654,(R (R (R Z5251 u36 36) u100 100) u112 112),Z654,Z654⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5838 u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2472,Z7706,Z2472,Z2472⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4485 u36 36) u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5412,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1759 u100 100),Z6823,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4838 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z5547,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z7089 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z548,(R (R Z5000 u36 36) u100 100),Z548,Z548⟩,⟨(R u84 Z1227 84),(R (R Z5693 u36 36) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u107 Z2238 107) u123 123),Z7468,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3422⟩,⟨⟨(R u7 Z713 7),(R Z5294 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z6022 u116 116),Z1565,Z1565⟩,⟨(R u121 Z2544 121),(R Z7758 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩⟩,⟨⟨⟨Z141,Z4545,Z141,Z141⟩,⟨Z917,(R (R (R Z5448 u36 36) u91 91) u100 100),Z917,Z917⟩,⟨Z1871,(R Z6886 u74 74),Z1871,Z1871⟩,(R u127 Z2853 127)⟩,⟨⟨(R u7 Z342 7),Z4864,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5594 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,(R (R Z7168 u74 74) u116 116),Z2038,Z2038⟩,(R u126 Z3200 126)⟩,⟨⟨Z590,Z5044,Z590,Z590⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5736 u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,Z7540,Z2313,Z2313⟩,Z3473⟩,⟨⟨(R u71 Z749 71),Z5336,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6226 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2613,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4282,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z805,Z5365,Z805,Z805⟩,⟨(R u65 Z1689 65),Z6578,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2677⟩,⟨⟨Z285,Z4687,Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5484 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,Z6925,Z1928,Z1928⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z4941,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5648,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z7297 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨Z631,(R Z5216 u91 91),Z631,Z631⟩,⟨(R u84 Z1434 84),Z5783,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7654,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4383,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5397 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z6729 u116 116),Z1732,Z1732⟩,Z2764⟩,⟨⟨(R u7 Z306 7),(R Z4802 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,(R (R Z5509 u36 36) u100 100),Z1056,Z1056⟩,⟨(R Z1972 u110 110),Z7016,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z462,Z4975,Z462,Z462⟩,⟨Z1212,(R (R Z5670 u36 36) u100 100),Z1212,Z1212⟩,⟨(R (R Z2187 u74 74) u110 110),Z7399,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3378⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5255 u36 36) u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z5845 u112 112),Z1485,Z1485⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7719,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4490 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5419 u36 36) u91 91) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,Z6850,Z1763,Z1763⟩,Z2821⟩,⟨⟨(R u71 Z330 71),(R (R Z4843 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5572,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),(R Z7122 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z555,Z5016,Z555,Z555⟩,⟨(R u57 Z1239 57),(R (R Z5698 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z7476,Z2254,Z2254⟩,Z3428⟩,⟨⟨(R u7 Z720 7),Z5308,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),Z6074,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2560,Z7784,Z2560,Z2560⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4574,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R (R Z5452 u36 36) u91 91) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R Z6890 u74 74),Z1894,Z1894⟩,Z2858⟩,⟨⟨(R u71 Z362 71),Z4879,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z5603,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),Z7221,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z595 u74 74),Z5049,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1316,(R Z5761 u112 112),Z1316,Z1316⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7556,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨Z770,Z5344,Z770,Z770⟩,⟨Z1638,Z6322,Z1638,Z1638⟩,Z2620,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u112 112),Z5371,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u65 Z1698 65),Z6630,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719⟩,⟨⟨Z290,(R (R Z4772 u36 36) u100 100),Z290,Z290⟩,⟨Z1025,(R (R Z5489 u91 91) u112 112),Z1025,Z1025⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6940,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2913⟩,⟨⟨(R Z436 u74 74),Z4948,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1182,(R (R (R Z5656 u36 36) u100 100) u112 112),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7326,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3323⟩,⟨⟨Z641,(R Z5220 u91 91),Z641,Z641⟩,⟨(R u84 Z1438 84),(R Z5819 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2440 107),Z7673,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5401 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1738 u36 36),(R Z6754 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z312 7),(R Z4811 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1070 u69 69),(R (R (R Z5525 u36 36) u100 100) u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1977,(R Z7032 u116 116),Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z515 u43 43),Z4989,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1219 84),(R (R Z5683 u36 36) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2220 107),Z7428,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3385⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5266,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5853,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z7728 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4498 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z5432 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6869,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2829⟩,⟨⟨Z334,(R (R Z4847 u36 36) u100 100),Z334,Z334⟩,⟨Z1108,Z5582,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z7139 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z564,Z5032,Z564,Z564⟩,⟨(R u57 Z1250 57),(R (R Z5703 u36 36) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z7484 u116 116),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3445⟩,⟨⟨(R u71 Z733 71),(R (R Z5320 u91 91) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1589 127),Z6098,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7806 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4642,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u91 91),(R Z5459 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,(R Z6894 u74 74),Z1902,Z1902⟩,Z2863⟩,⟨⟨(R u71 Z366 71),(R Z4886 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5611,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,(R Z7253 u28 28),Z2072,Z2072⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z602,(R Z5193 u91 91),Z602,Z602⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5768 u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2339,Z7599,Z2339,Z2339⟩,Z3505⟩,⟨⟨Z777,Z5348,Z777,Z777⟩,⟨Z1649,Z6338,Z1649,Z1649⟩,Z2651,(R (R Z4205 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4322 u36 36) u91 91) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5378,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z6666 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z294 u69 69),(R Z4777 u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1041,(R Z5494 u91 91),Z1041,Z1041⟩,⟨Z1954,(R Z6972 u28 28),Z1954,Z1954⟩,(R Z2927 u116 116)⟩,⟨⟨Z452,(R Z4955 u91 91),Z452,Z452⟩,⟨Z1198,(R (R Z5660 u36 36) u100 100),Z1198,Z1198⟩,⟨Z2145,(R Z7356 u28 28),Z2145,Z2145⟩,Z3352⟩,⟨⟨(R Z649 u69 69),Z5245,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1447,Z5825,Z1447,Z1447⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7677,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4473 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z5406,Z873,Z873⟩,⟨Z1755,Z6773,Z1755,Z1755⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z317 7),Z4827,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u69 69),(R (R Z5529 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1987 7),(R (R Z7058 u28 28) u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4995 u36 36) u100 100) u112 112),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1223,(R (R (R Z5688 u36 36) u100 100) u112 112),Z1223,Z1223⟩,⟨(R u107 Z2228 107),(R Z7447 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3412⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5275,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1554,Z5864,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z7754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4507 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z5443 u36 36) u91 91) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1791 u43 43),Z6873,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z338 7),Z4856,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R (R Z5590 u36 36) u100 100),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z7159 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z580,(R Z5039 u112 112),Z580,Z580⟩,⟨(R u121 Z1279 121),Z5715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2284,Z7509,Z2284,Z2284⟩,Z3469⟩,⟨⟨(R u71 Z742 71),(R Z5324 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R Z6134 u74 74),Z1606,Z1606⟩,⟨(R Z2608 u116 116),(R Z7835 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5466 u91 91) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,(R Z6898 u74 74),Z1914,Z1914⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z370 71),Z4898,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5615,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7276 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z618,(R Z5201 u112 112),Z618,Z618⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5772 u112 112),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7618,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z782,(R (R Z5353 u36 36) u100 100),Z782,Z782⟩,⟨(R Z1656 u94 94),Z6426,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2660 u116 116) u123 123),Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R (R Z5359 u36 36) u100 100),Z796,Z796⟩,⟨(R u1 Z1672 1),(R Z6546 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2667⟩,⟨⟨Z269,Z4683,Z269,Z269⟩,⟨(R u84 Z1010 84),(R Z5471 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1923 u69 69),Z6919,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2888⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5641,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z7282,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3303 126)⟩,⟨⟨Z626,(R Z5212 u91 91),Z626,Z626⟩,⟨(R u84 Z1431 84),Z5779,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2423 u43 43),(R Z7628 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4347 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5392,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z6713 u74 74),Z1729,Z1729⟩,Z2757⟩,⟨⟨(R u7 Z302 7),Z4793,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,(R Z5503 u91 91),Z1051,Z1051⟩,⟨Z1966,(R Z6995 u28 28),Z1966,Z1966⟩,(R u57 Z2940 57)⟩,⟨⟨Z459,(R (R Z4967 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1208 u20 20),(R (R Z5667 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7385,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨Z657,(R (R Z5252 u36 36) u100 100),Z657,Z657⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5839 u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7710 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4486 u36 36) u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5413,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1760 u100 100),Z6833,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5562,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7101 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z550,Z5008,Z550,Z550⟩,⟨Z1228,(R (R Z5694 u36 36) u100 100),Z1228,Z1228⟩,⟨(R (R u107 Z2239 107) u123 123),Z7470,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3424⟩,⟨⟨(R u7 Z714 7),(R Z5295 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z6030 u74 74),Z1574,Z1574⟩,⟨(R u121 Z2550 121),(R Z7774 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3799⟩⟩,⟨⟨⟨Z152,(R Z4562 u112 112),Z152,Z152⟩,⟨Z935,(R (R (R Z5449 u36 36) u91 91) u100 100),Z935,Z935⟩,⟨Z1879,(R Z6887 u74 74),Z1879,Z1879⟩,Z2854⟩,⟨⟨(R u7 Z343 7),Z4866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R Z5595 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z7182,Z2044,Z2044⟩,(R u126 Z3201 126)⟩,⟨⟨Z591,Z5045,Z591,Z591⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5739,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7552,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3488⟩,⟨⟨(R u71 Z751 71),(R (R Z5340 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z6234,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,Z2617,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4286 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u112 112),(R Z5366 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1692 65),(R Z6594 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z287,Z4711,Z287,Z287⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5485 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z4942,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5650,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7301,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨Z632,(R Z5217 u91 91),Z632,Z632⟩,⟨(R u84 Z1435 84),Z5784,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7661,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5398 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u36 36),(R (R Z6738 u28 28) u74 74),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z308 7),(R Z4803 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1058,(R (R Z5521 u36 36) u100 100),Z1058,Z1058⟩,⟨(R Z1974 u110 110),Z7022,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,(R (R Z4979 u36 36) u100 100),Z493,Z493⟩,⟨(R u84 Z1213 84),(R (R (R Z5680 u36 36) u100 100) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2188 u74 74) u110 110),Z7405,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3380⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5256 u36 36) u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z5847 u112 112),Z1487,Z1487⟩,⟨Z2507,Z7720,Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4491 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R Z5425 u91 91),Z895,Z895⟩,⟨(R Z1764 u100 100),Z6857,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2825⟩,⟨⟨(R u71 Z331 71),(R (R Z4844 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5574,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),(R (R Z7126 u74 74) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨Z557,Z5017,Z557,Z557⟩,⟨(R u57 Z1242 57),(R (R Z5699 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,(R Z7477 u116 116),Z2255,Z2255⟩,Z3430⟩,⟨⟨(R u7 Z722 7),(R Z5314 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z6078,Z1581,Z1581⟩,⟨Z2576,(R Z7785 u116 116),Z2576,Z2576⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4575,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R Z5454 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R (R Z6891 u28 28) u74 74),Z1895,Z1895⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z363 71),Z4880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z5605,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,Z7232,Z2054,Z2054⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z596 u74 74),Z5051,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R Z1336 u94 94),Z5762,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2332,Z7572,Z2332,Z2332⟩,Z3500⟩,⟨⟨Z771,(R Z5345 u112 112),Z771,Z771⟩,⟨Z1640,Z6326,Z1640,Z1640⟩,Z2622,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4299,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u112 112),(R Z5375 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u65 Z1700 65),Z6634,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2731⟩,⟨⟨Z291,Z4773,Z291,Z291⟩,⟨Z1030,(R (R Z5490 u91 91) u112 112),Z1030,Z1030⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6947,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2914⟩,⟨⟨Z443,Z4949,Z443,Z443⟩,⟨Z1184,(R (R Z5657 u36 36) u100 100),Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z7336,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨Z644,(R (R Z5223 u36 36) u100 100),Z644,Z644⟩,⟨Z1439,(R Z5820 u112 112),Z1439,Z1439⟩,⟨(R u127 Z2441 127),Z7674,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4446,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5403,Z864,Z864⟩,⟨Z1743,Z6758,Z1743,Z1743⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4814 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1072 u69 69),(R (R Z5526 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1981 7),(R (R Z7043 u28 28) u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z517 u43 43),(R (R Z4991 u36 36) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1220 84),(R (R Z5684 u36 36) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2222 107),Z7438,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3386⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5269,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5855,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),(R Z7735 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4502 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z5433 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1788 u36 36),Z6870,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2831⟩,⟨⟨(R u7 Z335 7),Z4851,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,Z5584,Z1109,Z1109⟩,⟨(R u71 Z2019 71),(R Z7148 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z577,(R Z5036 u112 112),Z577,Z577⟩,⟨(R u121 Z1268 121),(R (R Z5705 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2271 107),Z7495,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3446⟩,⟨⟨(R u71 Z736 71),(R Z5321 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),(R Z6110 u74 74),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7810 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4649 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),(R Z5460 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1903,(R Z6895 u74 74),Z1903,Z1903⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z367 71),Z4890,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5612,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7259,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z603,(R (R Z5196 u36 36) u100 100),Z603,Z603⟩,⟨Z1352,(R Z5769 u112 112),Z1352,Z1352⟩,⟨(R (R Z2342 u110 110) u125 125),Z7606,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z778,Z5349,Z778,Z778⟩,⟨Z1651,(R Z6342 u116 116),Z1651,Z1651⟩,Z2652,(R (R Z4206 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4323 u36 36) u91 91) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5379,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6678,Z1712,Z1712⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z295 u69 69),Z4782,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1044,(R Z5495 u91 91),Z1044,Z1044⟩,⟨Z1956,Z6975,Z1956,Z1956⟩,Z2928⟩,⟨⟨Z453,(R (R Z4959 u91 91) u112 112),Z453,Z453⟩,⟨Z1202,(R (R Z5661 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2151,Z7364,Z2151,Z2151⟩,Z3353⟩,⟨⟨(R Z651 u69 69),(R (R Z5247 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1459,Z5826,Z1459,Z1459⟩,⟨Z2459,(R Z7683 u116 116),Z2459,Z2459⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4474 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,Z5408,Z881,Z881⟩,⟨Z1756,Z6787,Z1756,Z1756⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z319 71),Z4828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R (R Z5530 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z7062 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R Z540 u91 91),(R (R Z4996 u36 36) u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1224,(R (R (R Z5689 u36 36) u100 100) u112 112),Z1224,Z1224⟩,⟨(R u107 Z2230 107),Z7455,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3413⟩,⟨⟨Z705,(R Z5285 u112 112),Z705,Z705⟩,⟨Z1556,Z5869,Z1556,Z1556⟩,⟨(R u121 Z2538 121),(R Z7755 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R (R (R Z5444 u36 36) u91 91) u100 100),Z907,Z907⟩,⟨(R u107 Z1805 107),(R Z6876 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z339 7),Z4857,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R (R (R Z5591 u36 36) u100 100) u112 112),Z1121,Z1121⟩,⟨Z2030,(R Z7160 u74 74),Z2030,Z2030⟩,(R Z3120 u123 123)⟩,⟨⟨Z581,(R Z5040 u112 112),Z581,Z581⟩,⟨(R u121 Z1280 121),(R Z5725 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u100 100) u112 112),Z7516,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3470⟩,⟨⟨(R u71 Z745 71),(R (R Z5328 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z6150 u74 74),Z1614,Z1614⟩,(R Z2610 u116 116),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4658 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5467 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u69 69),(R (R Z6899 u74 74) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2874⟩,⟨⟨Z386,Z4899,Z386,Z386⟩,⟨(R u7 Z1149 7),Z5628,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2082 u100 100) u112 112),Z7278,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z620,Z5204,Z620,Z620⟩,⟨(R (R Z1363 u28 28) u155 155),Z5774,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2347 u125 125),Z7619,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3522⟩,⟨⟨Z783,(R (R Z5355 u36 36) u100 100),Z783,Z783⟩,⟨(R Z1658 u94 94),(R Z6442 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2661 u116 116) u123 123),(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4266 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R (R Z5360 u36 36) u100 100),Z798,Z798⟩,⟨(R u1 Z1677 1),(R Z6550 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2668⟩,⟨⟨Z270,Z4685,Z270,Z270⟩,⟨(R u84 Z1013 84),(R (R Z5481 u91 91) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,Z2897⟩,⟨⟨(R u1 Z405 1),Z4935,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),Z5644,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7285 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3305 126)⟩,⟨⟨Z628,(R Z5214 u91 91),Z628,Z628⟩,⟨Z1432,Z5780,Z1432,Z1432⟩,⟨(R (R Z2424 u43 43) u63 63),Z7637,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4359 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,Z6719,Z1730,Z1730⟩,Z2758⟩,⟨⟨(R u7 Z304 7),Z4797,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,(R Z5504 u91 91),Z1053,Z1053⟩,⟨Z1969,Z7003,Z1969,Z1969⟩,(R u57 Z2941 57)⟩,⟨⟨Z460,(R Z4972 u112 112),Z460,Z460⟩,⟨(R u84 Z1209 84),(R (R Z5668 u36 36) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u110 110),(R Z7386 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3373⟩,⟨⟨Z663,(R (R Z5253 u36 36) u100 100),Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5840 u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7712,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4487 u36 36) u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z5415,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1761 u100 100),(R Z6842 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4841 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5568 u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z7112 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨Z1232,(R (R Z5695 u36 36) u100 100),Z1232,Z1232⟩,⟨(R (R u107 Z2241 107) u123 123),Z7474,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R Z5296 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),Z6038,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2551 121),Z7776,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4563 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R (R (R Z5450 u36 36) u91 91) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,(R Z6888 u74 74),Z1885,Z1885⟩,(R u127 Z2856 127)⟩,⟨⟨(R u7 Z344 7),(R Z4876 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5596 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2046,Z7196,Z2046,Z2046⟩,(R u126 Z3204 126)⟩,⟨⟨Z592,Z5047,Z592,Z592⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5741,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7553,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨Z758,Z5341,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6270,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2618,(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4287 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u112 112),Z5367,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u65 Z1694 65),Z6618,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z288,(R (R Z4739 u36 36) u100 100),Z288,Z288⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5486 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1937,Z6931,Z1937,Z1937⟩,Z2908⟩,⟨⟨(R u65 Z430 65),Z4946,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R Z5653 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7308,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3321⟩,⟨⟨Z635,(R Z5218 u91 91),Z635,Z635⟩,⟨Z1436,Z5786,Z1436,Z1436⟩,⟨(R u107 Z2438 107),(R Z7665 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3609⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4421 u36 36) u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),(R Z5399 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1735 u36 36),(R Z6742 u74 74),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z309 7),(R Z4807 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1062,(R (R Z5522 u36 36) u100 100),Z1062,Z1062⟩,⟨(R Z1975 u110 110),(R Z7025 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z499,(R Z4984 u112 112),Z499,Z499⟩,⟨(R u84 Z1215 84),(R (R Z5681 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2216 107),Z7417,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3382⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5258,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5848 u112 112),Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z7721 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4494 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z5429 u91 91),Z897,Z897⟩,⟨Z1765,Z6863,Z1765,Z1765⟩,Z2826⟩,⟨⟨(R u71 Z332 71),(R (R Z4845 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5575,Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z7131 u28 28) u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3079⟩,⟨⟨Z559,Z5018,Z559,Z559⟩,⟨(R u57 Z1245 57),(R (R Z5700 u36 36) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,Z7478,Z2258,Z2258⟩,Z3441⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5315 u36 36) u91 91) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1583 127),Z6082,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7792 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4581,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z943,(R Z5456 u91 91),Z943,Z943⟩,⟨Z1897,(R Z6892 u74 74),Z1897,Z1897⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 Z364 71),(R Z4883 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5606,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),Z7242,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z598 u74 74),Z5052,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5764,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2334,Z7582,Z2334,Z2334⟩,Z3501⟩,⟨⟨Z774,Z5346,Z774,Z774⟩,⟨Z1641,Z6330,Z1641,Z1641⟩,Z2623,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4302,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5376,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z6646 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2735⟩,⟨⟨Z292,Z4774,Z292,Z292⟩,⟨Z1032,(R (R Z5491 u91 91) u112 112),Z1032,Z1032⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6953,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R Z2925 u116 116)⟩,⟨⟨Z446,Z4950,Z446,Z446⟩,⟨Z1196,(R (R Z5658 u36 36) u100 100),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z7337,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R Z646 u69 69),Z5233,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1440 84),(R Z5821 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2443 127),Z7675,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4447,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,Z5404,Z869,Z869⟩,⟨Z1744,(R Z6762 u116 116),Z1744,Z1744⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z315 7),Z4824,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),(R (R Z5527 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1984 7),(R Z7047 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z518 u43 43),(R (R Z4992 u36 36) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1221 84),(R (R Z5685 u36 36) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2224 107),Z7439,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3388⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5270 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5858,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z7742 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4505 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5436 u91 91) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6871,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u7 Z336 7),(R Z4852 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R (R Z5587 u36 36) u100 100),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z7152 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z578,(R Z5037 u112 112),Z578,Z578⟩,⟨(R u121 Z1270 121),Z5709,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2272 107),Z7506,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3447⟩,⟨⟨(R u71 Z739 71),(R Z5322 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),(R Z6118 u74 74),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2596,(R Z7815 u116 116),Z2596,Z2596⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4650 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z5462 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1905,(R Z6896 u74 74),Z1905,Z1905⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z368 71),Z4892,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5613,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7266,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨Z1358,(R Z5770 u112 112),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7610 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z779,Z5350,Z779,Z779⟩,⟨(R Z1654 u94 94),Z6378,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2655,(R (R Z4207 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4329 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z5380,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1717,(R Z6682 u116 116),Z1717,Z1717⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z296 u69 69),(R Z4784 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1046,(R Z5496 u91 91),Z1046,Z1046⟩,⟨Z1957,Z6976,Z1957,Z1957⟩,(R Z2929 u116 116)⟩,⟨⟨Z454,(R Z4962 u91 91),Z454,Z454⟩,⟨(R Z1203 u20 20),(R (R Z5664 u36 36) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7371,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨Z652,(R (R Z5248 u36 36) u100 100),Z652,Z652⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,⟨Z2461,(R Z7691 u28 28),Z2461,Z2461⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4475 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z5409,Z882,Z882⟩,⟨Z1757,Z6800,Z1757,Z1757⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z320 71),Z4834,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z5540,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z7072 u28 28) u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z546,(R (R Z4998 u36 36) u100 100),Z546,Z546⟩,⟨(R u84 Z1225 84),(R (R (R Z5690 u36 36) u100 100) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2233 107),Z7462,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5970,Z1558,Z1558⟩,⟨(R u121 Z2541 121),(R Z7756 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4539,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R (R Z5446 u36 36) u91 91) u100 100),Z909,Z909⟩,⟨(R u107 Z1808 107),(R Z6884 u74 74),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z340 7),Z4860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5592 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2032,(R (R Z7161 u74 74) u116 116),Z2032,Z2032⟩,(R (R Z3121 u116 116) u123 123)⟩,⟨⟨Z582,Z5042,Z582,Z582⟩,⟨(R Z1282 u91 91),Z5730,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R Z7525 u28 28),Z2295,Z2295⟩,Z3471⟩,⟨⟨(R u71 Z746 71),(R Z5333 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6158 u74 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2611,(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4659 u112 112),Z247,Z247⟩,⟨(R u84 Z1004 84),(R Z5468 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1920 u69 69),(R Z6900 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2878⟩,⟨⟨Z387,Z4901,Z387,Z387⟩,⟨(R u71 Z1158 71),Z5630,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z7279,Z2083,Z2083⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R (R Z1364 u28 28) u155 155),Z5775,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2401,Z7620,Z2401,Z2401⟩,Z3524⟩,⟨⟨Z785,(R (R (R Z5356 u36 36) u100 100) u112 112),Z785,Z785⟩,⟨Z1659,Z6470,Z1659,Z1659⟩,(R (R Z2663 u116 116) u123 123),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4267 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R (R Z5361 u36 36) u100 100),Z801,Z801⟩,⟨(R Z1680 u161 161),(R (R Z6562 u28 28) u116 116),(R Z1680 u161 161),(R Z1680 u161 161)⟩,Z2671⟩,⟨⟨Z271,Z4686,Z271,Z271⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5482 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,(R Z6922 u28 28),Z1925,Z1925⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),(R (R Z4940 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5645,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z7288 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3317⟩,⟨⟨Z629,(R (R Z5215 u91 91) u112 112),Z629,Z629⟩,⟨Z1433,Z5781,Z1433,Z1433⟩,⟨(R Z2425 u63 63),(R Z7646 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4379,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5394,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1731,Z6725,Z1731,Z1731⟩,Z2761⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4801 u36 36) u91 91) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,(R Z5506 u91 91),Z1054,Z1054⟩,⟨(R Z1971 u110 110),Z7010,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨Z461,Z4973,Z461,Z461⟩,⟨Z1210,(R (R Z5669 u36 36) u100 100),Z1210,Z1210⟩,⟨(R (R Z2185 u74 74) u110 110),Z7387,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3375⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5254 u36 36) u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R Z5841 u112 112),Z1484,Z1484⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7718,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4489 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z5418 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u100 100),(R Z6844 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4842 u36 36) u100 100) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5570 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2007 71),(R (R Z7116 u74 74) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z553,Z5015,Z553,Z553⟩,⟨Z1235,(R (R Z5696 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2242,Z7475,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),Z6042,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2556,Z7783,Z2556,Z2556⟩,Z3818⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4567,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z940 u20 20),(R (R (R Z5451 u36 36) u91 91) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,(R Z6889 u74 74),Z1888,Z1888⟩,Z2857⟩,⟨⟨(R u71 Z361 71),Z4877,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5598,Z1129,Z1129⟩,⟨(R Z2052 u36 36),Z7209,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z594 u74 74),Z5048,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5748,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7554,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨Z768,Z5342,Z768,Z768⟩,⟨Z1637,(R Z6286 u116 116),Z1637,Z1637⟩,Z2619,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u112 112),Z5369,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1695 65),(R Z6622 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z289,(R Z4769 u91 91),Z289,Z289⟩,⟨Z1023,(R (R Z5488 u91 91) u112 112),Z1023,Z1023⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6936 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2912⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R (R Z5655 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7314,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322⟩,⟨⟨Z638,(R Z5219 u91 91),Z638,Z638⟩,⟨(R u84 Z1437 84),(R Z5817 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7667,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3610⟩⟩,⟨⟨⟨Z35,(R (R Z4422 u36 36) u100 100),Z35,Z35⟩,⟨(R u65 Z854 65),(R Z5400 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u36 36),(R (R Z6746 u74 74) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z310 7),(R Z4810 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,(R (R Z5524 u36 36) u100 100),Z1067,Z1067⟩,⟨(R Z1976 u110 110),Z7026,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2951 121)⟩,⟨⟨Z514,Z4986,Z514,Z514⟩,⟨Z1217,(R (R Z5682 u36 36) u100 100),Z1217,Z1217⟩,⟨(R u107 Z2217 107),Z7419,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3384⟩,⟨⟨Z680,(R Z5261 u112 112),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5850 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7722,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4495 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5431 u36 36) u91 91) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1777,(R Z6867 u116 116),Z1777,Z1777⟩,Z2828⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4846 u36 36) u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,Z5578,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R (R Z7133 u28 28) u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z561,Z5019,Z561,Z561⟩,⟨(R u57 Z1248 57),(R (R Z5702 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z7482,Z2261,Z2261⟩,Z3443⟩,⟨⟨(R u7 Z725 7),(R Z5319 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1588 127),Z6090,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7801 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3824⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4583,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R (R Z5457 u91 91) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1899,(R Z6893 u74 74),Z1899,Z1899⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z365 71),(R Z4885 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R Z5610 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z7251 u28 28),Z2059,Z2059⟩,(R u127 Z3257 127)⟩,⟨⟨Z599,Z5054,Z599,Z599⟩,⟨(R (R Z1339 u74 74) u94 94),Z5766,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2336,(R Z7591 u28 28),Z2336,Z2336⟩,Z3503⟩,⟨⟨Z775,Z5347,Z775,Z775⟩,⟨Z1642,Z6334,Z1642,Z1642⟩,Z2632,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4321 u36 36) u91 91) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5377,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6654,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z293,Z4776,Z293,Z293⟩,⟨Z1038,(R (R Z5492 u91 91) u112 112),Z1038,Z1038⟩,⟨Z1951,Z6965,Z1951,Z1951⟩,(R Z2926 u116 116)⟩,⟨⟨Z450,(R (R (R Z4954 u36 36) u91 91) u100 100),Z450,Z450⟩,⟨Z1197,(R (R Z5659 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2136,Z7347,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R Z647 u69 69),(R (R Z5235 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1443 u91 91),Z5823,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7676 u116 116),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z871,Z5405,Z871,Z871⟩,⟨Z1746,Z6767,Z1746,Z1746⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z4826 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u69 69),(R (R Z5528 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1986 7),(R (R Z7051 u74 74) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z519 u43 43),(R (R Z4994 u36 36) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1222,(R (R (R Z5687 u36 36) u100 100) u112 112),Z1222,Z1222⟩,⟨(R u107 Z2226 107),Z7443,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5273,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨(R u57 Z2525 57),(R Z7748 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4506 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z5437 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6872 u116 116),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2848⟩,⟨⟨(R u7 Z337 7),Z4853,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R (R Z5588 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z7158 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨Z579,(R Z5038 u112 112),Z579,Z579⟩,⟨(R u121 Z1271 121),(R Z5710 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2278 107),Z7507,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3449⟩,⟨⟨(R u71 Z740 71),(R Z5323 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u91 91),(R Z6126 u74 74),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2607 u116 116),(R Z7817 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4651 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z5465 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1911,(R Z6897 u74 74),Z1911,Z1911⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z369 71),Z4896,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5614,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z7272,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z615,Z5200,Z615,Z615⟩,⟨Z1359,(R Z5771 u112 112),Z1359,Z1359⟩,⟨(R (R Z2345 u110 110) u125 125),Z7612,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z780,(R (R Z5352 u36 36) u100 100),Z780,Z780⟩,⟨(R Z1655 u94 94),(R Z6394 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2658,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4331 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R Z5390 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1718,Z6690,Z1718,Z1718⟩,Z2748⟩,⟨⟨(R Z297 u69 69),(R (R Z4787 u36 36) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1047,(R Z5497 u91 91),Z1047,Z1047⟩,⟨Z1960,Z6986,Z1960,Z1960⟩,(R Z2930 u116 116)⟩,⟨⟨Z456,(R Z4963 u91 91),Z456,Z456⟩,⟨(R Z1205 u20 20),(R (R (R Z5665 u36 36) u100 100) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7375 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨Z653,(R (R Z5250 u36 36) u100 100),Z653,Z653⟩,⟨Z1464,Z5835,Z1464,Z1464⟩,⟨Z2463,Z7699,Z2463,Z2463⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4482 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z5410,Z883,Z883⟩,⟨Z1758,Z6812,Z1758,Z1758⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z321 71),Z4836,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5544 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z7076 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z547,(R (R Z4999 u36 36) u100 100),Z547,Z547⟩,⟨(R u84 Z1226 84),(R (R (R Z5691 u36 36) u100 100) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z7466 u116 116),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3420⟩,⟨⟨(R u7 Z710 7),(R Z5292 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z6006,Z1559,Z1559⟩,⟨(R u121 Z2542 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4543,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,(R (R (R (R Z5447 u36 36) u91 91) u100 100) u112 112),Z915,Z915⟩,⟨(R Z1814 u100 100),(R Z6885 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2852⟩,⟨⟨(R u7 Z341 7),Z4862,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R (R Z5593 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2033,(R Z7162 u74 74),Z2033,Z2033⟩,(R Z3123 u116 116)⟩,⟨⟨Z589,Z5043,Z589,Z589⟩,⟨Z1288,(R Z5732 u112 112),Z1288,Z1288⟩,⟨Z2310,Z7533,Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u71 Z748 71),Z5334,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6166 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2612 u116 116),Z4006⟩⟩,⟨⟨⟨Z267,(R Z4662 u112 112),Z267,Z267⟩,⟨(R u84 Z1007 84),(R Z5469 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1921 u69 69),Z6911,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2884⟩,⟨⟨(R u1 Z389 1),(R (R Z4925 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5632 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z623,(R Z5209 u91 91),Z623,Z623⟩,⟨(R (R Z1366 u28 28) u155 155),Z5776,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2403,(R Z7621 u116 116),Z2403,Z2403⟩,Z3545⟩,⟨⟨Z787,(R (R Z5357 u36 36) u100 100),Z787,Z787⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2664 u116 116) u123 123),Z4239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33581 ok33581)
