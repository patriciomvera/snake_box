import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958476085461003) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 9150566939844758159404) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 134700912476192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57181383442468) (lf 108858631127110) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 614411) (lf 119855827992666) (lf 614411) (lf 614411)) (node (lf 15369412773) (lf 1116991671688314932) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 828744803935240200) (lf 57729259970569) (lf 57729259970569)) (lf 131407076245678)) (node (node (lf 1812127763) (lf 8412580072309605793816) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1080973869248757832) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 101164465848332) (lf 62128917192777) (lf 62128917192777)) (lf 3162371)) (node (node (lf 396334361072549908) (lf 8486421093999130017820) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12752044182) (lf 9150612004428334268512) (lf 12752044182) (lf 12752044182)) (node (lf 999920078253867210) (lf 909828290536620064) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743))) (node (node (node (lf 1204359) (lf 900825487650652224) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 8265006135112823734324) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311491) (lf 1103489671985922086) (lf 125907840311491) (lf 125907840311491)) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 125353386131556) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515811) (lf 9150539929242110165056) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 891787498379329544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140753663525040)) (node (node (lf 46731190509573) (lf 8265096191712208519192) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 8855446073854818779212) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 720657309608706068) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 10404098780955983101962) (lf 9150593952646429409308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622809) (lf 1117024657037197418) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1071944679627030560) (lf 1826911) (lf 1826911)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 1026930672914726923) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773776) (lf 8265060178308352278580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 16443179096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642313)) (node (node (lf 1187975) (lf 1117024657037197319) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 9150666030031676768320) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633099788) (lf 7305577262904345001996) (lf 43985633099788) (lf 43985633099788)) (lf 991351)) (node (node (lf 117110136283269) (lf 9150593950447406153752) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607919) (lf 8486511196778003169364) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967005335) (lf 855785094202769428) (lf 14967005335) (lf 14967005335)) (lf 3162395)) (node (node (lf 17594132414484) (lf 8412526040109193527340) (lf 17594132414484) (lf 17594132414484)) (node (lf 1564847) (lf 1103512759717183496) (lf 1564847) (lf 1564847)) (node (lf 53332690018385) (lf 7453367404769078444074) (lf 53332690018385) (lf 53332690018385)) (lf 1080947482513244184))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 981883681927544884) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 134706147213392) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 2214731785) (lf 8264916047727113371672) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309580) (lf 8486484168583169130568) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 720652912099065868) (lf 5302214727) (lf 5302214727)) (lf 2007277)) (node (node (lf 1253527) (lf 8264952078723155656732) (lf 1253527) (lf 1253527)) (node (lf 3557179412) (lf 1008926170412744794) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769369) (lf 720658410730946582) (lf 66526963769369) (lf 66526963769369)) (lf 3195179)) (node (node (lf 2214846487) (lf 7822338316140471222316) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 1103490770289606676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913040483) (lf 12348751952) (lf 6913040483) (lf 6913040483)) (lf 85769020735499)))) (node (node (node (node (lf 548869) (lf 864790093561856052) (lf 548869) (lf 548869)) (node (lf 35736342749213) (lf 9150593961442522431532) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412128323) (lf 1103473179177041956) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 130849266532440) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 8412616123096857378880) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 828750301493461000) (lf 57730333745161) (lf 57730333745161)) (lf 62129856716849)) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8265096220299510841420) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 7453376395475658784780) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3252619)) (node (node (lf 88520954929289) (lf 8412670146501176623132) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 1080987063388291168) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 7453367399271520305184) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342667))) (node (node (node (lf 1597587) (lf 1008911876090232843) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 9150449850652492824628) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713432342661) (lf 134701315325990) (lf 112713432342661) (lf 112713432342661)) (lf 127008761233574)) (node (node (lf 918828892453732493) (lf 1117018059967332359) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11208532105) (lf 9150566950839874437184) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 74773770665992) (lf 120410416439491) (lf 120410416439491)) (lf 811091)) (node (node (lf 117108257235091) (lf 8855392002071987912728) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688749) (lf 9150611993433217990732) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 828752501322055700) (lf 46734814781461) (lf 46734814781461)) (lf 3326221)) (node (node (lf 10537361555) (lf 9150611967044938924060) (lf 10537361555) (lf 10537361555)) (node (lf 12752076954) (lf 1103469878763061256) (lf 12752076954) (lf 12752076954)) (node (lf 6376087631) (lf 1071944679627227168) (lf 6376087631) (lf 6376087631)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 1080973870792310856) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 8855355988668131672116) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 134702925938750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030076604459)) (node (node (lf 1302663) (lf 7379400274593406222360) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 8486421118188385828936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 8191020978444014092300) (lf 130305886871693) (lf 130305886871693)) (lf 66528440295513)) (node (node (lf 7822230218758660702340) (lf 9150611964845915668504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 8486529211176512684116) (lf 132504104607917) (lf 132504104607917)) (node (lf 14899888278) (lf 101165002719252) (lf 14899888278) (lf 14899888278)) (lf 3293467)) (node (node (lf 88521223397525) (lf 7379562415175108132908) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362584112) (lf 1103473177566429196) (lf 4362584112) (lf 4362584112)) (node (lf 53332622901328) (lf 101166881570864) (lf 53332622901328) (lf 53332622901328)) (lf 774704900767711243))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 8486511179185817124916) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 134706147213416) (lf 40136939708425) (lf 40136939708425)) (lf 7584211023)) (node (node (lf 5436088337) (lf 8855211858086892765208) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8412724213885960978504) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (lf 7449862207)) (node (node (lf 1302679) (lf 9150395794262824747036) (lf 1302679) (lf 1302679)) (node (lf 134152768102564) (lf 1026940568922259546) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794139) (lf 7231889373497756303386) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 4228112411) (lf 8855355984270085161004) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1103512760522489876) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 130854232637528) (lf 7181459523) (lf 7181459523)) (lf 810742494416699399)))) (node (node (node (node (lf 286739) (lf 1008905281637974068) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 9150620983040286703660) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 1103486373316771876) (lf 55531042054213) (lf 55531042054213)) (lf 1099008066820014244)) (node (node (lf 86321394720901) (lf 1035951066443415563) (lf 86321394720901) (lf 86321394720901)) (node (lf 10847144907794593103878) (lf 8412634137495366893632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 7453250292487068925960) (lf 110514207752328) (lf 110514207752328)) (lf 62129789599792)) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 8855392030659290234956) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 8781559983183671934988) (lf 5704933395) (lf 5704933395)) (lf 3350935)) (node (node (lf 101715094446217) (lf 8265123215508996046876) (lf 101715094446217) (lf 101715094446217)) (node (lf 2039993) (lf 8855473108646722584676) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 882793494874718240) (lf 14832853149) (lf 14832853149)) (lf 3342673))) (node (node (node (lf 872488965) (lf 1035933474257109003) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 8265042163909842763828) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377247941) (lf 1103489672657010736) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755045)) (node (node (lf 647185) (lf 1080990361923141643) (lf 647185) (lf 647185)) (node (lf 12416589989) (lf 9150593972437638709312) (lf 12416589989) (lf 12416589989)) (node (lf 119860459299010) (lf 5903624713299868942348) (lf 119860459299010) (lf 119860459299010)) (lf 2007267)) (node (node (lf 86321931657349) (lf 8486484142194890063896) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446929) (lf 9150666036628746534988) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734747664404) (lf 828753600833699860) (lf 46734747664404) (lf 46734747664404)) (lf 3260687)) (node (node (lf 14698143899) (lf 1080949679992946716) (lf 14698143899) (lf 14698143899)) (node (lf 4362592303) (lf 1103478674856214536) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195727) (lf 8191120070829955956772) (lf 123710025195727) (lf 123710025195727)) (lf 126452897726475))) (node (node (node (lf 13221666949) (lf 1008918475777507404) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 8412670159695316156468) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 134703328591940) (lf 13490512067) (lf 13490512067)) (lf 58830449360938)) (node (node (lf 1695903) (lf 8412417942723020161048) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 8265096218100487585864) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097464460) (lf 6272586616372495335436) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121024600)) (node (node (lf 10256524826167014998022) (lf 1080947480969691160) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 1035944469642133588) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 882786896731209748) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 121506840682645) (lf 8412580083304722071596) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389105) (lf 134699570364428) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490593) (lf 107764488208452) (lf 141302345490593) (lf 141302345490593)) (lf 918820090991050763))) (node (node (node (lf 13490004101) (lf 1080980467862077524) (lf 13490004101) (lf 13490004101)) (node (lf 15369281699) (lf 8486529193584326639668) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 7453115184498247565320) (lf 57730333745223) (lf 57730333745223)) (lf 110620845065368920025317422)) (node (node (lf 11879456909) (lf 7822230218754297856024) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 9150593976835685220424) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 7453250294686092181516) (lf 14966972615) (lf 14966972615)) (lf 7382745150)) (node (node (lf 48929945346069) (lf 8486367050803601473564) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819308711) (lf 8855473103149164445786) (lf 12819308711) (lf 12819308711)) (node (lf 51683154018330) (lf 6272631663363885400096) (lf 51683154018330) (lf 51683154018330)) (lf 3326257)) (node (node (lf 6375858207) (lf 8412670155297269645356) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 134700241387542) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 891820485338775620) (lf 15369789603) (lf 15369789603)) (lf 918828891043889196)))) (node (node (node (node (lf 1106053) (lf 98963160465419) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 7379562419573154644020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 134701181108260) (lf 112713432342723) (lf 112713432342723)) (lf 57731273252903)) (node (node (lf 112711552868493) (lf 1117015860944044039) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515811) (lf 8265096213702441074752) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 7305793433487435923464) (lf 1663051) (lf 1663051)) (lf 1153054011731837104)) (node (node (lf 46731190542357) (lf 8486421091800106762264) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 9150566957436944203852) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 675621314945531924) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 828746454143238280) (lf 8412724189696705167388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 9150666049822886068324) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 909815092638990368) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 1116998268757737483) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 8855337974269622157364) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 1103512762401538096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66527500755017)) (node (node (lf 385055) (lf 131948912394251) (lf 385055) (lf 385055)) (node (lf 828759099600830600) (lf 9150611986836148224064) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (lf 2040053)) (node (node (lf 117110136316053) (lf 8412724187497681911832) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 981901274113589332) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 828759098391920660) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227927)) (node (node (lf 18143888236565) (lf 7527082324569524437036) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 1103490769484300296) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 891813892429758502) (lf 14967070927) (lf 14967070927)) (lf 954846689523597323))) (node (node (node (lf 319495) (lf 1080976068271767563) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 9150539922645040398388) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 134703462809670) (lf 15503794375) (lf 15503794375)) (lf 15906676941)) (node (node (lf 1140957193) (lf 7379472332187444281368) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8855392028460266979400) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8781343810401557757964) (lf 5436465227) (lf 5436465227)) (lf 140754200461496)) (node (node (lf 10268893331) (lf 7527046286976412385308) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 1117009263874359380) (lf 3557187603) (lf 3557187603)) (node (lf 48933972287513) (lf 909808494495481876) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 990878240020267148) (lf 7822320301741961707564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197630113) (lf 1103473178103300116) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 108864000032838) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1008892084880637963))) (node (node (node (lf 7379382255801213173892) (lf 1008926169741606919) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12148121765) (lf 1035926877456089140) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 666607517547266056) (lf 57729796874309) (lf 57729796874309)) (lf 131957436235950)) (node (node (lf 792721505079361672) (lf 8486313005409049673752) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062944631225090188) (lf 9150611991234194735176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 7453277316283856453644) (lf 53331750395977) (lf 53331750395977)) (lf 17248952545)) (node (node (lf 18143619751945) (lf 8486403079600620503068) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752191654) (lf 9150666044325327929434) (lf 12752191654) (lf 12752191654)) (node (lf 122610245066955) (lf 747685504979615776) (lf 122610245066955) (lf 122610245066955)) (lf 3195205)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1103473178908606496) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 999906875724726340) (lf 1876069) (lf 1876069)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 90117) (lf 1116987273641295879) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 8412724198492798189612) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 134700912541728) (lf 1613893) (lf 1613893)) (node (lf 55531914428452) (lf 108858631192646) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155085) (lf 119853881704459) (lf 1155085) (lf 1155085)) (node (lf 15369281669) (lf 9150666023434607001652) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 675614716802023432) (lf 57730333810761) (lf 57730333810761)) (lf 1974385)) (node (node (lf 10134659219) (lf 8486367048604578218008) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1117002666804592712) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1071957875780075532) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3187075)) (node (node (lf 396334361072533512) (lf 918820093004709916) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 12953526453) (lf 1035951066711900256) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 101165807829024) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293511))) (node (node (node (lf 1335431) (lf 918839882200645643) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 8412580087702768582708) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182403) (lf 1103492970520854566) (lf 125908377182403) (lf 125908377182403)) (lf 131407143297191)) (node (node (lf 774704907479523460) (lf 125351439925259) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 8412697187890150195264) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 891787498916200456) (lf 113813212455107) (lf 113813212455107)) (lf 974947)) (node (node (lf 46732801187861) (lf 8412670144302153367576) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 9150593979034708475980) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 720657310145576980) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 10404368998033136959498) (lf 8486529180390187106332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 1103458883646619656) (lf 12819194011) (lf 12819194011)) (node (lf 6510338139) (lf 87967910264864) (lf 6510338139) (lf 6510338139)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 1035937874518523976) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 8412634130898297126964) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167501956) (lf 16443179112) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13282160193960349040712)) (node (node (lf 1302673) (lf 1117024658043895920) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 7822338331533634011208) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336164282380) (lf 7453151215494289850380) (lf 42336164282380) (lf 42336164282380)) (lf 8121147495)) (node (node (lf 6641530511650192507012) (lf 8486529178191163850776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 1008922871877861460) (lf 12953460909) (lf 12953460909)) (node (lf 14161600663) (lf 891813891221798932) (lf 14161600663) (lf 14161600663)) (lf 3195163)) (node (node (lf 17594132414476) (lf 8486313016404165951532) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564831) (lf 1103463281961631756) (lf 1564831) (lf 1564831)) (node (lf 53332690018337) (lf 909820588586516522) (lf 53332690018337) (lf 53332690018337)) (lf 1116976278524854279))) (node (node (node (lf 1630343) (lf 1008922871206674443) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 8855419039062914973748) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 16442523736) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895)) (node (node (lf 3288473609) (lf 8412490000317058220056) (lf 3288473609) (lf 3288473609)) (node (lf 24741830492172) (lf 981894677043822664) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 6272631652368769122316) (lf 6375989323) (lf 6375989323)) (lf 2007261)) (node (node (lf 10671546515) (lf 8412526031313100505116) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 8855446081551400173658) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426767385) (lf 101165136805910) (lf 66526426767385) (lf 66526426767385)) (lf 3244331)) (node (node (lf 4228128799) (lf 8265060173910305767468) (lf 4228128799) (lf 4228128799)) (node (lf 1153027619828400288) (lf 134700107169812) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181475939) (lf 12348883024) (lf 7181475939) (lf 7181475939)) (lf 1080949679992307723)))) (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 8486529189186280128556) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021443) (lf 1103475378200330276) (lf 55531042021443) (lf 55531042021443)) (lf 1099008066820260004)) (node (node (lf 81000833945388945089052676) (lf 1026943869403299936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125906229436549) (lf 8486403099391829803072) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514274869385) (lf 720650712538939400) (lf 110514274869385) (lf 110514274869385)) (lf 62129454063665)) (node (node (lf 14161207443) (lf 8412616101106624823320) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 8412670172889455689804) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461164236816) (lf 909804095912099852) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3293443)) (node (node (lf 101715631349911) (lf 8486457122796149047324) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581241) (lf 1117015860944126048) (lf 1581241) (lf 1581241)) (node (lf 15101305051) (lf 882793493264105504) (lf 15101305051) (lf 15101305051)) (lf 3178833))) (node (node (node (lf 1597603) (lf 1026926277217255488) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 7527172400960118521908) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377215173) (lf 1103478677137915946) (lf 125908377215173) (lf 125908377215173)) (lf 130857387475110)) (node (node (lf 918828892453707908) (lf 1117018060974129252) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589991) (lf 8412724209487914467392) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300482) (lf 74773770731528) (lf 981897982156300482) (lf 981897982156300482)) (lf 811059)) (node (node (lf 99516339626131) (lf 9150539907251877609496) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 8855473095452583051340) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 7231862348601457147924) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 120407060603027) (lf 1035913683316555804) (lf 120407060603027) (lf 120407060603027)) (node (lf 1392794) (lf 1103472077786349576) (lf 1392794) (lf 1392794)) (node (lf 6376087583) (lf 7453250307880231714852) (lf 6376087583) (lf 6376087583)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1117002666804314119) (lf 11074117765) (lf 11074117765)) (node (lf 3422855203) (lf 9150503893848021368884) (lf 3422855203) (lf 3422855203)) (node (lf 12027736542807803314182) (lf 134703328395332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 60480320979018)) (node (node (lf 1433735) (lf 7822122132363240767512) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 8855355999663247949896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 666609717644263436) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 66528373178456)) (node (node (lf 7822230220957683957892) (lf 1035911484293300248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 1026937270387376212) (lf 132503030833297) (lf 132503030833297)) (node (lf 14094483606) (lf 1071957876316946452) (lf 14094483606) (lf 14094483606)) (lf 3178785)) (node (node (lf 88521223397517) (lf 7822284272944942678060) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362584096) (lf 1103475376589717516) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901280) (lf 1071957878195994672) (lf 53332622901280) (lf 53332622901280)) (lf 810733703893778460))) (node (node (node (lf 9740205138888510980100) (lf 1035944469373550603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 1008905279691817012) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 5460866824533992112136) (lf 48933703852103) (lf 48933703852103)) (lf 7449960551)) (node (node (lf 5436219409) (lf 9150359763266782461976) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 8486511190180933402696) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 828755799320117260) (lf 13893198023) (lf 13893198023)) (lf 7919747166)) (node (node (lf 1253401) (lf 8043645193033766928412) (lf 1253401) (lf 1253401)) (node (lf 134152768102548) (lf 8855464095949909688410) (lf 134152768102548) (lf 134152768102548)) (node (lf 52232909840411) (lf 7305676349792728727578) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 6375596059) (lf 9150503889449974857772) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1103473178237517846) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 130854232637544) (lf 7181459491) (lf 7181459491)) (lf 810742499986800684)))) (node (node (node (node (lf 548883) (lf 1026919677798285323) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 1080958476085968940) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 134701180911652) (lf 55531042086981) (lf 55531042086981)) (lf 1892455)) (node (node (lf 112709673787525) (lf 123154362876000) (lf 112709673787525) (lf 112709673787525)) (node (lf 1324114368157466630) (lf 8486421113790339317824) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 110514207752328) (lf 101164197281800) (lf 110514207752328) (lf 110514207752328)) (lf 62129386946608)) (node (node (lf 29138736029715) (lf 9150485864056349065240) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 9150539935839179931724) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 5903633724897170210836) (lf 1745107) (lf 1745107)) (lf 3178761)) (node (node (lf 101715631349897) (lf 981870487788011548) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 9150621013826612281444) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 891800693055733792) (lf 15101305045) (lf 15101305045)) (lf 3211609))) (node (node (node (lf 1409359877) (lf 105560230330379) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 8412616116499787612212) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 134701986218032) (lf 117111747289221) (lf 117111747289221)) (lf 57731273498697)) (node (node (lf 253963) (lf 1117019159478976519) (lf 253963) (lf 253963)) (node (lf 11879620745) (lf 8486529200181396406336) (lf 11879620745) (lf 11879620745)) (node (lf 119860593516738) (lf 6051198665889813790732) (lf 119860593516738) (lf 119860593516738)) (lf 2007251)) (node (node (lf 99516339658901) (lf 981868288764755992) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 8265123246295321624660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216432660) (lf 7231889370199221420052) (lf 48384216432660) (lf 48384216432660)) (lf 3293455)) (node (node (lf 14698111123) (lf 1116978477548781596) (lf 14698111123) (lf 14698111123)) (node (lf 4362592287) (lf 134702523547656) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195679) (lf 101166076330020) (lf 123710025195679) (lf 123710025195679)) (lf 864774695634010123))) (node (node (node (lf 13221798021) (lf 1026932871938015243) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 8486457135990288580660) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 1103512763743715396) (lf 127007083520195) (lf 127007083520195)) (lf 16175177957)) (node (node (lf 1695919) (lf 8486204919017992585240) (lf 1695919) (lf 1695919)) (node (lf 95669055742114) (lf 8412670170690432434248) (lf 95669055742114) (lf 95669055742114)) (node (lf 8707854107422429315212) (lf 828747003226963980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17181909236)) (node (node (lf 1252013892092182534) (lf 1116976278525526040) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 132504104607889) (lf 8855473099850629562452) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 882786897804951572) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 720662262378037388) (lf 8486367059599694495788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744825) (lf 134699570495500) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668572) (lf 107764488405060) (lf 140752589668572) (lf 140752589668572)) (lf 954848891969896476))) (node (node (node (lf 10268844169) (lf 1117009263874179079) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499043) (lf 1026919678201331764) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 5534689829625983565832) (lf 48933166964745) (lf 48933166964745)) (lf 132507192058063)) (node (node (lf 10805715081) (lf 8043591147639215128600) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 8486529204579442917448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 765688907835981836) (lf 16040714439) (lf 16040714439)) (lf 17249018097)) (node (node (lf 18143619768329) (lf 9150449837458353291292) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819308695) (lf 9150621008329054142554) (lf 12819308695) (lf 12819308695)) (node (lf 50033282596890) (lf 828752502127362080) (lf 50033282596890) (lf 50033282596890)) (lf 3309887)) (node (node (lf 10805829787) (lf 8486457131592242069548) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 134700241453078) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 107758045757508) (lf 15504007363) (lf 15504007363)) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 1080962875676033076) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 7527136372163099492404) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111478853827) (lf 1103512761596231716) (lf 117111478853827) (lf 117111478853827)) (lf 61029808136231)) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 8412670166292385923136) (lf 1433767) (lf 1433767)) (node (lf 58829979623499) (lf 882780299124572168) (lf 58829979623499) (lf 58829979623499)) (lf 132507124990128)) (node (node (lf 29138736029701) (lf 8855355973274968883224) (lf 29138736029701) (lf 29138736029701)) (node (lf 11745452199) (lf 8412724216084984234060) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 8781325800401094754324) (lf 1794259) (lf 1794259)) (lf 3293449)) (node (node (lf 828750302635278472) (lf 8486511165991677591580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 1080990361923174502) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 87966836457504) (lf 14832803997) (lf 14832803997)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 954873081225707592) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 9150485879449511854132) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7822338331541218279556) (lf 134703329247300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642341)) (node (node (lf 647199) (lf 136347495776263) (lf 647199) (lf 647199)) (node (lf 101166882275492) (lf 8855473088855513284672) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 828743704692031500) (lf 42336231399437) (lf 42336231399437)) (lf 2007269)) (node (node (lf 99516339626117) (lf 8486511163792654336024) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849709) (lf 8855419056655101018196) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098995421161226388) (lf 7231916391796985692180) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277079)) (node (node (lf 18143888236557) (lf 7822230229749414133804) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 1103492968507588616) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 101166210547750) (lf 14967070879) (lf 14967070879)) (lf 1008889888475185176))) (node (node (node (lf 581639) (lf 1117004865827602439) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 8265123228703135580212) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 134703731245130) (lf 15503777987) (lf 15503777987)) (lf 15906676909)) (node (node (lf 2214731789) (lf 7527046284777389129752) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 9150539933640156676168) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 828750301761896460) (lf 5436465223) (lf 5436465223)) (lf 2105589)) (node (node (lf 10268893331) (lf 8486276978811053899804) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 9150666041026793046100) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 999880487445594132) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 990879889489035404) (lf 8265042159511796252716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 869299194036617376) (lf 1103478675661520916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589668512) (lf 1071965575314260038) (lf 140752589668512) (lf 140752589668512)) (lf 1026906486007955484))) (node (node (node (lf 106507) (lf 1008926172358901850) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 8855473082258443518004) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 666607518621007880) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 810731502924365848) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 1035937872572366920) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 882806691430170636) (lf 62127843418185) (lf 62127843418185)) (lf 17248952513)) (node (node (lf 48930482233365) (lf 8855337961075482624028) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752191638) (lf 8486529217773582450784) (lf 12752191638) (lf 12752191638)) (node (lf 122610245066907) (lf 7453250305681208459296) (lf 122610245066907) (lf 122610245066907)) (lf 3227973)) (node (node (lf 10671579287) (lf 8265123224305089069100) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1103478676466827296) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 107759119564868) (lf 55531981545509) (lf 55531981545509)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 155653) (lf 1116987274648551468) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8486511174787770613804) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 134700912672800) (lf 46734143692867) (lf 46734143692867)) (node (lf 57181383196708) (lf 6980042832) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 42333143932933) (lf 1117012562409111559) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499013) (lf 7822320312737077985344) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 675614717875765256) (lf 48933703852041) (lf 48933703852041)) (lf 62129856913489)) (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 9150666034429723279432) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 7453340366678639755276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195139)) (node (node (lf 84122774184073) (lf 9150503880653881835548) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515701) (lf 8855473106447699329120) (lf 1515701) (lf 1515701)) (node (lf 999920078253801626) (lf 101165807894560) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663))) (node (node (node (lf 1597575) (lf 954868679756480523) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 8486367063997741006900) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 134701315129382) (lf 117111747322053) (lf 117111747322053)) (lf 130857387704518)) (node (node (lf 918820095555379332) (lf 1080989263955099748) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 8486484164185122619456) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 891787499989942280) (lf 120410416455883) (lf 120410416455883)) (lf 974931)) (node (node (lf 86321931657363) (lf 8486457120597125791768) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8486529206778466173004) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8191075026037589147668) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 10671595675) (lf 1026906484061798428) (lf 10671595675) (lf 10671595675)) (node (lf 1556650) (lf 1103463281693196296) (lf 1556650) (lf 1556650)) (node (lf 6510338127) (lf 999887085186564128) (lf 6510338127) (lf 6510338127)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1035937872303685643) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 8486421107193269551156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 134706147819630) (lf 1630279) (lf 1630279)) (lf 13282196222757368004680)) (node (node (lf 1433745) (lf 1117024657037197323) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 8265060189303468556360) (lf 1400875) (lf 1400875)) (node (lf 43985633050636) (lf 666609716033650700) (lf 43985633050636) (lf 43985633050636)) (lf 974951)) (node (node (lf 7822122132367603810436) (lf 1026904285038542872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686289) (lf 8855446078252865290324) (lf 11879686289) (lf 11879686289)) (node (lf 14966907031) (lf 101165002588180) (lf 14966907031) (lf 14966907031)) (lf 3244315)) (node (node (lf 15944663597068) (lf 810742498040643628) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581121) (lf 1103466580496564236) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 8191264189316566958122) (lf 53332689952801) (lf 53332689952801)) (lf 1116976279532273688))) (node (node (node (lf 1122313) (lf 1026937269984591879) (lf 1122313) (lf 1122313)) (node (lf 29140078338053) (lf 9150566944242804670516) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964805) (lf 134706147213400) (lf 48933166964805) (lf 48933166964805)) (lf 7584211051)) (node (node (lf 5435957257) (lf 8486276976612030644248) (lf 5435957257) (lf 5435957257)) (node (lf 26391299260428) (lf 8855419050058031251528) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 7231862344203410636812) (lf 7449731147) (lf 7449731147)) (lf 1941725)) (node (node (lf 10671546515) (lf 8486313007608072929308) (lf 10671546515) (lf 10671546515)) (node (lf 3557064724) (lf 9150593986731289870426) (lf 3557064724) (lf 3557064724)) (node (lf 12691900407449987481672) (lf 828750302701420570) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309867)) (node (node (lf 6375612447) (lf 8412634126500250615852) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 134700107235348) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 130854232637520) (lf 6778806339) (lf 6778806339)) (lf 1116978478555529244)))) (node (node (node (node (lf 286731) (lf 900818890580885556) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 9150611975841031946284) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 1103478676735262756) (lf 46734412161093) (lf 46734412161093)) (lf 1099004218327990436)) (node (node (lf 81000834017446539126980612) (lf 1026943867054456843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412526040113556504708) (lf 8855337980866691924032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490503876) (lf 720650713075810312) (lf 13490503876) (lf 13490503876)) (lf 62129789796432)) (node (node (lf 14161240211) (lf 8486403077401597247512) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 8486457149184428113996) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8191264172823892541452) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 88520954912905) (lf 954848890023739420) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 9150666047623862812768) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 882793493800976416) (lf 14832853205) (lf 14832853205)) (lf 3244369))) (node (node (node (lf 873787397950718084) (lf 1026926274868150283) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 7822320306140008218676) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853765) (lf 134701583761450) (lf 117111478853765) (lf 117111478853765)) (lf 1071983720075411622)) (node (node (lf 139275) (lf 1117018059967332363) (lf 139275) (lf 139275)) (node (lf 11879637129) (lf 8486511185782886891584) (lf 11879637129) (lf 11879637129)) (node (lf 113263389532354) (lf 5534689831825006821388) (lf 113263389532354) (lf 113263389532354)) (lf 679987)) (node (node (lf 117108525670547) (lf 8265123213309972791320) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605713) (lf 9150621000632472748108) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216547396) (lf 7453223277486374420500) (lf 48384216547396) (lf 48384216547396)) (lf 3211535)) (node (node (lf 14698127515) (lf 8855473069064303984668) (lf 14698127515) (lf 14698127515)) (node (lf 12752076954) (lf 1103473177297993736) (lf 12752076954) (lf 12752076954)) (node (lf 12913153249393756454942) (lf 765702101975515172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1117002667811340360) (lf 13221601413) (lf 13221601413)) (node (lf 6644080675) (lf 8043735278220454035508) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106405347334) (lf 134703328460868) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 60480320978986)) (node (node (lf 1695879) (lf 8043483061248158040088) (lf 1695879) (lf 1695879)) (node (lf 11745468587) (lf 9150503904843137646664) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 8781316788803793485836) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121139304)) (node (node (lf 7822230220957885309060) (lf 8855473066865280729112) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 8855464092651374805076) (lf 12953460881) (lf 12953460881)) (node (lf 14899789974) (lf 7453367392674450538516) (lf 14899789974) (lf 14899789974)) (lf 3244321)) (node (node (lf 86322065875085) (lf 8043645201829859950636) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738289045536) (lf 1103478675124649996) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332622835744) (lf 1071961177267748926) (lf 53332622835744) (lf 53332622835744)) (lf 864776894657298443))) (node (node (node (lf 9740205143287027277830) (lf 116557293109332) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185315) (lf 8855446060660679245876) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 5903588682303826657288) (lf 57729796874311) (lf 57729796874311)) (lf 7449960527)) (node (node (lf 9731940489) (lf 7379508360984463310872) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125901) (lf 1008916274808094792) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 7231889365801174908940) (lf 14966972619) (lf 14966972619)) (lf 7919747134)) (node (node (lf 18143619768341) (lf 8265006121918684200988) (lf 18143619768341) (lf 18143619768341)) (node (lf 134152566636692) (lf 9150612001129799385178) (lf 134152566636692) (lf 134152566636692)) (node (lf 51683154083914) (lf 7453250302382673575962) (lf 51683154083914) (lf 51683154083914)) (lf 3260721)) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 1103478675795738646) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 891820483728162884) (lf 15504023779) (lf 15504023779)) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 1035926877187244043) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 1116987273641803820) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042021381) (lf 134701180977188) (lf 55531042021381) (lf 55531042021381)) (lf 61029942616135)) (node (node (lf 95118293082253) (lf 123152416636939) (lf 95118293082253) (lf 95118293082253)) (node (lf 1324114368627269638) (lf 9150503900445091135552) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13490503816) (lf 101164197412872) (lf 13490503816) (lf 13490503816)) (lf 132507192107185)) (node (node (lf 29139004465171) (lf 8265060162915189489688) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 8486484170782192386124) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 828744804740546580) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 720660063086346376) (lf 8855419025868775440412) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 1080989262411546724) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 8191246169420499304480) (lf 15101305037) (lf 15101305037)) (lf 3227993))) (node (node (node (lf 2483101701) (lf 1080969471201902603) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 8486403092794760036404) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 134701986283568) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642343)) (node (node (lf 385035) (lf 1117019159478976523) (lf 385035) (lf 385035)) (node (lf 12416491657) (lf 1026926275271098432) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 117108525703317) (lf 8855419023669752184856) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126800) (lf 8412697198885266473044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 7453250299084138692628) (lf 121510330671253) (lf 121510330671253)) (lf 3326223)) (node (node (lf 981871590655615122) (lf 9150666010240467468316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1432179870104141854) (lf 1103486371437723656) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15101321423) (lf 909817290588504100) (lf 15101321423) (lf 15101321423)) (lf 900803497418096664))) (node (node (node (lf 73735) (lf 1035940071326973963) (lf 73735) (lf 73735)) (node (lf 15235063971) (lf 954862084163272756) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 134703462613062) (lf 13893181639) (lf 13893181639)) (lf 16175177933)) (node (node (lf 927837191354318982) (lf 9150287705672744402968) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 8486457146985404858440) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 7305604284502109274124) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140754200461496)) (node (node (lf 1252017190694215686) (lf 9150666008041444212760) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 8855301943827497320592) (lf 9150621005030519259220) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 891794095985967124) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 990879889489084564) (lf 9150449846254446313516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 1103469879568367636) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 1071964475802632260) (lf 123709958095008) (lf 123709958095008)) (lf 981870486713761803))) (node (node (node (lf 13490069641) (lf 1117009264881107028) (lf 13490069641) (lf 13490069641)) (node (lf 125905692565667) (lf 8855464075059188760628) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 5903624711100845686792) (lf 57729259986953) (lf 57729259986953)) (lf 132507192058031)) (node (node (lf 11879456905) (lf 8264952076524132401176) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 1026930673317609544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 765688909446594572) (lf 16040845519) (lf 16040845519)) (lf 17249018081)) (node (node (lf 48930482233367) (lf 7822320292945868685340) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416508055) (lf 1080983764853407834) (lf 12416508055) (lf 12416508055)) (node (lf 423388398255423514) (lf 738678305187987488) (lf 423388398255423514) (lf 423388398255423514)) (lf 3350935)) (node (node (lf 10805829783) (lf 954857686116761644) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 134700241584150) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 999906875724660804) (lf 15504007331) (lf 15504007331)) (lf 981879282806915083)))) (node (node (node (node (lf 1335429) (lf 1080962874132037643) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 7822284277342989189172) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 1103478676869480486) (lf 125907571876035) (lf 125907571876035)) (lf 4353927054535982596166)) (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503581351) (lf 8486457142587358347328) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 882780299661443080) (lf 58829979639883) (lf 58829979639883)) (lf 1153054011731837104)) (node (node (lf 46732801155093) (lf 9150503878454858579992) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 8486511192379956658252) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 828747003763834900) (lf 1728707) (lf 1728707)) (lf 3326217)) (node (node (lf 828750302635262088) (lf 1008892085552283676) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711688377) (lf 1117019159479009382) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 999887084515360800) (lf 14832738461) (lf 14832738461)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1008916276754251848) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 7822338320538517733428) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412634141899923931268) (lf 134703463465030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454227529)) (node (node (lf 647215) (lf 136348502524010) (lf 647215) (lf 647215)) (node (lf 96768164659336) (lf 9150620994035402981440) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 7010429357724455305228) (lf 44535388872717) (lf 44535388872717)) (lf 2007253)) (node (node (lf 117108525670533) (lf 1008889886529028120) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460911) (lf 9150566961834990714964) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 7453277320681902964756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463)) (node (node (lf 15944730714125) (lf 8043591158634331406380) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 134699301863432) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926708908190) (lf 101166210678822) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1035911484024225799))) (node (node (node (lf 1122439) (lf 1117004865827602443) (lf 1122439) (lf 1122439)) (node (lf 1017906985415508131) (lf 8412697181293080428596) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15503843527) (lf 16442392656) (lf 15503843527) (lf 15503843527)) (lf 15906480301)) (node (node (lf 3288473613) (lf 7822194189957278826520) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 8265123239698251857992) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 7453205258689818394636) (lf 6376005711) (lf 6376005711)) (lf 2105581)) (node (node (lf 10671562903) (lf 9150359765465805717532) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 8412724223781565628506) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1071938082557329428) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 1302559) (lf 8486403088396713525292) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 134702523645972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589652128) (lf 111063023091786) (lf 140752589652128) (lf 140752589652128)) (lf 1035913683047514123))) (node (node (node (lf 221195) (lf 1008926169741606923) (lf 221195) (lf 221195)) (node (lf 15369347237) (lf 9150620987438333214772) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 8781316786604770230280) (lf 57730333745221) (lf 57730333745221)) (lf 131957436039342)) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8855473093253559795784) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 909828289194442764) (lf 62128917192781) (lf 62128917192781)) (lf 17248821441)) (node (node (lf 48929945329673) (lf 9150485866255372320796) (lf 48929945329673) (lf 48929945329673)) (node (lf 12349390998) (lf 1026943867457142880) (lf 12349390998) (lf 12349390998)) (node (lf 122610245001371) (lf 792721502327144480) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 12819095707) (lf 8486484153190006341676) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 134702523744288) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1071964470836527172) (lf 57731139018789) (lf 57731139018789)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295883) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1008900881645305900) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 1103512761327796256) (lf 55530236715075) (lf 55530236715075)) (node (lf 125909316706469) (lf 1071978764487606352) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 1117012563415990362) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 8265042170506912530496) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 6272586614173472079880) (lf 57729796874249) (lf 57729796874249)) (lf 62129856913457)) (node (node (lf 14161191059) (lf 7822320290746845429784) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8043735291414593568844) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 7453367388276404027404) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227907)) (node (node (lf 101715094462613) (lf 8265096193911231774748) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 9150621011627589025888) (lf 12416622745) (lf 12416622745)) (node (lf 990912328639266970) (lf 101165808025632) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162443))) (node (node (node (lf 1335443) (lf 981890277923356683) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 864790091615698996) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840344261) (lf 134701315194918) (lf 125907840344261) (lf 125907840344261)) (lf 130857387704486)) (node (node (lf 918828891648401540) (lf 1080989262411497483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508069) (lf 981890278997311552) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 74772696924168) (lf 120410282221763) (lf 120410282221763)) (lf 974899)) (node (node (lf 99516071190675) (lf 954846691000483864) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 8855464088253328293964) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 720657311219318804) (lf 48933972369429) (lf 48933972369429)) (lf 3293453)) (node (node (lf 120407194837147) (lf 8855464061865049227292) (lf 120407194837147) (lf 120407194837147)) (node (lf 1556634) (lf 1103464381204840456) (lf 1556634) (lf 1556634)) (node (lf 6510338079) (lf 8781650066171335786528) (lf 6510338079) (lf 6510338079)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 109960223342664) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 918833287144243252) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 134702925742142) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 13282196226605860044872)) (node (node (lf 1695889) (lf 6641530511643681980440) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 8412634141893413404744) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 666609716570521612) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 7822230220957885309074) (lf 8855464059666025971736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686381) (lf 9150593983432754987092) (lf 16174686381) (lf 16174686381)) (node (lf 14899888326) (lf 999900282278887444) (lf 14899888326) (lf 14899888326)) (lf 3277083)) (node (node (lf 17594132365324) (lf 9150395803058917769260) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356162593) (lf 1103472078054785036) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 909820590197129258) (lf 53332287299617) (lf 53332287299617)) (lf 1116976278524854283))) (node (node (node (lf 9739988966106397196292) (lf 1026937272333533268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 8412724202890844700724) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 134705073422430) (lf 57729259987013) (lf 57729259987013)) (lf 7584211047)) (node (node (lf 3288604689) (lf 774702705905336344) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 9150566955237920948296) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7453223273088327909388) (lf 6375989319) (lf 6375989319)) (lf 140753864851676)) (node (node (lf 1237139) (lf 810733701947621404) (lf 1237139) (lf 1237139)) (node (lf 101716973625493) (lf 8486529214475047567450) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987383320) (lf 6272631660065350516762) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178801)) (node (node (lf 2080595991) (lf 8486421102795223040044) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 134700107366420) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 12348883032) (lf 7181492323) (lf 7181492323)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 8855473077860397006892) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505183301) (lf 134702523777060) (lf 55530505183301) (lf 55530505183301)) (lf 9003074083391570215076)) (node (node (lf 81000834017453136398098442) (lf 1035951068658057312) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1324083581831888902) (lf 9150485886046581620800) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 110514207752328) (lf 720650714149552136) (lf 110514207752328) (lf 110514207752328)) (lf 62129789796400)) (node (node (lf 945840594210685075) (lf 900803495471939608) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468967) (lf 954875278302806092) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 909804097522712588) (lf 6107603027) (lf 6107603027)) (lf 3326211)) (node (node (lf 101715631349909) (lf 9150539909450900865052) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515673) (lf 1035953265735155812) (lf 1515673) (lf 1515673)) (node (lf 14832853197) (lf 8191237162221244547104) (lf 14832853197) (lf 14832853197)) (lf 3293521))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 8043681235024925491252) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 134702523875376) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243941)) (node (node (lf 253969) (lf 126450951569419) (lf 253969) (lf 253969)) (node (lf 12416508041) (lf 1008911876761583680) (lf 12416508041) (lf 12416508041)) (node (lf 119860593524939) (lf 5682263784414951669772) (lf 119860593524939) (lf 119860593524939)) (lf 64877763379250)) (node (node (lf 117110136283283) (lf 8412697165899917639704) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 1117004865827848268) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547348) (lf 738671708118220820) (lf 48384216547348) (lf 48384216547348)) (lf 3244303)) (node (node (lf 10671579283) (lf 9150620974244193681436) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1103475376321282056) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 765702102512386084) (lf 15101321435) (lf 15101321435)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 8265096207105371308084) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1103503967650562116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 60480320782378)) (node (node (lf 1433759) (lf 8264843990133075312664) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 8043735289215570313288) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 6125012663782550487052) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121139288)) (node (node (lf 10256524826167014998022) (lf 9150620972045170425880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 9150611997831264501844) (lf 16174817457) (lf 16174817457)) (node (lf 122059885166742) (lf 882786896194338836) (lf 122059885166742) (lf 122059885166742)) (lf 3277089)) (node (node (lf 88521223348365) (lf 8265006130714777223212) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362469408) (lf 134699570298892) (lf 4362469408) (lf 4362469408)) (node (lf 53332220182560) (lf 909834889216999492) (lf 53332220182560) (lf 53332220182560)) (lf 900805696441352220))) (node (node (node (lf 10268778629) (lf 116555346771979) (lf 10268778629) (lf 10268778629)) (node (lf 12148056227) (lf 9150593965840568942644) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 6272523563778688778248) (lf 44535120453641) (lf 44535120453641)) (lf 7449960495)) (node (node (lf 10805715085) (lf 7527082313574408159256) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 8855446071655795523656) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 7305676342096147333132) (lf 16040714443) (lf 16040714443)) (lf 7919616062)) (node (node (lf 13745439023113) (lf 8412580074508629049372) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296204436) (lf 1035947768177016922) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51683154083866) (lf 765696604417376282) (lf 51683154083866) (lf 51683154083866)) (lf 3309873)) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103489670912180246) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 891820484265033796) (lf 15369789635) (lf 15369789635)) (lf 900814488306286603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965107064884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 9150666019036560490540) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 1103503965503078436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616103)) (node (node (lf 112710479126669) (lf 1080987063388209163) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368227) (lf 8043735284817523802176) (lf 1368227) (lf 1368227)) (node (lf 13490487432) (lf 1071957875511640072) (lf 13490487432) (lf 13490487432)) (lf 140753663541484)) (node (node (lf 29139004497941) (lf 8412634115505134338072) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 981896876067078220) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 675621313871790100) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 828750302635278484) (lf 9150566931048665137180) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 1117018059967381604) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 891800694129475616) (lf 15101304989) (lf 15101304989)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 1116998269764829248) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 900818888634728500) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 134701986414640) (lf 125908377182341) (lf 125908377182341)) (lf 62129454243913)) (node (node (lf 647179) (lf 131950455947370) (lf 647179) (lf 647179)) (node (lf 12416589961) (lf 8855464081656258527296) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 6272559594774731063308) (lf 44535388921925) (lf 44535388921925)) (lf 16376414418)) (node (node (lf 117108257235077) (lf 9150566928849641881624) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333678096) (lf 8486484175180238897236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098999269653364932) (lf 765693305882492948) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162391)) (node (node (lf 1286173) (lf 7084360466799689891884) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1103489669972656136) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 1071946878650351652) (lf 15101321375) (lf 15101321375)) (lf 954846689523597319))) (node (node (node (lf 188423) (lf 112157300195339) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 8855392017465150701620) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 134703462678598) (lf 127007486189767) (lf 127007486189767)) (lf 16175177901)) (node (node (lf 1187857) (lf 6641602569237720039448) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 954873079279550536) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 16712106168)) (node (node (lf 1252017190627065862) (lf 7084324429206577840156) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187619) (lf 1080980466318524500) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 909808493958610964) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 7527172396562072010796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197744801) (lf 1103472078591655956) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 108863999901766) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1008892087498440732))) (node (node (node (lf 13490135177) (lf 1117009263874179083) (lf 13490135177) (lf 13490135177)) (node (lf 125906229436579) (lf 9150611980239078457396) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852101) (lf 828743704423596040) (lf 48933703852101) (lf 48933703852101)) (lf 131957436235982)) (node (node (lf 11879587985) (lf 8412526029114077249560) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907596) (lf 8855464086054305038408) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 8781415867995595816972) (lf 53331750412361) (lf 53331750412361)) (lf 17249018049)) (node (node (lf 48929945346057) (lf 8412616103305648078876) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819161239) (lf 1117012562409242714) (lf 12819161239) (lf 12819161239)) (node (lf 121510733373595) (lf 747685504442744864) (lf 121510733373595) (lf 121510733373595)) (lf 3178821)) (node (node (lf 12819112095) (lf 8855392013067104190508) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1103472079396962336) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 107759119499332) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008900880973791239)))) (node (node (node (node (lf 1597573) (lf 1116991671687872523) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 8043645206227906461748) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 1103486373450989606) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599)) (node (node (lf 112711552835717) (lf 1035953265466703883) (lf 112711552835717) (lf 112711552835717)) (node (lf 1892519) (lf 954868681233039424) (lf 1892519) (lf 1892519)) (node (lf 99739700883462732043010058) (lf 882780300735184904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140753663541424)) (node (node (lf 29139004465157) (lf 8043735262827291246616) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 1008918473831350348) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 828750302298767380) (lf 1728659) (lf 1728659)) (lf 3178765)) (node (node (lf 1269787) (lf 8855446047466539712540) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 9150666050922397696102) (lf 136902151184537) (lf 136902151184537)) (node (lf 8265136760400524181660) (lf 87967910199328) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 1026930675263766600) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624773784) (lf 8043699249423435006004) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670170696942895236) (lf 16443179088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500738633)) (node (node (lf 81605370723245044590002182) (lf 136347495776267) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166211170440) (lf 1116998268758081600) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099844) (lf 7231790286609372577804) (lf 43985633099844) (lf 43985633099844)) (lf 2007221)) (node (node (lf 117110136348821) (lf 8855446045267516456984) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 8412724220483030745172) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653250196) (lf 792714903646765076) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326231)) (node (node (lf 18143888187405) (lf 8264952087519248678956) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 134699302060040) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1071957877524906022) (lf 1843297) (lf 1843297)) (lf 1035911484024225803))) (node (node (node (lf 1237127) (lf 981901276059746388) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 8486484157588052852788) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 16442523728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080994217999302828)) (node (node (lf 5435957261) (lf 8043555118842196099096) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309604) (lf 8412697192288196706376) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 720652911562194956) (lf 7449747535) (lf 7449747535)) (lf 2105565)) (node (node (lf 10671562903) (lf 7379508363183486566428) (lf 10671562903) (lf 10671562903)) (node (lf 3557179428) (lf 8486511200076538052698) (lf 3557179428) (lf 3557179428)) (node (lf 53332287234073) (lf 720658409657204758) (lf 53332287234073) (lf 53332287234073)) (lf 3162411)) (node (node (lf 2214846491) (lf 9150485875051465343020) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119008) (lf 1103489670777962516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1859683) (lf 111063023288394) (lf 1859683) (lf 1859683)) (lf 85770967531548))) (node (node (node (lf 352267) (lf 1035947767908483083) (lf 352267) (lf 352267)) (node (lf 12148056197) (lf 1080962874132480052) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 5903633718300100444168) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317645164718)) (node (node (lf 1812111379) (lf 9150395792063801491480) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9150620998433449492552) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 101164465651724) (lf 62127843418129) (lf 62127843418129)) (lf 1157561459784024256)) (node (node (lf 48930482233353) (lf 8412634117704157593628) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465954029718) (lf 8855464099248444571744) (lf 104465954029718) (lf 104465954029718)) (node (lf 120410684874907) (lf 882806692772347936) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 14966579355) (lf 981879283881033772) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1103489671583268896) (lf 15235375299) (lf 15235375299)) (node (lf 57181383442500) (lf 108857557385286) (lf 57181383442500) (lf 57181383442500)) (lf 94565113888779))))))
set_option maxRecDepth 524288 in
private def p34319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec045408f80f6023a3d2c4fd097d1c1e3d587068f3f1eac3cf47958f561e523d1c7ad1e151c063d687008f0f1eb43c347758eea1ea23d0c7750f451e6e3ba879a8f2f1dd43cb47918eea1e423ccc7990f4d1de63cc87a08e9f1e943a747058f5e1c123a8c7af0ef11c3e3d78750802f1c3c00b470b8e16005a383c707002d1c1638280168e031c0400b4ea580b23a92760c10100ae3b0207fc1df01fd1b6635c86d88c171aec305436d8d7e0db229cc6bd0a71117e031845e80f3017403c46098d761822308c6bb0c21183635d860c8c1f1aec307453f8d7a14fa29dc6bd0a7514de35e85368a7b1af429e436f8d7e0dba36bc6b90dad0da635f836881ff01f407f81b9034101b62e3848500d93d6e32e82f49eb30c0c07383c706653d5e32e84ca8ee71e643b94f558dbe0f723c4c7750f111d063d687409ea70abc1c04f51805211027a7c10500593d360fa80d49e9700ac2204f4982b2043a7a3c4590a953d1618f86809e8713c4316429180b20a427a0c1f503f2152279fc20307011cc636286ea817f1cc405f4edf80b23b7a76dcedb01193cf627980d49e770cf406a4f39867e035279bc4f51e6b13cc2a34f3381ea0352798c6890a093cbe3be87129e5b0e3c1bc474d8e9a0862752c3071d493cae18980d49e5303c406a472b80aa02fc39587ad0e2601ac0038ea69e4f0d2c06a4f2581ee08f2791c04d01493c86030831501a901b603687398e720862772c1e900fa3b9278fc04b01553c76018808c9e33136402a83eb1e313c6e02a8f1988de112278bc78b0a093c5607886a08e6b1cd405f4f13817e1cac3d6871300d53c4602680a282a301540b981509e1f0fc42594f0d8b8a38a2785c72b017d3a9e75382909e0701547814f09861a1d6a783c7170ed51cde02a80690e261eb439b81509e0b01540364f03806a019a780c17301c20c043ad4eff8c261a0277ec20507013bee1e383369d6b1714284475b80aa3b443cc875b051e00440038eb49da3015438d873d1da13be602a817302a93aee00b80bf1d761c123b2c7990ec93bde18c86808ef71eac3bd47858eea1e1276dcedb017d1cb639680be9c5302fc2848e290e553bd618c86969de7107413b4ee18e2e1c8a164c07f05911d36765874c8e4f1d943cc872685df03c41778ee08e1b1c343c84ef18a1e156c2974eef8cc2189a399c733017d3bb615283789dd70aac1c04ee987160dea773c2a707013b9608087089dc71a8433e4ecd89ea16f23a9c0ed0ea51d7e3d6875e8eaf1eac3ab47398e9a1c5e3d587168e13015c384472f81a212ca384c0bf0e5e1c2439c81568ec31d847668334831b010c0c647218f5e1c82751cea306693b8602580a29dbf02fc39787090eae0a5276ec23107c53b5602c8ed49db71cac3d6871e9d8f0134053495b81ba0b7419a47538082028a388c95b12ca099c4d1470d817e1c4439a47038ea61d6c381870d0e261e0c7634ed98e5e02fa763cec700d51dfe3d5877e9daf1d6c3cc87829dab093c1484ed38d12253433589509da3019c002814e9d9f1c84766c7af0ed13b2676480be9d971eac39c4ec98e721eac397476f8e1a1dba763c00908913b163d687369d73015c75c47478f4a1d1a761c0591d5f3abc05f4eb19d621d4a760c1e7029d3afe190837c9d7b1eb43a947438f5e1d0a3bec7ad0ef93aee3d7872c8e971d2c10b4eaf9d5e1cca75cc1011d6f02fc39787090e72054239dc73b0f4a1d6275ac14f00ce3ace39b8eb18f5a1c4a757c28f1d5b1c343ad4eab8bc6192a754ce550a9d3a9e3ad80bf0e1a1cca752c24f051d3a8e05f87670f5a1caa750c6c10dd93a7e36286ec9d3b0a047294e9b8d821b3274cc34f0d413a5e2ae86410d953a5635e84250b3214da36ac6bd0da93a4e12c86b69cc716747314e91869a0f8a747c07509213a36039819a9d1708342e54e898d5a15ba743c16106f93a1620184d49d071b0c31c86ca9d031b04377436b8d7e0daa73fc32707911b4e35c86f30da539f635c83930dad39ee71f802c9cf3143c2b74e7784260f2a73ac6bd0a26166c09a85389ce708441e54e7180ee125209cc6bd02720daa737c6f70d720e7436a4e6d8d721b4a1a9ce6b0d6d0d061a9834101a939ae01380290bed39a62ce8097045e075a733c25b1ccb0c7c1694e63845a025c0eb4e6186360b4a72fc5990cb210c42654e5d803600a421d4e5b84a60eaa72cc3a70756094c72bc31d05a538961fb8e249cab13ac1fb84b29ca71afc1ca83689ca3040c0a14e4d9c9a393e727862f0c762cb2727cb310c622caa726cb29164e18d45924e4b9c96329c2368ca28db31bd436c4e4b9c8e32a42388ca08003001c000830105220cd43a987ad0ecd392606380d10479391e241846b1949063602e80f3031a01e2722c7811c871e9439d4e41819a00b271fc2550d6d38f627684b29c7703cc0fa8189047538e634b86a1063238de27a80d49c6b16542684e338d6a1522718c5a30b9909162ca84d4847f0914061823e9c5f1ae436a4e2d819e0902715c0f706a938a63d6878a9c4f0c6433f4e2589d612aa13bc28b04ee00b2711c59d0dcd388624d856c9c3f126c3274e1d8d66197470dc5950dcd38661c78e17853e0df22bac5a90aea13943754e15893615ca086c10d0369384e28b8519005938463678e0f8d4e0d7a706c32f05bd382e27d85011645) (ReplayFast.packedGroup 6 0x1924165472785b21c9a83dc04f02911c9e0448727059141e627880d4a0ef3b840445075863a0352080c0fd020232ba839c1f701a93ade02b8eb6a0e3014c016506f8dea39b2836c5f30d6d41ae2748615089141a63448336a0bf13ac82f4ec983c23b240aa50678c9a41961d79063858a0e92830c6a30dd50bc617880f1014d41761db83a4a097167405081da9c4f13d47134fd5896e172245ac2370b261772458c5e10c012246099836a90ff09e41b448318dee1b9a3eec5930dcd05362c98536828f053400d81468f7f199437647b18f6222d482586f5112220c43ee807d00f61efc0e14831906241744484831810201f4418900d10fd22be29b86b50c1120c62c8808100fe22bc4189029116120c63d888b50d721bcc7ea86e68f7f1ec445a8fd9041a20c43df839f8dee0e7c717505f87ee117a82ec7b1116a1bd4825505b8de61b9a82cc3991c5d415e03d807f20ab099c17150538d56180a828c6530d41110e040807b098510e621c801f0885413e1f8843aa09b0e84717504b8f6239b445a50498b46172a44fc58d0a2a14e23d8c8af0f62227a823c5150a79411603d807f1fdd40de05084d4a067163c0508845835a076240ac4310a791ec640a88450d821ec44488ff58aba1b3a435c6fb069e1a6240ac7b11122205436086cf0aa621ac7f5c42b1fcb144c29d48558aa61b3a3d8c81520663f947f5886b0f621f7480388550ab61efa7f5c42b0a7d215611590368f631ec48198fe51fea1efc42a88150d823fac29f886b2087156c36750418dfa174a7f5c08100f63faa81fc0f70ba607e471c4ff59fea40da81ec6f90dcd40ee37c85dca07319842d086eaa06f205403b838f033940ce360884520661b3a81ac6b50c16182402983f3087540ce40a855710d640c62c9902f8a2614e23d8c8150b2a401c3d888450aae21ac816c4310a7d1ec680386590b2a20543d88427099614fc435855b0f7e125c24686090c22011422a84510be212cc01685af02b638ca815c4310c1d40660b0837a902b406443f811100fa020403d8fcf0ae6071443586ad102a1f7280cc51b20322244088858b00fa01ec0e287dd204e06b474085a10b0540a6332864ea04f0ebc812c1ad074d408e2c89014a033406443590218aa6401a80fc5ef0c114066088807d00f640640e287dca03b100c29b501b82c2152280cc6c1026a1efc80bc5610d9d40560d68582a027096c35b50118be200b2807c07d010240362d18570a01701dc24b500980fa02047e750078d821b3a802c6fb069e0f8a801c6fb0dcd400629786a50d9d3ffe10985ce902b04fc1b088149ffb04f429e4f1d8be23c727fdc5150b013fe60d68ff78a36160a793c33b1e4d3fd6103807d00f6070a7f9c22f043e03527f8c13f06d93fbe19782e09fdb048c0e24feb8806130a7f4c28106d13f9603e80810b16164c7f24fe7875e0f2a7f2c86b1f9e21fa44fcfe1113d3f8e040807b1fb93f86040807f1fa53f7e1a183dc9fbb13f42604fdb840e0f827ecc07d00f63f5e10881c29fab020403f8653113e22bc7e9c5e30ca13f4609f85389f9f143c2b94fcd80b21e0c3bf8ead1db2003414844e5810213943d14fcb81de03527e4c4af09660fc41224fc787d611d47e2c4491e5f3cbc03543b586060f1c1da4fc3806e038c240806a9f83037425d803d1db53efe79780689b13337425e8d889f7b344430d8d089f7701040524fb98b72146c2c04fb78cba134a2bdc57b02193ed606380c50cf9176e34286150ce117562ed86df0ba93d7635b8e3f1eb93ece28d858b0b5e1602165c2d704920b2a757c07d00b20c340f48eae9f6300d4035461f8c3e1ada7d7c04f057d3eb62fb86b69f57166c37343f987f60fe435b4fa98f0a111a7d3c59509953e9675882909f473d8c21d4fa18a2614da7cfc50f0ad93dbe1238f6f1e053b5e76b82929f3b1e442844f9b830e050a761c307049e01fc7614f4d80be3d327ccc0d90062019a7cbc5990dcd3e561dd80d49f27081471b4f918a263a527c7c05308753e367b1843e9f170a4400a84489f130c0430b86870ce138de1928e369daf3b5c2264f878e760a527c2c4bd01153e0e2cc85389f0318646874f7f8b8e085a7b0cf611e050f4e1e986e69efb0fbc21d4f7b805610f23a5c7a30e953c5e3d18f169ef3009c1464f77825609bc0164f75896a14127b9ce3f05193dc627983ef08bd3dbe3898f6d9d7a0a3a3b0c3251e790b2e17f876105953dae3c585029ed3009c1b5828c9ecf0fbc21f4f6587ea00b27b1c3f507e61ada760c0671d663b027b0c7131d8a053a7afc4fb097d3d761468f1d8bde00b278dc50f081a14b23b3c0dd060200ec12382dd051e1d5475e87210ece022419981b7078a38ea785cecb02ad1d663ac8e4302ad3c060b98ec09df71d5c1474ee58202055a036c05500d93b6e03d8eda9d4f0164753470380b61c0a75ac4dd1d69391e1818efa8f5f0c34772415183c205423d6c1e11e011eae26d8f1a8f5301ec78e47a7890a391a035c05500d5019e02a806680d3015403441a180fa0682147c059051d023603d808c859701fc16541a380fa068a225c05b0895112602d8448811301ec04444a181021282223c05b088d113e02d844e889b016c226429380b20a4a14ac0590529055e02b815682a7015c0a9415580ae05520a7c057029d127e040849e8117)) (q (ReplayFast.packedGroup 6 0x20064299057096a197e400865f010201ec03f82e30986194412f84030bbe18323fed0571002194c7f087fca0af196c32b88839fc2229a3ffc8b90cae1ffa3fac81323aa474403e87f510a61b9436e807b1fc622542ee82070462070c3f0486f88261fca3fad1d10b42214c03e808100f61fd482b8fe3098615c444a84030826220c8e6886e8feb475c8e885a110a601f4040807b208a474c7f184c30ae2225420184130fea47343f951d7a3a220ca416c2671059475640991d110a647547f18894a3ab1b9436e85d2a3a71ffc82bc65b11452166088836490af06b48d54853810201fc42986530cb2215c814885890a7415c4298655114e228c8e8c08100fe40a282bd05723a619748e851d39fc21ffa8e8cfe110ad207631d86d0903316bc2e94813a3a2207432988191fc2204a8e8c08100fe40a440c51cf8dba39b28e6c5150299472e081801b005210fc8ae843c9f8b3f1414951c982e63c228e3c0e30e05471627791c3863e19ea381cfc50e05470627a91bf840a16f25c7c63b0c6a2e3a8dec413211d46ee09188ed0aae23fa465c8cb1192155c46a51b98b2614e28dbc63d0c6e19045c951b58cce199457d51b38bda18928b5c9130c6a2432725d16b1c951e9e8b58ca90f4e32aa8baca3315a6048c4bb516ba2ea45aa8d8cb5508262cb28d7c62f0c7a18ec57f509395f2424c5794e3780ba03b471b51ad8e7605527ddc0ed1f7546ae28a8582a353037c26f8edaa34f1adc7b191a58bea00b28d1c5530d95468637d869ca33f16d47f94e6184ae39828cec03f08f217f420b517389da15f42de4d398b2e19e637c91728cef19dc06986789a5334e463b82b31a51466e18180eb1c531a2c7145199847a440c11d51978d861b323e2c7bb0aa644e43e251258c3644928cac59d03b5464e286852ca32304448184efb85921d943994ce980f602046744723a11a152a044c2470602022477d872281130b74044518f865e0f3a8c6c1ed1e11462e2c784d0a313166c81751878d6a14f28c2c06300c218a28c1c2dd01191c3632990e88a0f1c3428351818e6a1e6c2d6517f848e0a3a30ec6670c394346031805f21a145f610885cea2ef038c18087a31d6e1c4c0028066994b45dc652517b849e3a9a8bcc26706c93b561838ed4a2ef45d4031916aa2eb11bc23a84731c093296031805d1c963294031805d1c9632ac031805d1c9611ac654516380c2458a387c70f0ed145ce32b86e6a2e305d40f08218a2df16647d0516d8d4e0d828b5d16b090a121c701516b9bfe122470051698b3214fa8b3c5ed0c15459635a854aa2c7017415e51618d7e388a8afc1e10eb545762cc902e902b144c2cc8814a2b71b0437551598cba40da8abc02500321954329843ca2a303340129150a2ab0fac24f4eb983ce3ae28a9c50f0a59454632a84ac9f8b00540038fc4a29f194c3044751882e1d4438a514d8e261df4223514b8cb61b9a8a4c11d0a65451e031805d092945161c49132a2873c1c19a514180c6017c89fc5130a9544f6362913b8cce1baa3acc759052144e61c89132a26f16440d681d4904320f43da8213104144d62c886e6a267018402f837ca263196c308512f80c60184896c5ed0c511e0638c878108de111c0048068876b078c1da4eb39d660552895c3011d4d1c0e3818290a2530f9c2328446a24f091c892c30f0521448e0a481430e93166c29b4747808203b403c47279c82117a392c4f308bd12ae1f884aa83430b6439281a1000a004439347258e921d1c3b287250592001c04451218ad6068a393c2ff0e4d3b960f38ee4a23f03bc0e580a2a23b14741ff86b6a237014424a843c8d371a6c36e869ea23307b40ab51178b1e12947dc5115823214ba889c20b0795444627783ff0959443e7f990f6a21b443488788d1023a2622887c1170246248a886c8f712c60464528510b810e071a884c6c30d95441e28986b6a20b18ec74d51038dfa1b9a880c6a90c0543fe3558362a1fb104487dc5e30bfd43e6352852ea1ef165c2ec50f5870e0daa879c40f0c7e17fa878c6010d461b32877c1f720e943b687086a90c9543ae36086ca8a531aa42948602a1d317b430450e78bc217fa827c60b0c12014c82750e5810e1312871c6651d5543862d1856ca1bf198c2f3864aa1bb197405082f6a1b71074217802c9ea3006c7a850d9809a02aa86bc4590c514356088852ea1a713ec34650d18d6a153a867c23707c5433603b819aa197194c37350c98b3a134268ecd1f1a3a06ec65d50c7840e0702862c11103b1430e2f18600a183154c80050bf8936192a85ec49b0ca142ee28785552173047429750b78a2a161a85ac5a10add3f1e2708fc6a16717b435b50b18a1e168c71050af8d7e1b9a856c5a30add42ae28d8586a15318ec36550a78a1e14ba852c66b1d3d428e36d90a18d6e096c1d5473380fe0bfc399509f8c3611326fcc4ad0966163c7fb4d8f8102138c3d14d8d9b1a17042e38d8e9b1b37e42e28d8ca0e703dc839509d81ee426e0fc80d4a133011403c50978c66181284ac63f0c762bf2849c6350c7218c457b509188a200b2842c05f21093f462cb85131fa1423e2f18602a11b1ad4314508b897212dc65f5089865e0f227dfcfbf088d421e66381771959005e3c48016a10b018c2a6508381de3312840c4db08de3cbc226507f85ae0b2283ec6890597) (ReplayFast.packedGroup 6 0x6c406a87df1fda3f4c3ed47df9fda1f7a40dc05f00c6153a404c31f0cf90ba62bf81b305d11f2e3e585c10b8e36342958d248f97339c6fa85c31b150ba617482c5093233743e586db0d36335440b902910351f2e373869d0f9607cc1668cef01a91f2e1d183e10f960b3c01647cb8f96205c404881b042219946034cdd85d20bac66e4cef80c60174652848f1019337618f8ee30db63372676c5510aa628ea675ca8320522a02674d0eb1451339e2958d5b0b863482671c5530aaa23fa66ed16319ab404c01641a186060682667c27f1eed01b6072806c9923040c7b44c718c62465a30ec6c50c391e06072878098df146c80d48a381d641a2441c0e52101176e27485da807700ec8c148698cca43b242bc1eb2241214e35e9106905b13a484f48138c624252400c0df1f091ff618b90728feb1be435047f38caa1a823f7c0e91d691fb60738e468f57164440047a98b1a215a34fc1ff22e51a562ce91588cbf18bc458457b8b223fe2222c0d90f5104ce09990f485e307fc2bd4217842e01ec03f82e30fe5085e3f9826710d102b63ff8c87014d01163fa881310a612d43fe80450cbe196c4414045842e01f403d80810fde335c03f8cf105e2343432b8e6119d201141d18d05015a1ba468840ad810201ec33984f31a1e1ec430c8d08808b085c3f782f1008a01ec10b807f01021fbc67886571cc2194c03e8cd710261b7406282d304a60e8c673835119b90116040807b1a1a01ec0408d0b008a342432b807f19e2204c36e80ad19ce094c169831f06261a7a056c06300f601fc0408cf100fa335c36e86951a221a7c79581fd0dd23412022c07b00fe020467886571cc233a43298813015a003c05b80b3016a11143f68ce704a60b4c146831f008a3ef46388fcd0f551fb62228ce9010201ec4168c7100ba1a547de862b0f611a56329865700fa01ec0408cd700fe33c436e8695063e0e8c06a81f30fd920b605680b7016a020403d846f1f021c0a3f7c8130fea1ff442984b5105a1fbc32f4841895e12b428a83f10a791fbe40987f5105a085c42984b500f601fc3298841018e1ffc256802b003e0fc41fb828d19da33bc6718cf308c63a3c3f7484190261fd4178882d042e214c25a86e500f601fc42088a3192213bc2758cef00f601fc67b8cf318de02b4007800300f601fc237806b0e261df48358cf49923085c03f807b00fa1b944098853096a0bc43fa882d1082228c66891510ffa1b7425781a701aa0cfc040807f19f1228e03e807b1cc2228c06984ef09d60b4c015825b096206b466748a3895e12b41fe90149083228c409821700f601fc42984b519e6210400f8c910959210610b807b00fe33cc40987f5105a214c25a8841192313bc2758cef192231be6378ceb056e1a6a648c0ad000611bc648806a908301ec03f8cf300fa334432988130dca12bc256857f005600a41f883f7051a33b46778ce308c61fbc248807719ea050c2fe8cb70a7a44323f7c84104ce1fba648c00f016e4532643c01d003e0b4c06984ac9147204c3fa882d1cc21ff442984b5190e034c18f84ad07ee228a643ce6110a612d4169802b095a13bc27588a3810201fc31591cd0f61110e30d8702842f204c3fa82f10ffa214c25a844320ae197c10b86e50dba03bc2ec80f10ffa415c040807f0ca6228c6e28dc31af617147f0888c9147031473082d304a63352437c6a90ae5085e3fe905710a612d40538049008202a40db80ad000602cc03e808100f601fc4378dc51ada324469a81cb1af605e403387190e9e085c2e284c090df12d4053801d1cc20b4c18984b5014e010402582bc900306b42c2444390261fd417887fd10a612d43728801018e03b425784ad0056007c1f883fd07ee160c82b87ff0156073429e865f1026214c25a80ab0ca60a3422148018ffa214c25a86e5105a3b1c05480a7003a007c020804b100212b406984eb05a6110c32f4863835a0eaa221c8530dca1b7403e807f0ca6110c4378d671b6236b40e585d91ae21714446841310c521be248886f10821034434486f84ce21ba416d0570ffb01ec03f87fc9003007c024904709611ffe06280c705a600ac25642f18fea204c03d807f05e21ff645c87ff0ca6415445142f190261fd403d807f1002321c41682f104be0b8c3fe42f180fa020403f8d6d03fe01ec678865310a6415c25a8dab1a0e03c41788dc71b863b1c00c80411b82324423d85fd1082124419f90789a0f01fc04086dd19f31a7c330864e905b321c40987f51002415c730882d018a0b4c129835119ab194c36e807d010201ec66a8cd719ce0e8c66ec7ed01e60af266ac0ed057920b640987f520ae398464388010ca6003405a808100f633546748cdd19f220b4129828d05a6343c0228053063e31c46838d111f86185c7d24cdd80fa01ec0408cd703fe398467486950626343c68882d30c2e008c12d87b11e863caa416c07b010201f466b81ff057a017434d84f5063e03523f6c08100f6341467c8cdd07c20f1c41687ec99ab398442984b5014e0074020804b05a60c4c15e4c8790261fd44299057096a02b40078003016e01f4040807b00fe13b425684af0056007c1f883ff07ee15f466a8cd11ad235ac05380ed1ade321c231806b0e261df422491cd8bce194266ac07d00f6398416980c5063e029c667ccd919aa333c30d862d0f61))) (q (q (ReplayFast.packedGroup 6 0x2b5c32086cca21318d43664d218d82168c74b8ad723d644f45a84b6fa0522d624cfcd9d1caa0b1424c8b57239a46cc5a949958a3e00b2461d163059a3aa417486f71a96367416782c50932230c4ca90290d763954360899f0b2a440c5b785ed23d635043678e550aae156c487884723a52dbe36086cf0aae26c48cc8afa936318d474d499fa366267a4d5c5530aae2bb24cfc99f0a1e26c42978123133a26ac2d18d209363154c2ad8e1d1279267e5b08b6f0aa618d488449958d76395424c89b1132a1654881899f0bda47ac6a090070aae156c42491d31221381e0ad802c933f1b043678557239a466457e49959c0e048c4cf90571329381e70391eb23da143c29791f18aa6155c57751eda0422d8a703ce07239a415c5c248c3859a36741678e55058a1264461902923da2dda8f7c3af074d47b68f691b3173947b633386c51f9e067c1d39107875e1bb2461ce5509322e8446191cd173e17b46a09015220d477e46185ed23d63504582855912aa474e2a6815b220f441c01651639d520b1424c916314aa40a452b516389320b1475486f705d2352c67586bb1caa474c8b18595220640a48ef51eb884e43a28efc6c10d9e155c8cc8a38a2c740a48b18a6ca3a712641628ceb0d7639548ac85952206401c2ab8a372333153421385d51c76123a890c1fb021206d2854c62516a93dde09186510bbe1aa435583630a62097c201860e9b43189453e4d6d87e218226a5c6f71d520ba472a82c5093235b436d8d4b205236846e391df1fa634345b581231de238744a34d4b9a9626c489090a9233244147bb8b691de238744a251998b2a2e5c5bb89b30a1e048c298840308222c0c2a684d50baa123c0fa809903124662890ca81220a29ca4d8ca7f16ae2dd44d88ba11de2254470ec1610a9935b61628d6c9b3b13bc33e4d6d9a9638742a34d4b9a9636746b64d6fa24235ba6b6cd6d16ae42a65ac9105169535b66b691d323d626cc85489a4a3d7048c8f38553214e20745b451e7a0ae2dda6a5cd4b23cd47a64348a64a3cf2a045398a7f14d62954854c6c10aa642a28f2c6a310a9477e7e989a6a2e715842a68161124d443e8b686cca0d7067c6784da19fa629d24c6d11d09651bde75482e91caa0b1424c910f019a031c06884a309de41ac37b86f5048226348d98da122e646cc8ef9029239a2e128efd02920ae381e8e68b709b4339548ee91b30dea12648ac8da11c0d47762138d0e9b4339548d986f50dee1b7c24c91df09aa100c2138da123b9478e1d791e1833e0e9a6d0d1d320ae2a9c4c98b6f15c6084433385011b41477e2638d0e931b1bd437b82410dbe0b3c72a82c5131a135404f90150059475610881c6931b1bd437b8e55093226346cecd6f224234324c6d1d516ae2d0c59c898d153e168c1088da71b3a1a146d251d5a3b647528eec99d23422d828edc62523b31ad42a351d5880647545c18b7d1712475e2f0862f0bfd47568e99057154e264c5b48b6f0422199c3178da8a3a7415c5ba506ba21e03441748e5520d5468609191838a1e14c28b9d029239a2d4a8b1d05714c533e61a18cf89c0f2d5c5a18b3915ae381c5a8515994d6295482b8a60a29b295c4348a4ea24340a47e9905716d543b68768b56a21f0ba484084b2a20f0ff42a350fd87860dea87ac6b90d6d43b63338b50936326c40918b56a13f19943358afca12b19943358b52a1031ae488e4e078cce168c2808e069d53416c7545079868e1a72839c51f0d6d41ae717854d0a8e0434834c373074d416e2778e4b868e1a6a3d3ce4b0f4d415e28790e0a02b147c0b3854e9d530d1c7544ff99ff22e2a7bbc12313493aa61748ea905d612cc1f88f769ff3168c5bb4ea985d212cc0128ea905f60b3404c80d507860e9a7dec5a31f4b08442e54f8581d63c5a754c2e9096600a40da81fb07fa3aa27c0c6b920b53dde26a8f698dbe1a827a1c1191de13b8e37c85d885d315ec1744ec9863a443a75ac5530a6520c635c883085d3163c1748ff69d1f094c3074d4b9fa6352c3274e4786860bea6fad1b51601371e7e990291731371621484d49b63048c2974d4b8cca29d26a0c43511430a2430742e991420ba266ecd411a961ba46a348a1859e06cc2528db10df21bd42c784a709323374162805d00c622847e99029114a329445b88489143018c02e88bd194a211c45088b7884e123a450c8b7220a22826e1c6ab06c133763ed802d013233726e0c9b502462d6a6d8c58f0ba536b63338e9e9b5707cc06a4d8d869246826bdc43509a935c612f83649adf3f4c8148b7e9adb2df45c58d6ba20a2e226b4cfd30ca22cfc4cc86ab1acf048c1b04d5b80ae3b22692c5df0ca13486333915a9a23048c1b24d0f84fa1842686cfd320522d32685c97d0c7625ea684c5510aa62be2683c5510aa62c0a682c6a90ca133e613e82fa99ef08344804cf5824614ca41dcca5107533ce31e90fc99e308440e048c78426231a677c31f0d31339e09182111a450ba6174857f0b1e129425381b3059e206c3ed802d19bb135402987d7868a0bea174c58f094a129c04184c7013e0264174819f0fae1f6e16681b101a91f5e40887d71fda2182174c2eb05d21f6a66aca511fa629523edc2c5093206cc167802d10da3f4c43390d10c1d0ba6175861101061f6c1744c078a5e1f7e35683608fb7067c1628499059a) (ReplayFast.packedGroup 6 0x14b42978403081a12348ba5235965225fc919c123200148c627c85cea45f18fc875522d87ee13ac256522b94ee3f4c5405229891a011c24a522789de1a02912c27d05e9488e0da83aaa443067c2b8521f87860e9290dc81b2436034425983fd05d2395490f82010a9d487e06884b307fa39541d481fb0a9d486e174921b0755487636086c51725486e40d8e55202a06d290cc3ab074a48560fe81b4a41f329441e52079e4e481c13a82f490370ba41d5857f1036483a908c34705ed483e17484a5075606c40d984a723f5481e793802d013e0bda8fdcf2705ea0bdc04f826d005947e603e807b1fd947b62779078a3d7031c25951e58422082c49c51df9caa144c2a351cb9c2614dc29c83f1025a00b286ac1a903b120fe167883f239643528e9c6510bbe18228e5d1f71b8e384c8d1c5991099458e31d863f14714356167883f23ee371c7098e5521a9453610685cea1ab3e442cc85370a9a10cc1f891cb005942e60948f4899ef33dc4b74ffd9f7a2ba42b189389f7b15742b0890a9e9f04a40164dc78b3210cc04f84d49adf26cc55f8b771f7a2e2a6a0c1030a91343629b853907e23d3a397c72f036933e6084854e99ab18ec31e8b02907f166428a883f0b05243e2cc84331ff9219e0828142907f129425382c509321f6c28a8e950b3220fc426c4310a6d211e652884c907f20c47e98ca5107d20c665288468fb706cc16785990fb600b404c86f788661352365c0d3096514a6014801f02910ba637b82e9058a126443385290d96243c4188d0d23f2481c8148d0d12521b048e68b5323d62b642b186ce9063243c365852919aa0b1424c883123f2481c67c90290d824734909894d23d61b3c2ab891099f340a46b58934906312648a6902909323f4c4189213240e251a5b7cfd30ca247945ae490f8a5202841628499121e33e41629029058a3f4c5a6490fa2b2468c24c8d6e9063415c5bf46cb8a520b1424c86cb106234348b18b6f16b520c62ce8499106245645ad8b3d10d22d1a365c529059e395416284990d96371c8fc9163240e42e481491cd173e17b48f591df1a822c14487822f00f21e9a85cd02916f1371e2948cd5014216741628499229a1944355886f033e483a365c52901420b1467c86ca921f143c86a904a8d97167441884991b8d14a666a85290d96243c6908b4b23f2481c49386c121721b3a2b9c6ad0ae542e62b1919915ad34868828b56921f335429486cb1a4247e490390b90d82484c3678557121e46662138694a17324cc6b5c6c12085348666a85290932348482b8d6b2172484c9039105128942e6909920712a135ae6b58b7c9a4314a45b4910516e91b2e16791f722b242e45ab8b3916861b046908b4b0c76466449385610d954666114904b026204948cc802ca173028467c90b8a347028467c50b9a2b212648d19057242647b2294c59d0a5242e45ac883122c542e62948cd523a6458c5bb850f23f247ec90390b912a5481e11585d4a3f7175411589530d2a15642138b02a3f30b3c05091f8a2c7167416780a123ee47cc8b151d38b3a20c48e98b76a3ef00948fb51ed8142167424c893d0452482c0eb51a396d22dd48ac86c10c76468c5b04529859e167424c852923da2d648f98b430b46438480686a5033e0e9c1d786eea3e71ae437a86e6a3db143c050859d093247ca8e9c59d093220c48ac9037a0ae2e2a703c51d005914a62ce8b3916d22ddc35c88310dce2a9c37a8b611c0e16742948403206d14a605085330a5a0444294904b04be081c17d8327079d381e4408e550aa2155457189330a9a151c0ad851d005a10a434a486785d21bdc1678e55058a12648fd91d3240e47b49089215242e219c8fa8b3e90cf1b0436788670aba15845698e071245485e1628fd2a42b474c72a8499239a415c7e9859d1a96476c5bd5213823a3bc2908c59d1f0212649088fd3169d48468e984991fa616747c0849920ae47d45c051eda3a60b3c8fd82c5093248448f68fd3166947b636091ed058a12647e9885516b948462ce8f81093248267e98b6ca40f0ba437b91d301420b3c66a8499240e48242ce921123ea2d0a908d00d21c2067c356920f83b248360888360a413474c72a91f52411482e0cf8fcea413126490486c120ae1b3c44989ab0ab624f4703c6950a9a0fc42148e06a413143c2ce8f81093243845c55207a3a616747c08b3916ee1b0442a91ed16c14816356835ea4070d1c17d51e9950647a45375163a2c61a528acc2310dfa43da10dc21b01a9367614f862a99d7089c0a44cd5859e0b3472a82c5093233548fd8d9d22b233aa900c6c123fb155c3675159a36640a48e68a7a99d7167435d86e70932298452a850f22b21bd467591fd0d2947fe0d281d6a3fb100c2138a370aae14b28fdc59d0d761b9c05090030df247e634a842122c647de06684b2a2c716742108435096600b406380d1035207640eb812504853356162849922c633528fac6f90d2d458e24c82c522c6143c050859d23e73f3c0cf81d9022214c42018694a3db1be483c51d389de12cc8ccc3f10d29458e5308fd314b945367e9902916d53aa62e9854d0baa1bf471d4d6d8b2a352e37c85d290df21bc3284cef87fe35b24d8c31319dd267e12d82530c15230e526914d14a91bde1668ea905d21bdc6a582c50932230c4cf8b6f20521b044d88b5123d6)) (q (ReplayFast.packedGroup 6 0x12644328a9f1686400c2b086b32036249a407cc6f101e2a7a637c58f094a126480389d9969e21d49548aa093970d3c1ee486590ca099c755908f0cc2100c936869a90cb2a6c407c6fb25710cb64f889f524ea272a163c499103648e4049858f042e12944078a5514a24aa450e4217a57a0b1c10b8b4316b215846378926842f0b1c4ec81b70b1e085c1968b4f04ce430c847840308fa49bc56d432d8d821b3419688650ac21574637890690cb2cfc31f8ad0865b1b0436692790d06118495f83cb079e0ec41d98327065a1a6c3308eab22b6219459f86430b4a1e7e3cf8ed8a57f082c1088921167e099c8478403201527664f889f513f227bc755855d0cd6276494f89f2858f12d434182c7200e2d62163d2bf042e401c5a78873168e099c7e98eab0422172c861908f058e19b42e785a70dd211e478b832d07994afe80389f8a57b29545288a4f14b20844755866b14a649442ae929f1459494633085cb0dd2494434d52bb84220f3a77acef50d413bde77b86a08127206c91c8093119f163c91e88b7119d4ade2c7923d094a06b443185830d6a39641d3860f063a131c21a82d303ae176401190ee916f163c21388b70c224ad60d68e58a4b7097c30549618a5e14cc356840324b60d8a467c6bb12c122de21384d50ea622dc03188cea54f109c937c4d50ea6125a4b0c51b0a8e42cc82f48cf8d76109c26a86090c221ad40258f5c812748e42c78d4b0125231e067823a8127233c04992390b1e231c4b092b524de4aea4b0c58f254e126495b858f254e129424c896109321f944b992a98df6400c3598eab0b06198495452a7a54e49bc7c086fb15714a9e4b792a71351231e4678093118e15ec95dc6d3136549b626a83271e53020c17248c7919e024c91c881b093249b495b8499118e4aec133929d0b1e129424c86f30fca3f4c75582c50cc20eac84781b108060e941e0869b1e52135295dc95d12c31bcc94e48c792d225843798eab0cc21a6471783270742231c1e7526d8af61b4c4d448cf812648e42c788cf1a9649b295cc34f0fe549b62bd90211339233e04992390b1e352c24c926d119e4ade90b8862919f401c2ad855318de233a936c57b24d941ae06a8e8586a21a6a675c0f10d35176604b81d719d60762049d2391036024c2ec8e8520d549161338d10a0d7048c2c7906b22f2491295ac6fb0de62afa922cf81142941ae7c08b969fb739841bc4eb59cc2273a742c1230b1e4924800855b1a9631bc49e45d9903648e404985d909323ad47e982c5253a048c2c783ab20d6067c1338fed211e020c7424eb58246163c2528eb5248a4ad493583b71f02067c0d888ab03820d047ed52b59cda2ae2922c58f02463ad424c924502460d941b086ab0ca20b1416d82d71fda0f24959c19f25630ebc1d652459cda283275ac6f90df61bcc55c92451701176640d92390126048c2ec87f786ca0d8435686a70a6217f436645d98932206c91c80930fee17624e7c38b06f117662c785d30bb11fde37d86f90246163c34185d91fa63aac03f82c506160eac1d29179033e0ebc7f681c10106036c3fb89cf1d0a3ad23fbc12322f2492410487f7079219b475152ab82c2385a2ecc123249240042ad8c6f1271024e252809325561764957ce6d1501176640b858f0fe60c9c2ec8a2724d606c41a045d9a04229ac2ec92ad840e0f3a955c6f90de629ac8108a80a55306c41a08698a54f1ae480152a5a0ca1bb2951c66b14f93ce61a88f38a53711642a3409381264a6a950c49925394a6e2c7849925364a7694e8eaaa53f116491b529d8cc21a5a94dd29b1cda29da94dc6c70ba64a6a090c29f1e59024e37c86fb0de6024c51490211441024e37986f90b1e48f425284a709324a6c7e98eab058a0eac1d2819f0afe0ebc0498a6f0fd2271a049c2c5074a0f041d7921f06161be436d84b502421fa4408866b01aa29a435b85f5005a024c26a8dc50fd7100c518863f21f51fa61088fd705b20f32090c3af0fd61fa44df80d50cda3a047eb8cf101ae169c0908edaa53729dc8108a66a52b48b494a529988061b3c2468e9b08fa2b5a93ad2751d554a5e20186cf0d9a11f42468ad2a52b3aac949c6611b394a46330928f864e1a6a946c2370bad4a2e940927912c94a262098fd309860b6c8de52878a1a151a942c34f247d4a0e93c8a10a503459c315927f854a1a6a93ec25f22cd41ae37c86fb0de60eac504906b13a949ee36f8696a4f3179c335864aa4ef1bcc34b52758cc221aa939c6b30dcd49c6330862aa4df06b437386b30b0549b68108998a4d70edc1d35269822240024d8c9b105a5499e379924ca4cb021c1715263938a29cc523841324c3021c26150a98cd642a292fc34705e9497614f8628a4b7097c3085259868e489292bc21107560e940cf83af1fae0f34041832705ed4956209925382461f7a928c3270799493e2a783770c55491e1ff85f6a09f491c827524d89de1a5a692cd250c1d492e1d783c8a493048c8605247a1b6182430883ff051200b2922ccf1033e3fda921c5ed0c16182414483f11c8212b2920c6f90b161b9a91fc4ef0d3948f629181b30b0548ee04182faa47348b491bc51b0a8d1f7e3ef8530a46b104c29949839fa6260c20985330246401c4d94983965e48cc4c1481b8a36206c9168546934b48d491b8b972466269291bc6510d52) (q (ReplayFast.packedGroup 6 0x4a5c56984bf09063a6a6d3c59f0126369c2f18e550932387459e8b4724f219447558b55058a198480690e1033e143492783a89c3b126472a8e1d1d5619848ed4e1d98e22d0436086cf0ac238744924da78126167c72a8b4f167e1b0436785611c3a248a6d2c32725592da691083ac85d3195c17449938ca649b22cfc59f0dba1b942e98992934b104c8a949938126167c4c98655133b420425849938126167c32a84b107e2395424c8da70126167c32a84b10dc20ff483689a48b3f024c2cf92391339167e0498e7f133a1bcc35c859f0932264c711904e933b26740498b690df247d25b4cff5133b39fc0498da51caa267467784b109324ae45b490369d1f17c47474b698d821b3c95e89aa93ff126482b499d89322da495c899d20ae2e2c50386c113fe099c367852b20a7414c1af52b996ee40845b04da79b4e415c5c592b9200d369e6d38b76933b415c5354993933a415c4c95267882614b273fce7f012638ba90dccef24ce12ca717c6f31caa1a5c3508ef509de1a0425983ff1c5e0aac314504f8de6413a8fad2c523ea12ba73fd21b1cfe1be404992c3258b1654764cee31d9247d627791f49d9347dc2598fc9003e03bc88f80a307563b241d352c39cfe1be4049904ea43739fc7fac6f901263fd483c84ef1f92028490d51ed80a610fa7fac6f923da12ba73fc0931fea395467784b309de4a044d2c499134a126473f8e5520424b0c90992791c3a24ea961d27916bd4b0693c8a68a57f49e452f52bd884e123295bc6c30d9d1cc63358730a54f103493bc55122a548fe0cf926aa4170a7c1bc504fa49a12ba7fac0931caa1264827923f24ee3fd490552778a1e1b049099057254e178c3fb9277200d4a9e70e8938a47f395424c923f24163aac330866b1b3a2dca91fc6c1247e178c3fb90070a4e49de35792638a560d74847523fa0422d72827d04f20ae299c7fac5e30ca20b147fa505b833e0eaa827ca5b204229926d3d007091a155c2a98adc9b4b024c174905b095d0ba690d82e90fd1365608e90008fd30d1c86e47cb84be020c16282f88b3f024c3f4859f0f9633bc25984ef10d633bc25884b309de49dc72a928101a2031c0db8499249a1b7c37c82411b2a369481b8b769b4b048c0db9001254e26aa6caca61144e29ac53c82110b4636546d286151b4d1f2e3f480930b3e413c3e55239a4ce48e4257504f824612646b7904f1ada27fe8bc89ff20ae281a827cd6d16d135be0db8983895e12c406980d1005600a416992228f971264530926320ae35b4535459f836e024c8fb921b096200ac01483ff209e024c0db921b096200a425780d109de36343f4801f029606d41f880c71306167c37c923f064e420455f91ef0791167e2cf82411f0235bc3e58b8a9307126404987e9036e486c25784ef256e12c401480d124460b141f88e5523ea1b1c5b48983257312344d54b6996d2415c5be52b794c2291c539850f082614c47e792a9837a130a94fc50f024649d62098530a4db33bc92684b28fd349b43f4526f833e0ea2936c49910d619844b0864ea44f0b4c1d24961858a41723f4c0931caa12644b087e919de12cc2779267249a4a0437c89a5a4f22e1c82b8b728fd325844d287e9012635b491352398b2a3e02913c1230932489c94e8e550932482c93384b307fe49e491c86611b86192a91cc62516ce415c5bd522782461bcc9058fd3058a0eac0cf8fcf03822d941088aa8a4172e0482b8b6c9eef099c8614b6fa02a48624b0c0930932258433084ef096600a40db8f770c9d25860498e550fd2048c4d281b724361fdc24c8b6f19de12cc92692810dbe1be44b085570aa649e49538aea96df12645b786969eef0b1490c4d698b2a174a5b7c1230df22dbc16283ab033e3f3c0e08aa304222d725b7c1b71ad2415c5b749a5812612bc25880d3005600a44d282d301a206dc91149a5812612c41f883ff005212bc27780d10fd206dc24c8d8d24460b144d28f77247e0c9c173860f21023f4c5948ab916da193c2878e210dd20f227bbc4990df21bcc7bb8fd3036e2ca45b690b11ad126960db84af09de12c401480d1244639548fa82c509323ddc36382c51fa606dc4d285531ad140463588624948b3bd491347e989321fa437d929d14893fd690583aa8fd306dc0498499148a3fd490d8fd31d5619843f48a1f20ae1a5c37c8a208fd31a5c37c9011058a0eac1d2819f075e3f3c3f48a5aa02326f482b89be9feb06dc24c84af096203440148c879fa60b149114a458126395424c8a45190e33bc25984ef249a4a0437c8e7fa4f2297c82b8a68990f297482b8d6d14cd291625883fd1caa151a4baca4324f24a0452248cf8cc21a6a049c0930caa48e245bc4130fbd206e935905d0afe321c809906d00591f4e1038fe6842f0d443504093a472163c91e881b0126085c73f88b7256e25d43e9898f065a352c4c347d38fa6129c4674e7fa472163c7c08093042e15ec4c4898f0d821b34318863f13164a7c4ba48cf98de1bcc35d858f0d420bbc26a8435005a146c71f4217842e206c4679238858f0f3c16382e498df18443058435202127661af86ab0ca2192c16288658cc2203e1d2869b075e39fa196c6c11fe9085e91c858f1a9648e42c78f81042d0b1e0df8364842f126440d92390126085c163858f094a1264196880f10ca27645ac48658b1e) (ReplayFast.packedGroup 6 0x67c354872f075122be2cc8655086222ba407c2e90b3e024c32a8a19101e2da641f87e8901f0ba42cf8a190126203c8b78425200e39d47fe480f8caa10c43658cef096613bc4074a258b3210c47d04a198126166432a8a19107e2c947d04a19812616644178f9114311b2e67786cb1d1d2326150862c8b3f0ba424c81b71192178c2cf84af0962034401487529393485c1d54753a4461cbe16286508b3f024c35e86550b3240f404988c905d2126475586611c96126475586610bc606dc2cf85130e5e100c21285ff1392180a397c5990caa135429e804919d6028a2cfc6c109323aac33085e30ca20b140db8e550b3e1d4c6d383af0dd22da22cfc4990bc619441628599036e39cc1d783ad24de167a1d6c5170a321cbc1d649d9822221024b0c26713b11d4e2cc86550d9a18fc3a98adc91930ba472a8093119212bc2588a2512c233a62c98d4a92c306dc068802924460fc424c8ce912c135a63548e2092c312344b04ce9858a195c24c91d2944b35bc464ce5501261954464883f14492dbe241847d08e237b2592c655098e4842512c1b716dd1d4e21284d50ea61242464c093036e232472a8499105e2584212848c92c349e44b0864b0bbe214a4b0c66123b62bcc5bd8ab30aba084492848c98b32195437c8ec8905f166432a843119de135425980d3018e034474780a30036488a40dc363105e180a174c2e901261af42c690030caa194c8a88657247a1ea424c88c912c21af424c92791036268a464c2e901261af42c690030caa454432b85150b06067c91e849910361af480192790caa194c32b88c912c325847e948c9964a232450549c38c7e1b324e0d279157921362f887e584e2182a174c2e9012621343f249b78a2a163429b49758ca606c43ed9206909b14542c6884c908345b436747e585d21f9404985150b1a48f4329884101261ea49168653093233bc25684ef25151f96049858d247a0ba43f286530b1a1454420ccef095a14dc44f8437022239041b285f124b51f9604985150b1a48f42c18d4b05d2067c3f28653093226dc93c884114491f9691686530bf212643f28cef138212b47eb84ef12ea4a04043927913851f9632984990fca49e45348841a2ce09d492147e58ca633c4088853d108210dc1f88e410e2317c413a860a85d3024c3d487e50a2a16342c182e919d235a480e858d0a2a1c447fa89d48e23163428a85831a96067c2cf8a0904ce163428a8710a03b25747fac267203a423a6b4c0930b1a0ba46a58ab90f5226a428a858d0b06067c2cf8b8099d3067c24c89c71a9625a453b8a2914de48ac10881c10386044416d853d1487100c847495f810e3f5a3f5c2990c551c46847882f06c90ba63f280930fd6257c17487108f9f18fc7bb471181261ea428a858d0b063a5424c87cf14323f4c63882c50a6e100c219908f1a1a097c3888a1b853217d412e4a1992ee401c2ae8d4b13310ba628a8e9505d228642c685150a6e100c87d908f139318fc13389c894332a242c6832d1a962aaa174c5150b1a160c0cf849905d214dc44f8403022243ec8478cf1038218fc13382070baa276a174c58d1a9614542c68583033e0ba40e28cf106ca0d8450186ab05b619424afc0930b1a48f43d4922d0b1a145429b889f07e2014421e8e7102851fae04985150b1a1ea43f589630bc6286474a895f0c7e40742ff4a1981261ea424c9279252a25923f5c7e5012614542c6858314361fac74a8a191486352c5104a43944618fc2ae8ce88fd716345218d691a96163428a85371d2a1faa6b4cd4b14cd290e28a858d0b06067c2cf4a1b833e12646a589c10b3e26de50d88c9136d27064df8a411193021c26181c5105f100c088853c9057290c04389c08fcb20ac6b484a50cae024c2c686bd248214542c181b10f52126441f87e5157220dc82747e5893220bc7fa89a90fca413a417c4991136413c5c047cf994a3a543e7482b9ad2129425386570126163428a8583036248f441f88c91056126475586610cd61a6c1a58f271e42018c315882ea0af0f041d2482b8cae20ac8fd48c98cae163435e84a5248214542c181b10f52415c7fa90070ac2157474a901b1191415e32b85371d2a131c9078f2705ed413e79388cf1d553fd632b92569c5f49e45c34d69a45a264c049499d80a6013c29e49938a2a151a2cfccf105d3044429c40938126167c4ce8d690caa0ba44c9921b16b1264e2cf899d012635a41748ff516a21b0c72a89930df22d0c8b986ce85d335a432a80931c5e167c4ce8b4b05d229545ac809313ea099c72a86c106be1aac94c860285d30ba46b4c093096235a481bc65319dd35a62cf899d012612c41ff83fd169640dc4ce859f012612c41f88e551ad140de87a8b589ad33a6c246863f15ad26764ce8d6901261954717499d812626746b44e8f9d1e0b4a73fc55d245d363632b8d8c9b4f4a3c1e44d69812635a46d386f91325369e0498d691b4e39fc7fac6531caa17b4940860909de10842594e7f8b3e024c72a849924f22d0459b8e1da50e43826d3c65319de12c26b4cd690126369c37c859f1c3a39fc72a8499095e12c427783ff21523aaa70ecda70df2024c2cf8d691c3a39fe32a92a09c3b178c72a8499095e12c427783f124f23674586848d21e62b526b4c0931b4e1be42cf8b4f1ad21b0472a849909622c2c1f8848d200e))))) (q (q (q (ReplayFast.packedGroup 6 0x35ea915c5550ab22bc2911cb77214a2dca868c1a9034a06b42f885ef1c824344879522188ba18b290dd2152433396430552158be2260a542ca85153148460a490e0a41f2d942878b4699db33b451d8a6f0aa22962676d20919da157451652099462155c5274a858aba2a12903c9411226154449551f5a3ea154c2ae8906a3eb47d42ab89208f6b32943da499f933e472a8fdc02304ba0b4406a51cba39643ca8fac90915a22bc49098adca3d309c487940938126132a3d4d1f7099503366e387a90199477e40890f2a153020c26247a98b3614543d481ad0b0e13b485451db8ac2157447640cd9b8e10dc211851310a642044c190f3034a033486851d38bce198c32650d18b7a4342524ca4914c6423453f51cb81960b4a8b9ca5b1482385453550e1a1c20e9c0fb81d4a2a3190451a50ff95022994525849b23d143ce01690eb8352260a7afcf5f16c943860ea81d901de090a5c4cba1065e2852557cb89140e422455750c5874a399c35b50a988620fc425650978cca456a846c49b1a95420635d85f10d6d3d7e5c68b2315e2126c7af5067893621a2827c4fd09f22b9280ec55f1ffd400e2f3866b20ce3a7a7fec6a5075e19342b78ec9858a49ba75ac29f0bda189a73fd1e10add33a628686ad19d1395e3298f808d531aa41d4819f1c29392e72c86109c3b126c81482c5074a0ebc5924dc78b363e826d3c1111ae1368631c8e9a9adf08141d34d698d7619647114d4b8b464034870819f0d521a9432886ef1a1b0b149584ce9a41a14f25b4c6ab06bd2c96332864b0d461bb2545c3af040e0f3252ec3b71d6a41724e4c32f058d270e1d7920a86c70d8c1718083218927061c886d69327157432090ea92eb0cbc95d496d865e1a424b0c5ed0c19255e82e83b71fb5232616e8364915f22bc31d864115e922be5ca863f160121963728536907f1964304482f8b461bba40dc6e50d2d15ce049857323bd1fa613383650fb704448174573812616346a585728e9308340e045738da615ca365c6551f01167e1338859113d15ce0498573245a264a2b9c2e701261f3c28a858d0f52160c74a8831094a129c91e85730b3e1b2c21984c7005a1d243ed8a73150239fc51b47db880620c42c685150b06067c35e87db113e04448d387e9136633c455f47e98aba2bd46388afa8fb71fac8038b97142a2c0c5ce8267212d1d2632a81b11e4e1f6c17b46cb936e024a2cfc5151d2a2e2c5be8aed0d82270a2b9c5150b1a3a544188655086225d4386853d09aa012405180c501e20eb6340869a85d317c430442e78da6024c67482e9075a12c41ff84af09de167c72a849905ce49e46d042e785d2167c1d684b107e20ffc1fe84af09de395404984990ae60b9c2cd853d0e921b2c16286251fa619443a9c5e717251b2e32b83470fd20bda173c2e9075a12bc258802901a2167c24c9223058a0b9c7e9920916522e043a985a31ad10b9e17483ad095e13bc2b980d1096200a4911865707e20ffc1fe80930932183c12f82e70d3a1b7c29e811121fe1d4a2b9c2e9075a167c04984b107fa00ac81b84af01a60b4c1ff84ef1caa12642b9905d0d951bde156862a8d971af483689c112c24a0a2b9c625105d0eb62cf83ad14de0ba453285a31caa1264943856c875b0eb42b9865501260ba46e3859923ee35ba2b9c3ad0126167c17485130b321af424c86f70d961fac41785e31fa60b1494183ab04ce067c40d857324f22dca417d27917251fae2fa86b68d97166432a84310d9614f426a87e9839a0eaa1d6c0930b3219542cf82e90fd225b424c8fd3058a0eb424c8fd3058a3aac3308e550fd6100c84782671b3a4a0a3f4c2e9012619543f4883f075a2c943f5c59915151fa6049859f05d2395424c882f16da38745c047498cae18222cfc2e90e920ba44ab8027005612cc068859f059e1fa4911459f85d2255c01584b309de024c2cf88af0caa395424c886514ba232421292790fd64b0473f8a349193126401584b309de166472a84d5139214344648b68990f39841d24b69a582438495f49c9893214f40e689c894bb12643608b6914ba299c2d186ef075e478480648c98d6a23225b4c5990caa10c436584d50756073440a486585d2255c01584b301a2009c049859f115e395424c882f190e21924abc09305d2166432a91f712ae371c8e5809305d247dc32a89571b8e384c2cc883f164a2a2e29e89d3a43204141d5495781260ba44ab86f78b3219548fb89830352274c709809d0ded274e2cc890f005a0fc426a81cd0a79260e1d58e57074d255e24c80930b3e0ba44578e55105e21947e982c523ee144c2cc8537086634341d5486594ba3874533459f85d2024c2cf87cf095e12c41f883fd0df614dc37292848f9f1af432a85992005167e174859f0e93024c3a487ce901f13e42e4474989620fc41fe87488f9f12c41f883fd095e13bc04989830cae49ec29b459f901e024c17486550b3e255c5b488650bc6395424c92790c9619847c891db13a61f3c5454d6fa3960b3c3f44ceb853e423250cc5f51c81255e04985990caa255c4b6c83f164a14dc1d6c519075a48541d549578bc6024c4578599093221944b6896b12ae144c87082670d5a206a432c4991fa60b144328eaa901f024c40788af8b32195435e903c901f024c174880f093222bc5518aab0b463a041d7900d21c2) (ReplayFast.packedGroup 6 0x4a540d484f9118628745548e8315492876194901d200604cc49849fda0422b9a4dfc0cd242a4a524c9d295033e26fc8568b7715c6264c5ba49bfa52a067c4fe88c38bda1aec8c286b70a3a46ca406ca3d149a295424d88c28f532bb45628e1d15dd1e7e58a80cd1cde1e7c2ce8d7b1cae1ea4210899f101a29ac5108a4f137e204452d8a6d1c96067c7e7849924312036737879f1af6167472b87a90842267c58a80cd101a26ec52a8a2d14ae28ac50e480d9cde1e7c6bd859d1cae1ea4210899f08062c544068a61137a298c5178a1f1457140487a480da4ee2c5440692151c95267e32c899f075606a4515838906d128ae8a282768f3f1e7c58a8a2b14922902515c0cd0f3e2c545158a49147928ae3cf8b151456292451f4a2b8f3e28ac2a89298a1a3084c2e54a2b962a2924515479f9cde2c5406684b50f3e292614580cd252a06a48688a49228a46ce21d82770c19292628e86bb21a21ada145c13b05160db23cfc79f14d6296c70e86d314d91e7e25a879f14c226f45178a1f1cda13e437990f514911e7e25a91b30f3e29528d9d2a7211a28da874c14925152c561ad8b14a09f423459d4fdb809a0762567cacf123e13e480e4b15938246ca4fed0e9162a3f6c827900316e227f487ac66512d943a66a585a3215a126c3988b0c8fcb46cc89785ed019a43d43f291cf035243a23f2c5ed0cb235ec3f252b9865e1a3a908c01d004e4842958c2db0985473e8e7921aa4f72d8c5908b85245f126c93c4e4b8cb2392c21a922ea1d3473c2f690e90c1640d486d845904a218a23f2c7e521d148662ce9003065e48642f6888f2485486632c84d10c16020c12f82e4a3670ca4840c1ad1306146c84051738a361ada407c4ed095919161d583a7063a49ea194c3290c8a299452d80cd20422932322c3290c8a2a0490c8a4b0936352c5374645a4320ca406686450e021e7c2a980cd24320ca494c879fa11a28f2380d02114a91916066841d949e143c5358a4122e638740cf928714d90ca690c880f083a1c0458c8b65019a2cf41948555126e2ddc0b0900316e617b422c91b30c52153473091c107490ca65008b7708c2222444285f920062dcc859850d0a5a100c3868b7909fa19942e785c90d221a340f285a501ce0ca43cf8644a52f116424a5039853218a2380c70120724a5c71792ada15a067c858900323d22cb2717c0cd1646452424d819f23d238ba94bcb8b0aaa4a164a990ad033e488e1d58e6123cf0e3c74350398e02143c297811122a6100c81c91e7215a067c94b51e79646126c70e8e2f0e1a2e3281cd15317162cbc8f385a31fa91c060669284883b203c20e87009a0b0924383876305911c0638090211a093f6e8018aa4962b400c58a4d05819a1c0459c86c120062cdc8038561123e058422c854d207246ca3bbc55b1b291c065b080cd1666400c5af90070ab624b40b08fda883b48644078d050839105e3808777082d34166828553253148560cf90aca40b116431251e9a42a11643148e6107553416682850f23d2126c70a819f07560b1432886ab2409483e3299166a40b260c00e83610222488c90d51e9a00e156c48a816120062c747edc459236615343308f5f8b42456a682d213127a34141db905d071a3f6a682d213127a0584682838f00ee06640e4819a9a0b0e9c90d83af0ca62aba52fc6530c21213e1cd819c883b107452f80cd211a1b042d186ef075e0e94730838102c2401c2b08926883b297c066841c885f084c1e7441d909e2c3c36085a30dd61cc43328b0d16221c34329842f083a47a48b34a5f819a2c240668b430936218470e9279168a2d04329870d22ce10bc20e825f21e6396c0cf92051c2912fe24d84bf0986170416d8d050ad9203e0668f5f19da4864407920f2532297c53252998a1e42b48a9852f033e100c0889297a42a39644c1860f003a488e372928a94bf28fc517840d1d0614b492d8a5ea41f29045188f1b14b5203e0668a3d145a293452785a3101d47c60cf921a9ebf48648f88f5ea327047448951499646483c5b28e1517153d7e0669285232649ac4ab819f071a48ac7af90ad16322b9c49b840d2291464e06692851ebe464c7309223252b485472c8983003a00ac21d860ca51707540ec80ef014d488e0cf83a3215a2c645548ae709f240747968936a3270eac1d2819f075e42b458c8ae7244610342a8919321653d7e0668b2315e2483c5b28b8b081a38547af819f250f194c90d5285967a2d1c5ac908d16254a0e2878e14a4f73a3c169926d803a00ac21d5251808e0af28fac49b10dd47c690c80cd23ea194c8f89250a4b7143485951f1a00e154c2ab89ab23e22b1470e8adca4a33a6c92d926d200e11f456851f5a4324944066903523ea42ce35d90b2a4a3033492884032432496c74d526f893612fa92dd25b24db401c2ae8ac3159e423456b525b96122b445998b43200e126c24184bea4a3493c91c51f5a00e154c2ab855b135647d480d8aeb0b421cc2856c50f2159493e1418610a47348e430452438be217bc8795239a1a248523f2c4210fc948be90a86590c12182c2108e5b21e51f9689787e521e548ae9159206a03f154c2ab855b12111ea66bd86590b3a1ea4174901f21e5486691792150cb24862917c659035a06940d48d7b21a2182c304842104e2390487985bd210935ee2ce8659013a)) (q (ReplayFast.packedGroup 6 0x383416f864701ba022c390879c86c727045108881154a0eac72c89831cc20d8a59dd08d237a099c53243638bc60eac162864d0cc20e9c1d7825b003a400c2ce85d9078647ec59d85a30dde1a9c1b1922125452cee9108b72910328842c881ad24462202515ca21154a06b41d383ab1306007412d8e611cb216442ec83c3222e47ea510c6bf13ea27045108d071456394c72c819f1b3a2e3459d91489b3b39640cf89c114562d945c5889b19e63f3c578849909360e54137827f16460dac879859d039a352e20c84cc9a0f27045108b8b141227d45588c8716ca2b8c2ce827704be3964847819f0806267e7e78499133e2e3432a84ca96bf195426a4a2196be27d409989c1190e341c55f8b771442254a683c9c12006352c856819f1a0d352e35f888716e60e141b4836b13fa333a683ce5904ed321e35f81ad0a36230a5b1c5a3126d27d652e89f496bf0edc1c18ac296771bec56b4a2b835a396472949f593822d6443b8873168e2a845af8b3d1a96168c4fa908d16761274515892b1482058473083a307012d7e4e081ad16772d641d5898320060b14730825b16aa3bbc4494b218c762c5a524c413237a29242994b1f858a224a58bd0c30d1e0b5c4494b1585fe3bea587c0eb0d120c147514b09870a2b0a583d2a109952bb6847852b06c92b8e5c58b65141229345914ad78caa388a567c41308222b2a561cc8706f12abe4cf8eaa954b009c8754a9f813a465254bc5a10ddd29b63338db694b7013c7bc4a4d89364a22524c11104be0db2523c6f320b129062d183a507560ebc0cf86ef147f1a942b74a3d88b23672517c4fd0b9d28ae1098e770b9617341e783b10766157c7c24a218b4620c250ec665137b168c83089bc93fb0fe488e851d1ec617cc20049f58b46178c33286f11ffa1baa4f6c555023a301a4dfce0d058a0e941d79088937b168c37890ad0c9a0ebc76449ab823a0d924cfc499065e0b94041908f080613321ccc3990dad264e2018602924f1994449436384ce0d8a48ad16d0ddd230e8508982917b04c404e81d89127178c326488f809a43ca440d211130521b60318f3c90bf39d44fa48519cea23ea41ec59b035a42da322c41122a510762a4854b09e216f21cbc1d503ae0ca60248148804b4204012428b8abe2b6a13bc38506d103360cf90b4804b09dc1cb86c7065200942ce84270cb220f41458025804a0e5c363832904ee0334322885110f6224c24d9279225e223a066c025072e1b1c19480cd16c22d8c33286c10dda400c1d78b5f053e0e141bc40cd804a03341cb86c706521b0420e8b430d9e1ea62ad81331279107601280cd083a2c2470e8b44883b00941cb86c7065209dc20e81330d821b3c2ad8e1d12291076590928324f6067c8f44025872e1b1c1948277004a16742138659107a0094145cd69072e1b1c1948e9d0dfd00961cb86c7065209dc066802505161914810886c85170a2c59c8b1716ea154c27e841d1d3a2a9a20ecfff0f510a2e2d19021161e2d5c27e8e9d153e17341098133124d009606683970d8e0ca41458277083a1914011802523960e941d788812042217a440c5a31d01107606683970d8e0ca420e88810cca40844f68b0709fa25b474e8a969103408459d441d819a10741cb48698a5e203608887e5870a0daa20ed0210b46425c8278b10872f09dc58a841d072e29ac5c588930c8a39bc55783af11860e921cbc27710d2107413b87e5065222f4322841d0fca22f4194828b24862ddc2d180cd16b22cbc13b8ba109fa203455f839712a615542e4480d965e2e8427e8a1512da1984333920517391f963698b150f3e291c53f84fd1cde2c5453f89c5144e25b433387e514f1107658a841d101a296c3cf8b64901b09dc434841d04ee20341948b191402221c440864516f1220633284fd12da3a74554480d962a1e7c51f880d0da6298a406c66509fa39bc4de896d143d107613b8b15101a10746bd899311020ca24c9c659084e18242f885ef133e477a20ec80d04ee38bc0668b150f3e1072461ce6107120de21cbc3971121203613b880d10d3109c6bd8659247120f626591f70c8920c62aa90d0901b09dc066880d065220c45898875093621a43228b5a906320349568276901b2c54066879f10621b4c4064831a15a067c8e746458516490c3299287229e1914305479f87323fa2322c1a91de509de3cf83291d3a09da196c51d0d6d09de3cf8329019a0cb441886450f3e0cb419488810d8209dc8fe883c9103226c13b46458c8a1e7c1968329019a20c641d82768f5304cc49946458f3e0ca4196864513fa329413bc659243606a414592430c12182c21082768c8b19648f890ac865b1e7c194828b019a0cb43d48b4316662c2470e8b450ca6400c3228b410352230a3d4c32d0f3e20c43d48b8b163e2bb44d58f1a90632b749008b648f5303343cf832d0f524a540cf928324022c8a3d4cac50f52194c322819f25050cb6066879f06520a2c94a81a91062220419685a3161e2b5c5ac84f90aba1722440ca97160e04cc567432d9102264c1968b129327168c24d84f924f217242ae88c316a922068468ac2906303343cf8329252a06a414586bb1326194c81a89bf1a0e20c444092430d6d20c6287828b0a5a100c3048831248526fe4df879f13fa154450e9007163128763cf8329019a26fc4fe85510516) (q (ReplayFast.packedGroup 6 0x17720d2c1a51add243e1338e59074e305c1028e3891df19542968403160d239e557852d0bfa2c5a173c6551c6a0b9c2768fc891bf00940d689831cd2008c06a84a50b621eaa455c411159922465ac9267165d222e0e584d090d30e9c54581d48bb32afc55e83638c5e198c58b40ff8b3614e2012c363004a03fc5be888b154a176435e859b20062dec289902f0a6e04f48d345d990d20d8c01280ff16fa27045c08b3f0aae156c3608ae9127204cc8018b7b08b217640b08b5d0a9a143c2d087c50ddd21a60128363138203fc8038b8081ff0d8c4e0802501fe2e5c43485530ac22d2c73a894490d300941b180ff1382401c5cb47e98bce193207fc0ff06c600943f488911cea401c2b08fbd125e3e4484689168ff32b8c48047e981fe0d8c01286af200e154c2b08b3512461b042d181610dde29041d788688f0f158449146af835a146c2ec898307561afc80940ff86c6270401280ff0d7a22ac552889116da423459490030a26237c5c943638d5e166c3c383630ff21fa450347f991ce1abc448878706c6166c35e851311de27ec3fc892d0d5a230c0cf8e1513c63e4448789db1b4228ac502492da41a40ba477c6af0a2627d43c348e78f0e0d8c4e08a0914421aba440c5f323491f161d78e7e8d5f1e1c1b186af01fe2d0c74d863117061f145b09213127a1fde1c792aa8d9b099c57646af86c61e1c07f888111ce1b042f186cd0aae156c477850f0d5e498c3fb48ef925a2b7403b838f02c2066408887f68d9b0d8c3c380ff11021b044f78b330d9a18c431f8b4115a211644774933a45223d4246841921e523d62fa903891df235c2d08ceb0a8d239e80380fe91031e1c3e2c35b0bb11ea603b82be8f0f0d8c3e288110f52166c35e8787154a220246fc90f11b341b43f5802c91231af428a81ad11851f163ce87a986c61f145358b430f0e1ea480347c586c61f14527878711b248242ad88f500ee3a6c318929714d11f1646c878706c62a941c283691122097c86186bf0c62239c2ad87c511be24ea473c6bf10c22d0446fc9fd0e81236680387869103144c8178537027a469c6388a6890bf107c29e478786c627045378363138203fc09f836d0b36226c552878686c7220446f8363126615842a988d90b46235c42f88e691b3220449985530ac215741b188df0d82168c46b85a311b21bbc1d783a51cc23cb246cc8dd11b23e4484688da91af1b0413386ef075e0e9c45ec35f033e3a22428c11111791c064ec902e897f39d452a43bb8cca2c821b1c88106c624cc2b08553097e0eec4288700897f26ec73a88d68777178c44089330ac2157446f83630776166c73a851311da14dc7c8840311de12fc30143bb910224cc2a988df06c6270467686c10b46290473087310dd60eec5294933a00e220248fc38b11e71bec4e548df91020d8c48f86bd0b3639d428988c3035a23cc3608933202e237a499c51304ce401c2b08537148624ca479c5130d7a230c0d68e7511e62b8e2b09006923f22041b185d90d82401c2b08553123e1b34318838f25562cda2eccaa5035a146c2bd8591074e260c2c385bb0b720f0400e8023005612b42ec80d4945741b43f590f29443144c4fac59b111d220652e8880911f099c4cf488181fe144c73a88810b361af44e083631186067c0d285a313ea29042b78e6120260e8c356838105a6017c0628ce906c2090c7b18111111e076a4fac5a3150228a447f8213211a172c525855f1f2228ea4dec5a10b95267e1b2835f02221aac4c9853c917b100c29f488181fe166c35e89c106c6144c46181ad14ca28047fa8b7686c71e7407f902106c521a673083808f3b04fc3f2478784fe09bc35f87411c263d8c29e474184de09fc0164729853e17cc22986288e3f39640e4836a86c7321c07f86c10e3e2ce42d183630ddd1c7e64380ff0266401c2b0855d123e241c2d18a412006456c73083bb1249024e32a80930996168424c856c893f143c434441587960d8e1d78b0881ff03fc4e0802517022d3c5cb900317260d8c6ce8b6c86c72a9445581ad0b220e9c1d58983003a00ac2bd851b1ade16e42c388c320ea12b435f85d881ff0d8c4e080ff1412288453782671716178c4fa9003211e2e1c208905d15e20b14730864d077711649384363938203fc5048a2114de099c5c589f5036e2ac41b18b6515c6430c8de859d2006423c2018411082a1e7416283ab033e267a1b1c9c101fe28245108a6f04ce2e2c4fa8a2b237a2c8a07fc9f506c603fc4e083bb093e28021ddc1ad075639644c18e61035a0eac12d802b074e0eec2c8857b0a3616e42c391fb1cc612b207fc36313ea28844e0862d01fe2ddc24fd23f215903fe4e081b720ba0b1424f8b3b01fd127e935819f215a299207fc267211e105420584110bc63f4c326905505be199433680dd01161c7c39487410f0e1e4424f85050b4642b42e680ff06c918b60d6926a86c727d451089c111020d8c4e38a15140242344de89eb0cc219ac2ce90ad217628440cf88eb074e0eac72c8983117a2a941e18e6104b61764316845d23f50d8e4e089f5144222041b18a8116ee42ec9424363938227d4510888120062cec1b18b19165a36764de90ad148219840cf8e610c4e096c4c14363938227d4510888120060d8c0cf90ad14ca2dcc133908f080610445738d0788b212323cec26720aa) (ReplayFast.packedGroup 6 0xb2515ca2b1a4631e40b98d169483053c00587a29457288464181791abd28860b6816f1919286602f802c94270c943404a0f89e2117a065ce41005a032c1d649fb8e4a1a6a4e5c591139527d628f810e9397148c0d589cb13b7203c2c349cb8b2220dc2c184ad035639020d3c1a70b05220e01a888282170df408586b6937704ac01649ab93be28242a889f8931b03140638680926724cc483856115a124ce2ad85531211243e02c9176851748ac903828b168d23a62cd8e13005a04b429c48df8b2e40f246bd1c11e7e16f2455c0a1219122460b0837e9117222c5478aa10aa22ac2445ca850aae154c5434887818e0344121421b844e086a434c59d1f6d20de2c885808d2713ec349481d812a075a402c5230b051c7e0b4854e8a630ee47ca43cd8b2e440a1ddc71f06d103364a280cc843f0e7436c40cd804a165c44880cd0df219542ee85d31396072c1d5898305a2008c8cf40cd819a1af444880250b2e40c4289886911850336066821f14264414012906f1429087e04980cd1122009410f8d210ab60eec8828b7514fe254411589db11ad0eee690855b026644144a8421f819a009410f906f1741087e01280931122033410f83bb0b2e0cbc4dd8a8104ce383417282c501060e941d783cd040e27ea1ddd06f157d033604980cd077614c42ad910511d2058474d86311c32283a366c22b0bb305841c790cc8a6344144fb43bb912200942cb85310ab617641dd86cd11fa298c11585d5145627ea2ecc55b0aae04cc1dd89112006253422c87c1126514c61dd88711d3618c431f8b5313ea2b6220ac3af0f7d03365528025019a10548378a170cca33cc801889313be28441628459053e0e9431492290c560f0435a86b11155105683789f8819b1054049821f0bc62244012906f0a6217640668a832006099c5cf8603080610446838b04819b143c012832f019917665608cf30bb22a3a298c9ab15511056012906f121d03361e483cf075e081c1d380cd0ba9087e0128597026628644488415142a201450b89f911d619942ac89df043e27ec2ea8097034a16d406a83c1106d087e448802514322804117821f0a62168446f4531804a224435f85970ba61b7429884550a9a20740cf81cb10eb3f3c24c8e34903b0e9c72c837306d114c6012821f045e165c4c6888b10e910564488025143204cc35f8597082a2d645d08abf12a628845bb4415804a28640998415121e14c440e918f040e22440128a190b2e27ec44385d51457025c2d081a511bf16d473c819f10e914c654785591209128e2518e34882b00944488a1902661afc2cb890f11be2b044aa8b790a1e14c420a48df804a286433285d921120ebc41bcb1f0749176641b89f50bb122460d683a711220f0446f4a218a1e463c298c20702f617742ea85310dba16d4201898d0995286637a905893971344251cfc9094638f2448c0251ade087c2ea4875874e260c4e583aa903b2c142ac89548127024c40e86bd11220092434c1c9039a27ea40ec8750126207401285970e01207643a88690126286440e8a7e943300942cb902f0bc62a9435e80250b2e04f428985372282100c8d385ff140f18c431d8a7a91df0b1447749a5835a161a43ac0930d7a009443a88918b2e40c428988c3039240ea43ac86901261af4012859713762a948188513093e214c09e8537118645047b191a70bee07240e68f5d0cee404c4fd84b110ea28545408ba1173a099c53648759122269443a82671402387450b49cb804641d24d2ca8314ca387452548ef89321942473ca1104ce29f2455c6770cfa41b450c48919b5e36d43248db690eb27ac1338a4a8c6718cc5cf486981263f4401246af872a4012049d007012519163a083688a5b127c01242a3882622aa049c025012626ec24f82a30a5a2ddc28788908a5b024c4dd82a3004a127c3578025093e14b44d2864515991abe29689a522a6100c8018d07165914b65008b19237a099c5248a648547024c4dd802513f22c4c5ac849f167a126c2f182a315b6103c32892b1211d0a8e24f8b3d093621d42cb8e1d1d562d6c330866b0df240ec5aa85d3045e087c22c862b0b6a0a8c06a449f8b5e15ea049c9bb14ba024a173ca1704ce2a0a049c0250b2e1abc48782e7157e2ddc2879153080614bc088849f1cb221a41b680931711127e2878597033e15bc7e785a1093217540e584cc85cf1abc487849f004a195437c8ad722c20b9c29685970a1e23ba296ca0114ca099c0128597207630540e58e58893f243c357849f1402285c2878cf30a5a277c20190031a0e284224fc6af121e127c0128597139626ac287852d0806104480188e7160a341c5cf48e78cca239a4d5c90f0d5e2de41978a6504ce3ca453280250b2e27ec11589ab126d27ee2ea85dd0b6a1b7436d898d1c69272e5548ac11396143c2ec852d08b2100c24649db8b4217524e5cac119e62a3a24fc49f110f1afc55280250b2e221c1c2836b06d239643a081cd223a3d8c266490f8d5e2a844fc8b5910ea00942cb89cb16b61be432a8ad70bba174c8b0822f0b42296417381cb121d272e4fc8b59004a165c33289cb15b6276c52c8267155d27d622c8729245223d487949db90ea2a9401285970d7e0e141b583691cb21d040e6911d1a95272e31e8665162d26ee8378024928b009449ec6fd0462165c2ee492d8456)))) (q (q (ReplayFast.packedGroup 6 0x2d6c3178b54a2c31aec35c908d023a25543178948a293156c4a651458d623ae2897c1111905213e114884e99070e3c64151298d761ae435e86350c76278a893c6bb0d7a449c31a863b1691449e35d86bd169a18c45a951058d66057c2a481f9032943d636d86e1042d43ce22a8494a1d71acc02f80630a95434635c86bd0d7e43443178b5b02462a0a868c6b90d7a1afc5aa812314f943364d7862f136942e622c8b06a07f1b8c36d86e1207d42de6468696a07f1fd481f903aa16b1b6c37086b3018e115471c8546a14304744aa508d8d721afc840c94f023a29f2835c6e30436035407881daa0c31b8c35d86db0d7a1afc4858ae922ea416611585d69b3b0c9c6ce4fab8d7a3eaa2bcc3fd0af212ca827c26721e140f616783aa9ef700747bd5039864241aa143c28722cd40ae13e865b0c153ffe839802c991b13d46464d6f83fe35ba7fec35706c13fde28a81b321713fd631d89a29fd3144c5834fbf8d7a16343734e638b36398a053c041014d3c4e289902f0a6e01447894f9b8a26406a7cad0310b263dfe02885369a4319943264cd38cb634820dfc4f51e5106f60df81bd19a53df632c86109ef3041408385829ebb166c29e4f4f8dc607520dfc1bf19a53d2e18682948803129c20049e18c32278279fc8f51d3200b2221c4e908851d4601b83e909761d4479ec0d900d53cc60f180e90e6935962d18a3f0dd5334e66d81b919a506f60de8d649e530c9433e4f1b8ad206d2789c1031f353bee1f584e108913bce04388ea9d4f006c7534eef8ede1fb2753c02908791d360f0874d029d394632d86089ac703cc0fa824293d303a47bf49e7808639424f2c0430291278e5bd8b490aa62e4a3d0c617224e1d743d0864293c33f3422489d7801e005475349b987e2203a435c65310d50ae63a382b88cd3195c17a45a58cd2169437549598b62174a46dc16103351fc6071914300d51e7e0298f4b05190e264e089eb0712275c31f86390c8227944f389e90e1a194c907884d05061e7c3f885570ac615744f088db13c6108c7a790308f3f270480389ea871327044f5838913d218ec31a89e513ce14ce2f68eb8871327044f587f11dde279c31886c313ca1e7c22a8ef30a66278c1c48feb10aa27821c4cef30f3e11444e089eb1dde279c31889e50ca621343f8838913c22ccc7a743898fe227044f58eef13ce18c44f2879f08aa3bcc29989e30aa60e22299c0770ca6213437c87f5092e3bd41a890db01aa147c0ad85b70a910e26779879f08a227044f58eef13ce18c44f28653109a0e244dc87f10a66358c016812524662562299c111080614ca779c9c113d63bbc4f386c30c623bcc4f24ef789b21412779c8db1de627844e0904313d53bce4e089eb0a2610ac0a6901713c51e7e4e089eb1dde279c31889e50ca621341c487f10f3e236c77989e10a2610ac599854b0a76040c8914ef3938227ac2ad8ef28f3f01dc24990db0a3e1e7a779c389137204744e0900113d53bbe3f884591d721ad451e86730cea3b9e2a3854b04060354764c07509293ae622c925c9d07014c1464a4780ee4a5a3cfc15b0a950e2674189eb07120da41b5804f148e27a43f8879f13ca18f431789d713ce1ca414f874119220df2741c3851d723a0c4f34eb9870a1fc414f837d1fd2279431f89d70e520da40b387409d3317cc22d86289d0718c47f489e491c304fc1b543ff8d6a160c2c383ff101d237674188e10aa62372744c9f9141215544754e838ac2156c4f74e7f853e0aea731ce130a6d395e28f854a9c970e0c1b54d9d8bc636743004e3780a6290a2e4c5c90d0a1baa717c61b0c2e376270ec301238d38660758f309b6f01547894db581d60cd428287910ee136be26d91289b4313841f5844691370f5c373487b83de055a430c58d23552046071806a8f7703ac1e747818856453a0b7c3d50581008e1cd819a803344e444d806300c2017c00c802322ca152c8a086b30a3621843c0887b071e0e143dd9213102105b60b7816d191d3676449825f058a0bd2451c305114521a60508868934b16444d24d638ca6493a6afc65b1a1d352e32c902a9a8b081471b403b81ba00ea542c58b150906ae2c881aa8e23196c3884a198dea4132044c0d9011122d637e88b4899f04648dd44cd899e1b94266478182160df41968a1882a3001c148401382e61e042378e4302a2004c0028fbe9a4701f475c48c991920f3a690c27d22cd345e14e862699d7182442690da99d3014421d4c93859a0ea2646c3192139321e77b8696990701dc63cc1610331305e6a28c9302de358a5c4c28104ed032e32980cb15ae028413e92029707417c2654b7d82ce45925bac1670a96283c2a44b4b82ce0df259dcee706f52ce63298435249d03b632986fb1d31032e329884d0d762b5c13e834722ce184430582fb0bde01347d180cb004223a2053c0ed014d2cd62f784230c11068606e81a0906f164441b4b338ca62c8621b924e962f3bac1bd4b098be209c414b825c960f05842a54aed8ca6459c2f6829f0c520a0c7be4837906e161c7dc81ff01a92b76329869695af194c35d8ad191be0092557c10703b12a960ed81d7020a41ea545c05102912a1e01681a9074d2a162d78ff694db10c426a4a638846145c29e4a498ca6182a402c98d0d3520060d4812b03b106ae0d58804807b00f44004a4387e2) (ReplayFast.packedGroup 6 0x195434b4efd828640c2711c65d1c453b8625c896c9c7332cc2fe8cbe9ac7146c2c44c6f8cb231ba684c6571f01056e094815b033131e62cc8431230e352a627c02d03660e9a44dc6bd035a075c44d83a69143196c21b88a097530be407880a4935717c413a8d4a920f18f486948f186b204541b0481b9036174a3b3cbbf0ece317a465c94109fa2472222cee1088917862f08a588f731ae435e86bf150642845ad479388de11ec3c947b78db61b84350479398f231623b3c46f18b11d561ea83788e0b1aec35f861d940e29c431a8a748bc3104c525456588aa152a203c0e501c630ca1f3cf210c4d0a4e123829280e70f9c0398c4f0a56101c08e8e9b0d721aec4a490fb12a5101e35d86b90d7e101c77e8a77228a439c53e44078d7e1aec2ab855b11da38e447b43e780e61ae435e86bf07ce3a6c52c43e787ce313c03986b90d7a101c3aa892a880f01cc0b8817b02fa310c1f385bf189e01cc5fa8c05177e0e2c6b143e7a1d60f9c35e8c4f0d722d1c4908563126645145a086bb18e22cfa1f3cc4f00e60f9c20386b90d7a1592203c407189e01cc088817102f605f42f0874717662ea45d381cb20d1178637181db18862efc15b82b5055e2fd461b8c1917a61d9c61443e7989e01cc35c86bd07ce159674d892a899f43fc7a0822f1e690f9e35e903f0d72451408d811308c201cc35d84cf10ee2d3c5ad856516aa21cc3c987b70e0a439c2f083e70c391ede35c86bb0d7a26ac5a744cf80e63a6a203cc4f00e6101c6848e9b233d101e62786bd0d7e1aec88686b91196101c26788f08eab157448391451e9d179635985bb2365101e62780731196418435e8123228a241c14f87b90f6e467c08a811f0d7e1aec88690f104c6184c61482930eaa1c142f284070bfd418662788cb0246467c03986bd02463d3e8cb892491971af435f86bb221a1ae446a88cb228a31c446944cf9c72133a79ac6e30db644a406a4e398d7e1ae447f914518e223e2684c6b90d7e156c08e811912d131e662880530315313e1c78073188526ae131865e92f7131c220484f8d661522113c6bf0d721af467686bb1356099c5a78d091701025e1c78c7881232ba46848ad280e70244039809702221b6c37086a106a2089c293c6db0dc21a5c77a90eb0d6638e479a80d4844f057c8828f41056e065a04bc091012e01cc35e822712660c96875903e844f1aec35e855722c1025e039809708e2120c244847d0d761af46258bbd18aa086e0238f6683171aec35e8f66812f044435c86bd0d7e2b6c51d8123023a25f448990f521d61b6c37086b3012e062c2a384f30d2d062e06886db0dc238e204bd0eb0db61b8404b821b067e1a6419283231e59025e359901a80e743ac08886bb0d721afc359908d12f641842958527160a28ec57c91af024625f48688af100e6313c2d085c30b821524600818b187d01ce37186bb0d721af406280c3018e01cc113906b109e076c4458095012e26ac21c832f1861313e87586e30d761af43598f4f0a8e1524627845b08ba057c21f80d500de0134029829d03b6062c15f4f4fa1d61ac4897821b08ba13d4312421b843603540ff8f4ea25f1ac414e86290c4e15141928380a1a31ae437186db0456175c7a785a10b5e067c73c8ae68a4f25ec8308527211a044437186bb0db61ae435f855121a229dc5c08123135208ac2eb8f4f0b4216bc0cf8e7916d9434683081110dc61b6c35c86bf0c7a2a0c5c68123136a08ac2eb8f4f0b4216bc0cf856f16f1418635d86b90d7a43424bdc6bb0d7a25ec897863f0c822d324bdd08d02d6044435d86bd0d7e149c2ab855312f62ba48ba9061045616842d78f4f15be067c2b7497b82221b8c36d86bf22c618ec091897b15de08ac2eb8f4f0b4216bc0cf856f15c9456e330915aa11b1aec84691770aae471e2ad89110c76242a8bbc6bb0d7a44bc8b0c5630c7e248a897c6bb0d7a42d6569863b15b1423635d86b90d7a423485a90d1969e2d6c31e8adaa16b047477e508d8d761ae44a489550c7a244a77ec6b90d7e23fc2ac8a3a812343ac35d86b90d7e44bc8a2878701223b9c8b0908c9dcf1aec35c86bd22d9024604886db0dc23bd2048d0eb228a1e1c04890d122ee43d485a90eb0d66034477391c70a8a3bf28e3d0f5216a1acc8d9c1690a913d063598f40a16b43ac85a80d4a1a343ac37186db207e434487f8ff3225316d42e950ff8dc61b6c2ee4091a1d645143c381110dc61b6c35990ff08aa0a5c04881670a92043c0ff80d521ea43448bb8ff30bb91e1e35d87870ab646cc81f9129128646ee31a8946a367156c2a991850c6224e23c3c6bb0d7a449c81f91ab0c621e1c59f51ab968215844925161a2c229dc3178a82a34b23fc1338948812343fc22a8451228a43ac08886e30db61b84359802d012203540b4854903fe07e410281d506f6434415586810d31467e35c86bd0d7e29644958117131d46162a9855b1275024608886e30d7643d4868809103b63fcc8bb91272252156c2a98938a2ef1aec35c86bd22da1ae435f916119c629ba868c6bb0d721af435f910d2252434446a9149931e04744b45129a24e18ec3189148a1ff1acc2a58167052e1acc2a3854b04064514875849500ea01c406a802d0b6a16e485a848d083243fc8939129127f154c2ad893ea1ff1aec35c86bd0d7e43fc8b0916d969e)) (q (ReplayFast.packedGroup 6 0x331c75b814f061e1cfc3cb8ea10acd24260ba8cc68f5f19fc3954759878e4842395c067196a33143ba80b503ba0c3476f40b5998a1dd40338cb500fa02d465781fb03fa32b43ac8cbc84d733143ba867f00ce32d40ee826b03e607dc6358caf197a01f4186872a8eeb039407487748cff184c0338cb501a2033c66586170d023332009c67f198a004c65681f51962080c66485c5198e17543d7846b02be242233fccc509b6004c65681fb195e01f40ee8067196a01640fa8cb101d2080465e830d1db21dfc1018cc901a2033c2308f0d0d06113441686130cfe33323d7c013195a080465e8cc509b63aba009ccc50f5e32c407484db00ce32d402c81dd233632f40fe8caf00fa467c0098ed90efe47ec226401380ce32d41808cb9198a1ebc65884db01d2004c877519f80ce488c65a519b998a1ebc65884db01d2019c65a830d24461d623d7ccc509b6019c65a826b03e607dc6358caf197a03943d750efa41a31aa7e2c067196a0774101820503f232b465e91c919613bfe24390ee80cf019c7804ed18dca1a82033cfc500cd3b0607380e30eeb32c43998c6a866f0c143ba4067a2c232cc77f870f18d600d407180670e263b147688cbb06ea332c6568ec1066e467c6574ed183ee08040fe8cb11da232b2895d17b197943be26e8db69d5f331c7e28c6b0e6632c40ba8cad197607ec15782b7056a32bc65a8cb91966091c0738eae9f8b331c843817f03ea32c27c3c17f198d3c063878c6a9dff3b9465c43379dca0cda768cf01195d0cde77f8ccd18d6038465e81dd01a2033c65c8303078e3b443b783370d0619f277fcc6b01c232f47728cb90d0e1fb43b591610e2e3c0c6594ee5855632ea3bac687066d19c603180d520ea0c8418b8cb7196a32e403f824f0ce2038c3ba912a9d97121c66245a7861e135c27884eb19923314661848701ca45d42d385089c7311d430c8fc48f4313641f484a08e770ab48fe8cb88e6709ac387c2af197509ae6638cc51d961e8465a8ccb01e601748cd8cc109e61ccc65b8307049e09ac06a8f4d03e632b46578eff0e7509ae3d08cb519960c6465c80eb0d16477c1278307197e32cc71c803f05ae47dc387826a8f431e84765d207198e011c66580f300f2122c662919b19811e866658cb5199a32fc7658cc708fa477c3d04ecb99961a1c90847a1996638e43d047999f0e05523b0c4610902117c1f78cbe8e6713cc079805d21de0c7c65e80d51e9a0c340f98cad195e3b9439e8ead22fe490a338c6190c2e33043b08ccc88b7333434484df01d6184c17e9129195a015c0f68759196a0c6c65b87330f3219c432486e91986332422d8e548eb307b402b85071db21c243ab8eca8a0f002c006875888b7116c9428ccd0a8a32b440786130afa32bc9438cb9198e01fc17e84b50a0e3312943c2fd062a32d4127873a8a0f079c02b868901d63e14283855f1a451cee148873b1dc93e163448f84a50b47a4666527b995a0ddc65e5277998a136c26e91cb19813ac6758806a9d6700d475980669e1b1374786527182fe3c12931ccbb054e32ca92ec6171995490e8ef8cb29d9700441484a418f1a1e2c7658a40a47311bc9118fc49e67017479942959d620a52838cf6320e148ce65d922b86ea32b2224c449244718646655221806a486290dc4df19994866072806aa40f064c65d519b81e647ec02e84db00b6486400783eb1986486c90384ef2442186465a832301aa07740fc81f7199232f42e0919b242148868fd84db0899486690c921b999a176c9085219a3f6136c223920781e647ec02e84db0f061dfc756878d2432483465c9207241148663bf878d23f6136c27a8cc90b824824908ccb9241b0adc65d520981d61a2c28452078b8233240fc80d505fa0c7c1918cb7196a093c30c8290a3fb176c66551fb88d6331a8fbc2d7066947c61ba8cba8af313b42bc519f83e632c28bdc37119753e2603f917a8eeb185c76a875d0eea3e24324919f19853e267c491e989be33128efc2b51975467e66285db198239548ef919f1979477e0f881e9199215f4657519f998a176c660919f195e079c0f591cf995a472e2a28cc8a33f15f466481ef195a461e1b98cbaa2ef32c407c81e31f2632f28bac08109b21caa451c54519591de66568647a10e1d6a2edd1750bb6228a321c3c71979176e30a846d060a1a2407584db00b6461c22487830efe1de43cc878d0c86191c2ed85091fc245dc76c51878d120c14075861508da136c02d800f089a1e0c3bf87790f1a3b64323850922ef0ecc2d38e80a2eb185423684db0ed61dfc226516399720c14075846f088632d4441c88322c30a9c65d4883999618544418cb2a25f331c2388ccaa25315143748cc8a03f407c64e846f1be5407e2318469194d0a2e14589339266407c2b1855d124134ee1b4836b009e0512699c55b0ac22cfa68ec1bd1a3934ae6958d3305ae34ea689c17702fa05fc6894e89954225cc0918a2891bb237474441a78b22069a882d08b1a9d355e8828d5709763312882c4bd096e330a878c053088125ee02686bb0d7a25ea0a5c051029525ee1f8897a9def12dc77b50eb89763b6a869c3f1087d434611185d492cb234c4c5811d12c9430623c8dfea1430a7c160508d8b3a075a835c80d218141a62d08f9aa0c31b043df503f841607027c0c11710813d3e2158fa09e83) (q (ReplayFast.packedGroup 6 0xc3426f8ccd1f2607f465e8eef0f1d0c3618080591c5102de3998cb103c20c0402c8ec1199602dc663848302ea290490442cb8e6632c42e38cc6840732e43458ec109e613ac6668cc30406094412b8cb3059632da101c4eb198613c466484f3199a3b0400383071e02121c101430783de07c493d420380aa020418284d71f0a36dc845802f07de39020fdcee5198e1214278806100aa004c65c8545195a421c0fd871704060c1c06a42038eea0c8418d8323197a32dc66681ed00fe080a183c30719760c341ba9086861b48ac3898371197a3b140f68154860f498c100c03501ae01aa0abc3010e2e1d5c3954153a412332a057ccad03da1de2033cc6b1d8232e418c83150626333465a8cb70c2e3b543ae878500ce330423a882c80cf31ac7608cb90632333418b8cbd225232b48438ec119720c5465a8317197a0c646668617015e019a0a8c01300c21c6c3b7871300aa03547908323064232e46668cbd1d8213941d9833681f707946c7400fa2f632d2003c029000e33040a88caf001e135c27384e11992330c2be84b2801f331427b80fb196a001c66085a7195a0c1c0078cb103c20772007c007198203ec65a91fb0042054c666800f1992323465c873318d6488c70e4153998a001c66080fb196a186c27b85a7195a0c1c0a981e119621ccc22140fb8b4e32b418380fb09ee080466681570e1207b48954201998a0804635800711063302100c0070e763302007c00f0b4e32b40f78151195e0c1c07d84f70e1201fc034400f801e169c1bd400f800e330407d85a7195a21ec39f8785040232d40f7830705560c3465c84471d82003c384430d855e332c23a8c6a840313dc100415782a232bc014808102ae330a100c5a7195a07bc0038cc1060e0776911815282af13bc0d984b282a73f344eb844e82a3067c2d389f481631c3c65a4069874632da003c5a7195a0c1c07d800709ae13c42758cc9198633140f780810eea1c22003ccc50052001c22f86130b4e32b4183877502ae332466380b518d607740a99087090a32e439e8e4301623ab438c8cb502a201a205ac733016a05d465841dd998e169c0a98e43210e121438c81fa82af1dd4014800708be184c28f85a7195a0c1c07d8bc303de13743848507089232d2003c5a708c2055c721871903ba31ac0038cb5016232e484381fb9d823c12058c0130c860c5479091e90619001e0ee8c6b02ae390c38c873d1d5a1184183872b000e32e4058864283bb055c39f879108c21ccc2458cb1198a32fc66385c70402077465c864303f6486a003c461060e001c035472b9022001e003828e82af169c656815703c232c43998c6b02a7169c65680fb210e054a0abc5a7195a03ec0ab46438b4e32b402b830701f6190c18b8313197a32dc0f6807f1e1613dc76c46438b4e32b418380fb0042004c06a8f3301ae03dc6628c6b196205cc0f0814f1d6e390c00187190cfe01a2311cee519690c366668623061915ae27884eb199215ac6614443a3f6110c63545a78b4e16b68c38cbc8b4f04248f74509896612b42c785828a07137466244f78eea3312224c6210d6d0f96236844c860f0c1c7728cb9060644aa188c1571c8a3682186c3510cf50c1e17e8021004e004c65a830f06020c1c6668cb9196e0c3406a82d31e4e3ed2186ccb5061e33342778cc309e633041f584f5199233141838cb7061a32f405e80fb074632bc42b87450efe47ec224426b83e20dcc65e42198c2e0c3c148875d0f22169a101c4df06223b620eec79b0f0a32fc0ee8daf1981077623085c70eea07f466484dd03ca140c25a81dd1c4907f623085c71996482426f81fd199908063ba8cc31aae136428141fd840e018c193820122ee07f2100cccb00c6080465e80751f25080634585c70eea0f1c3f6876d0e9e45c445141fd840e0c9c63580f902fe3e4c321806c83f713cc00983191e6507762b485ac820303840bf8068816b332c05a83f719860fbc65f83e5198a13346ab84d9198a11e43ba87331962331c2e38ac50a061e343bd919d19660acc65c868b15961be4061ced10bb902d627887331962283c2a28cc7195a02d465a8623199a332c0808cc509be030a080c01305fa0c1408040c383c2015c3ba85c70d0a120c5208508816b02d466284f10e6632c400980c305fa0c04080cf331971030e50786130a8a32b40f08067197a1dd47c48d23196e02fe1d18cae816b1ccc6588545195a07845078613017a1e62033d1ad1e95004e0ee8067196a33143ba80b50e9a31ac3998cb100263324101820503fe32b465e8caf02020c3403e80bf1d6e13dc13540bf802633241018cad0e9a31ac39989091961004e3a68c6b016a118466280c3002605ac03c8047197e11e46654013998a1d3463587331962171426e877500ce32d402c81dd002632b410081fb197a32bc186807d017e1d3c3ac82188027331426e874d18d61ccc65880b508c21dd40098cc100ce32d43cb81fd197a0c34395861320be330c0408d5a8f2f1d346358067196a1e5c18092108f2f32bc66284dd0eea348a3a6c0b5198a19fe2438cca816b33143ba80b509ba332433f8fc518d519fe6638cc5016a13746648205197a080c65681f9196207fc08087750b8e05d4135c7590e9902d6662877500ce32d40ee867f04d632c405a87af197a08040fe8205195a040466485c51212) (ReplayFast.packedGroup 6 0xc0048cad00b231ac0068cb102e6001406b800f19663c0c3898ec501720552007c00306020ac465c400d800a03dc003ccb900060c0c65e8301001d000e0018007196a02ec0048cad000a035c02c864718d5001e05d8009195a001406b805918d645846598007210632c40b98eb2800f001c660805918d613740fd400789b63312001c007196a45ec0014007801a001a005c07d0389001e0018009195a002c00381e7195e00443898ebd1d4a01a2008c005001232b40f08cb12106035c02c8c6b0cfe3c12003c007197200246568059121e31aa005c009195a001406b805918d602cc3ad4007801232b400280d700b231ac07b915f1961000e0048cad197a07b400280d7018201646358007002232d4009807f0102002c65b8cc304ae005465f8e371966000c8418cb102e63d82001c00b0006002465680670e263b1488c406780b231ac00280d70cfe01aa00ac0130016000c0048cad03da001406b805918d6005465c80f7198a32c423d81730e6d00560098081198601fc65b800b001232b40f6800500b231ac00a9083196205cc0a7873d0ee60ed200ac00501ae0164635847b002a1c6c38e876f0f22332c3458505066a12d416a87fe802b016410c8c6a8027002465681ed000a035c02c8c6b00aa1e8c3898cc50026086465f4013801232b40f6805918d6001406b80c1000e2f0c0098cb3006a19fc6db401384a241c2008c009195a32f40f6800501ae01646358f09001b016463590870013001402c8c6b001203dc6588f8724ee004475e80050012331406b805918d62f0c8f88cb5068a3a9465b800d061e333473386b72472150c660400da3e232d40088ebd1d4a32dc002800924ee03dc65880d700b231ac02a8f6f051e32cc00682b10f460de40ef80be80231c4c002800901ee32c466280d700b231ac663848524e10026663805918d600242448cca8013002466085451992331c02c8c6b197247c465a81570f1a331426e85c102a5002665c91f1196a0c0400487130efa3af4897922305220054225400980b231ac65c91f1196a001406b80c1000e2f0c0048cc90a82331c239820100d632cc01b8e3f20e232fa004c30100b231ac00284e700220794658908323f607ac39580091f521d72008c00501ae0772002c0b51982004400284f103fa3322002c1a3197a004405780b51982018c02c8c6b0026001465681ef19923e4c0a88ccc800b331405780b51982001465a806700b231ac2a28cc7199212142e081570f1a054a0d1c011016a080c6604011998a02bc0338005196a0c0402c8c6b1d82004465f803708f608646db8713001a3db2008c26b196e331405780b51982018c0338005196a0c0402c8c6b1d82015400983ef00223b640408cc309d641d406a8cbd063e333422d8005196a49743d8401184d632dc66280b51982018c0338013049e004422f907501aa32f418f845a80231d5c02c8c6b00aa019c76080af000a32d418080b5198213ac66180810e5a1d0c1358cb7052632f41d1828f195e00442b581a2852702d466084f1199213cc3748ccc84d702bc0338005196a3b04761424f80b231ac0338005196a11840ab4219806e11ec90c420383da07c48e741518ce2332a057ccc50a0633240338005196a0c04760805918d605440578cbd016a330403184df1f2633320a8c0b5198215142818cc8816b33140338005196a0c0402c8c6b1d8211bc26d92230e050016033832700b231ac0028323199a331405a9163198102d605a800500ce331418d8cb705fa3b0402c8c6b1996121c101829d1966417c0a840b5800a0c8c6668067198a1a2426f831b196e01fc1908cbd05fa0184760805918d611841018cb304a247f46608ccb016a07ee0fd8cc8816b01646358055000e07c477f87a3005e1e2c05a4203806a0b5c124806b0e261d7c164415184a2019c02c8c6b000a0c6c65b8323199a0bf40698061000e330c32481511f8632fc029802d07de330423a8615053a2bea002c005198907f60fe8cba800b0184033832700b231ac0098ccb090e03541018cc10bb6333427a84ef1992330c18392330622368400287850e3a07aa0fec26b03de32b2033c067197107ae237921880cf332c31180670026185c30c8ccd19820c64436406780b231ac033806100c613dc65a8cc108ea32ec1588cb3048e00d403587130efa3af414880bd089902de14980351d61019e05b8ccd00b231ac00981fd049e32d431581eb1e56035465b8067062e3b5465e8ebd0e26086402c8ecb18d5093e14f81fd8c4602dc666805918d6004c18781eb1e56035465b8067062e3b5465e8ebd0e26093c66084e903f9093e02c8c6b0ec2016463582199e0a44a484341eb861e016463584d709ee07f466084f109d633146648cc30d0a121c8ba821903d607c41278caf00d232f20fec4750e0502de02c8c6b00260c6466280d50eea135c27984ef1982330c78c87831d5a3f1c01a8cb3054a32d402c8e3918d502d601683ef07ee32fc66184791ded02c61828ed880b3484466280b119961a2c3998cb100b232b416580b5198202dc3b88791198e120c3f791ca816f1ccc65887ed0b5902d618084db08da1864904878d0efe1d5c7c5405986023b0466587331962078402c8cc109b611b44f040598596331c05b873319620784180805919961a2c760805d09063c3466480b500ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ca3d7c17518e51e663cc86088f43059c087479b941e45923cccf1d051218423cbc26d04f600b20a5ce5d02951e3e75f837a8f1712e43c5478d8a2605323c5c4d91db51e16077823a8f071e0c8a48119022e29623c1c92b11aa048c47f477d821e22023bdcd2702da35823bccb8d0aaa2d6a3bac5af1ad91dce44f851b1fd2152c08184e88edb09f452f4761825204dc0164233873608ca3afc1e11df11d762c589588e2f137c70c41e9804e1c5a066c5f90199024e2fc8092834307a40d044e189c245523adc4b70f411d6624392208eaf19748ee426b8df609aa3a6c59910bd1d160c289e68e8719547d34669a24e3b9a1a4c3490cd11cfe0188f3c8e7b13bc404473b8b1a3fea052c1cf0149095e0e482568e6f144c7ca47338a3620da396c4f511ad1cae26f8b0e8e2f006c4e5406d82fe01b2381c01b192105c60b88a208ce316542ee461b809e39ea274c143028e01444db43e5848e44943ae87850c3613a41f28de68c8f15f471e44738ca619cc22b9280816702cc80f847308d6119464d40b38166191c23f84771941191e6f68485193102ce0598dee897f04f4096888088df165432c842709950e7e28791531faa15b2057c9c115021b0436780af14d60e7c2d18a610a362704540846f097e15742a98a3714aa4a6c2c68a791e9e18c4539439f93822a0423780af14d60e7c2a985610e050e7e1cf80af0b9629aa25fc9c10c8d0e7e1cf89c10ce10e7e1cf8a27015e29ac1088967042623ec4e08a810aa612fa387c6571f551c2671180248cff11647f4439f8cfe02bc5358e6f1502158447d839f14aa144c237901a873f19fc0578a6b0aa615541cf470394aa3e6c47d467f9cde19c68038a808bb71aec865439f873e2a02237c5a10d82176c47d846f0da62a0480380af14d6157451b855314aa144c40b8fe909e20e3c0b08f4720323a1c1028a132071192609b842d0a75176e23780af14d62b8c3698a808ae3163420e439f873e23ea237ca7f015e29ac2378a371d2e2704540446f94fe44f453c845925261baa057c0af0ae1062620d853682430dec89083a6815f062453f81210b423a6c057863b14e6456c75a434189ea19f2090c1890bb61bd45408a7f0dfa289c090832f138a3a6c53f80af0c760d02090c5db0dfa289c1e481890bb61bd454086fd144e0ebc1d386490ce2259c0d48e9b200e02bc237812111f519c61058e9b11f6048405746498bb61bf41e78a2688df0ebc1d286f515021b7c40b855b08dd191e74d8a808c87199c34645db831229fc2ed86430baa088c2e9858b0c8e0ebc80d810d074d191e6d687f714f1190e11590f68c67197437345db8bb62954311c5930ba5176e47d85d30b2e162c4b38a610232429c2ad92ae8b5b1aec8a5434199a629ca0c4c5db150216b447d8189146e0d0480385571f3629522edc5ad049e23ea2d6c189146e41bc54085638ac6401a2b8d06f150115ae576870c8a9b067c542418986821be40c486e50ba5062636986f90682174c2c58a610b2e259c2c98a550baa1fd434b8ef501ee2a042ea88171e8623ec86880d509e612540c4854c84071af4101439d880643921a0c3410df21a5c330906f1ebe2a021a0c3410dca40ea1a0c6570dca168437c8817040e07e42d785b514c215ac1a08571075e0f741ce8a810b4f456c34d45719d02087c540456b944e0f2c40b83af074a0e9c730819f070239e4084846f88de2952059c0b31bfd150632d83432449141e09181c08a0b14145cf866b1741141633286671739069e2dd81a68a07021c17244f78cae09f49078f4524b113ae85b86a089cb166429b44db871e0e140a344d78a2a1af481885af150a3ecc7ca8105210a151c8d3905e88df1af428988531f2a14dc8098f6488d303dc121445b835a260a227c513205e14dc028843d07ea214a226c3b72031112e74090070b860f2a223cb690c01110e28a899e884b2b3c56c840f16210fde1fb81d7035a470421286dd0bb910961fb81d7035a470427a8f2921fe237a1fbc5910b2e47021dac14f0bee39ac00e8142870f1bcc83c4383884e3df219bc5490a8e059c848432189da3c3a18fc01d004e051218dc0c5118d0c46013802b24da31bc21f430f80a23e32186c36720f50c1e4b283070232048c47c4307924a045c52942fd81de02a2149c46905250b2e0eb804903a90a76027804b03b10a4e7978da085230a5c743428f820e381a119c2331d190a161c7829b077a224213ccf4514260e92135c6571f7d06d608281b484af04140f981b4814b03bc02480a4800f001c8db82570c7e18e45c84257a36e2e642fc91b70c65093e379904c84071be43ee415182760542100c65704f6480a0fec3b724d6042477441fb99d6213478e90db249d05760ae90fc83d71bec32b83490d41079e36f84d483cb394c0278e4a83bf0e1c80c41dd868e195c3fa41a384f209da0aac65d05f5054e72983831dda0f720a8c28506d9053e014801f028502fe8c291aa817713b484d40b98dba0f7205acc17016a34540be8c80816b05dc0b88c768167407c23d8ca28163126c2b840af94f218d453f4069884a45a2033c42b0a761ad48a740598cb6183a00ac403093221a2009c02d1c26107c7ae40118dbe1b74265400f8cba22aa006c4dd03e21e8a004c0e70161001e8498813235e2c12002c4c71d8d000e00386231976) (ReplayFast.packedGroup 6 0x299c14f87291332482c1be83af04b224e411f820b022e347c08187451f5e050a12cc07702b20afc3cb9089140504e61ae89a707fa2e443618259070a04e480b8946827304e442a8b4c84b30d744d38a7512fe0d744d383fd0d8e001c53a89a70ff233f412c81610a2605742b843fd87fa29d4505c3851b1d0ff61fe897f871e1fe665c894687fb482c1d783b71ce62ada1aec63507fa268c3fc83850c8225dc31a89a30ff20e2c4b7838f11a2258c2b08e1110820d744bf47f9853e3a1c57188d087fb18d41fe83850346363c50583b70ff1282e6bc8a0a997f32b471543fd8c6a0ff41db8ab58716482c3fcc6c10d9e158480c894287fb18d43fc8a7115660ff41c78ab487fb0ff455accb912850ff61fe844a8ff3190455a838f0ff21b1c65f8a328ff31fe410883cf0d16173475c84590b42476255ad20b075e39cc8308ab49b1f0da413f81a30d7e0a7c1be87030c8a22041fc862892ff258c1b0811119062344886856104263e44517897e9af325d45594d6195c6250a6adc3851fce0de2693ce4b1a2a040c1be4d2395d219045bf4d158e82394a67fc6c713c6401a67ec9a7169a492453a4cfb94fe003c34a805321a533ae28e88d8847308e47484cd7820a0512298c531074933261cd8cc8925b16bc4964a978796081c54b46718df219c266ac5a11229333e32b925e952f2a5c2eb4ccd81424232665c09b00590ae61a182b91c8d332637e90ce998f08ac0ea4cc58cca1a3a661d1c7216933068908380997f242c65a8f808e1f1c3c0124cbd82223f9265dc8c9038d32e608b8561108132de28988d8996b2be47de8ae899673de42744cb186720d1406a4caf818a0c8c03c82bc995b031471644bb818e034411d427384e612ec25c84b719f512ee6e784bd19f909ce67f8ddd09763742009c59b014207640d4815106da09cc0094ca58c7624442b08aee98e7412c6d28a7e85770afc15d804701ea01e21a6c34d18e5328e11c85dc944f03c405440198032289a650c0191b55290600c8a4093d300644f449e78032279a3bec0190ef9284e00c8a1293eb00644fa499580322652409c0191025186e00c861a8f2f00643cb476180321d823ccc0190f3112fe00c84be89d700642754c9980323ce205dc01901750c4600c8310851f006414748818032220246cc01911b10cde00c8336992300648384c8d803238da009c0190025320600c8f34989f00646274c7780323c72267c019099d31ce00c8f3a98e300647314c6f80323cfa3c3c0190f0d07ee00c81fa950f0064543473380321cca521c019148514c600c853091d30064474474180321d02635c01918dd305e00c90da978700647954b1180324272587c01920e91ff600c87fc95db00647934acf80323f2a562c0191fe52abe00c8cce950300647c940d580320352016c019005926ee00c8e12914b220c051801f1c791d0e24c874290e3156c88a444784ce111a04bc06f012d212632e80a105f11a3e6ce868e870f195c1c348478dbe39b2421c11106d50a8e56d82a315f1191600c864490770b1417043fd875e40621f9c2cf0b3a028441d83f307fa3eda41dc019150e00b41d18aae904300644319023059e279a3e0c65504891ed620f84e48e4702940e78143028e041c74a434b81c63d8209dc019027626ea19dc019014229fc19d834b0b3a412c0ec8dab001e13b4121c36d0ae5006600c9132819319544ad401987160062031c6fd1db901862c6904680bf1be42ed405d9d7a1c4c408401980c6018402f872300320172060c4991f65017602e8063194a1254421401980c6017424a80192272211a00cc6c318e2006488487c08033451c36186cf15021ed400c855b01821e3441d40c1a2ae20ec10180199502329406480c100c6018400c8821048615846bc8d930c32368a3e0ca81194a018c02e87c110922294249842b208621c2540c38f226529fe0508154903b164c81d422d845a207253cc0511fb5043628a810c8d1b25943464021805200843f28ccf04ed22be4578b9719aa2e82539c6db0dc6174a535c6fd0bad29865b685a31701295604380028c4310ec817915d0dca459c21e443b887e10ec32c916688bf122c023845f00f2011c245829707de0a7c393851f141e406a22fc3ef0916011c0c5805d018e117c15086211425119e23390c088c737ec70184631c09171603d808119ad03ee2e280fa948345945094a378b2614fa513ce130a79288620984c494270cb47ff49f58ec214ea4f4c6b713cf148c4f349959e8e14744ca49e78a4200b23bec6b50ef927860fb824093af07844f4435581ee0f541aa48198b161bd440c49cb8bba07e42e949c58d6a4764916858081f7136407480fb1ed5259e07191431f85259625b864a92b71af47cb49598ae61cea3cdc79b1c6524b628d8548921f37ac7178dbc9213137c7c248fb9422285c3178a0c87cb37a46d98de11bae0f946dd48d78dca1b7449648c78df21654451c6a109a203c444147998cb61e6438890da9107134478884ca90f714640a1485fa3461ad46a54857875e39ca40bc5130a6e3fa440b8f9a84b3450412c483780ee236a416c161071e0dea01dc03b1d9e256a40bc3ef141d204e289902f1fd21d841f7853684b340bc7d0841b10a61d8412c8e869013177c404478b81be1e2a404c40300b11ffe1a390508fdf1a1c1e447dd8b6e)) (q (ReplayFast.packedGroup 6 0x21c635e89bb0d6d14ee021853a8923446c2484855859e0bd2420c3c1078603521fec14107f920362cc87f90a7214dc20f87608ff3166428b89bb0ec210cc29f472d8df23d02366cf7f0a71030e37c83cb0792081c19380c28a4b3b442e943418df21cb2038d00700e2282c36687f70682476c29243418d9a01c409c87f7053e3a6437c8a0b101a1fe41a0480d8ab6155c47647f98e6e1e3421e872d8caa35b427586708d9b04e414f86cd0ff2189c31586b508ba1f7439647f98cc23d7c3668661200e1b24883829f0702150c2a38a730c3d1b36803835b00e204e43fb829f12661fe431586cd08ba15141c082050e591fe680380710fee24cc3308f5f0a261af430f85468fa71b9436f86988e5b326434d471f8e6e10f43c646cd853e18ac22e86270d621ad474c85492366059c64c888108ae3f9409e861b0e8a0af22a1c6b50a8618a233ac61b0a79115e029925080e304e414f8459147a115c33a80710d9a3b2406a46cd8b6e16ec39640719d721ad414f845708b2405438f8c6f193201c43fc4649841632ea22bc67308ae18aa292ca310c7e299a1a0ca2d0c7e2942142c4990e7504e636381390c6218ec1a08007050a088c3248abb127a14945a990310e6e1e3420d8aaf14e1149631d8631071624f44d6894d0a4a156c7c08a071a76059c88a892d0a1e2dc2324c6310c76088c4a68649224e2d4c7c8903102221b344d68705a226478c81f46cd8c6218ec3638e4f206204442c98fd1140e268c5cd8b710bc6126c3288361058a1ab482d8e148c9318c431d8223129a19242ad880d1359192631d86310d9a13366b5894c850b1b1c1a08007027218ec3188b850c920e2c119894d050a15845a98513099a26b41068f81140e394c0f2826f137a0cda266c59b11c240bc4ec8a06850b04e4318863b06821b1c0038649046625341c58b850a4a154c14289ad041a49245038e4b1a7600a408288710b96143c2d08b71202a358c22a8df8850b0d0409c86310c762e142a986c7000e1924119894d07160a1450387051ca6392c0108645022213348538b70899b09bc12f8591192244745cd90ab237a07342668e4c850b484c3168b7084670e2c0b08077050a08cc46d822113c51926318863b170a2aec3e98b5302b625342b082130c9226b411f8f811b0a0e1450346498b3640bc088813f1082281a0adc513071e01dc7f48e751f36056c32488db08aa11440168cad16220a5c16047d38c7618c43e98b84901b1b3c08c90f88fa7154c31d86310fa625346ca906b140d1f4e9348c8286830d7436381390c7e1f4c3fb863b06822a344888d6b15b2144c81888550f1a1f74685820b09ae06d440647d3827218fc3e990070fee32923e9ceb90d6a11648a28b7d2452236233fcca301a915c63e9913682731b1c09c85710cfe001c4bb822314ea164c2898fa1205e1cdc20d8af7156e0e2c5578143004e059c19b837b0b4228ba57bcaf7004e17dc4294af7928e269c1058143005a0a5c6ad4ab582ce3f9c1bd4a75928e2e4436190431699088e1c7807711b608d411189e305363a1a4f1c0d508aa39c24bbc1390d8e19fc00385711722165c366894712ee2d348938f911c9a268c5b5922f1729268e2d789c522e525de2ad92b68cff15c41a08af70fee158c4a3457182721b1c2b8867f000e25dc4d189e30b263e848178737083629d4557c12f1a2929d60db8a7183fa050a4f1c63513c528be1d78e8093c7250c6b58b48934718d433f8977128604e42b88ab304161b048218b490b2640bc088903f12ff067c40649778c6a19fc09c86c7000e05841c7807711b608dc559892d1906095c103880d9fce0e9a33fc341027219043fb8571036e19fc28990310f1a1f7426b81b50756214c57a82c50bbe348233fc6410d82330c367431f9a760c7c0b38a408ae319fc31a81390d8e001c4d18571128625dc5b385970d8220348938b490a263e8439b841b11d2404c5c78415074920369098ef1101a29c24bbc6351f661c0422a8451200e156c5a48f91095919fe36381390c8218d42b8834112ee242c33f8a3310aa42d4909849f15bd215635e8513206212fc35b434188b20a7c3948eb9147a23d45be91d9005a0d0403883190ff3124c02982bc8e0316bc91b457182c21fdc00389a3071e01dc115819a87fb04bc01643df876e0f7a12cc58b0bb904e609c83fd16fe348c31a8b7b053e19fc5338259167e479c3bb893887fb04e41fe85710fca04fc8108b4c8cff1f9413b829f1d322aba2b8c3fd14ea04e43638571000e19fc4a385611b2a2d342cd87008cff0ff409c867f0aa639d45a6467f87fa04e473a8c8324d22d322b8c3fd0272401c2a9855d0ae22d3433f8af68b930b3c54343fd82720ff409986bf0c6a1f9413b8111155e04fc3b98b49017e1b0428e852f0a1e17245b385a10b2244742c04773853e3a621fec3fd076e18d455a43fd87fa18d4363838f0ee6001c5388ab312861584109877716923e445178e4c8ee704e432083fd071e401c2b8c6c70aa632d42b0892304b3166c12c8eb887fb04e431a83fd1ac218d436390071cea278a1fec1392556401c2a985611246166c4298259897e40ba09cc13916fe348c31a8b7b06ba282c12c435d876e0e2c905425994ce18d45bd829f04b20e3c49c835d1a66214c22c8a3d0ee61cb48ec435d93323e0449c42599556) (q (ReplayFast.packedGroup 6 0xbbe37c8653190e194c2c982ef109a26ec85942ef803610dc3618b350d76182435a86748187008404886f90ffe008432980910df23bd456e80cb018615c481a893282c7058c1be40c38e1a15ac210920f0ca61be435082ef0bda189435d882b22e63f2446340918122008432981fb02ce024401080c30856297c32981fb003621344dd8159967603b67d0858d10861522061c0910042194c0fd80ed0185043e03b838f058503b61a3869b09ee13cc27a9014818700940108b890186401c04880210ca607ec0b3851f0a9611542a485a10d9214cc0a3810f03fe326437783af07020a6c1d640c382b2024401080ed0a660e3c8f38837054a030c34d415980420244076838f00ee194c0fd81590586112c41b4533812214cc0104843840a1072068cf2301e22012048c09101a2401c0108653109a1b1c1458b35166626ec5ba802c81a3008404880ed1336008404880d10ca640d40b0901b160e04e450783ef229d20ae329914f1f1e182a3f2c5132036283c583472d8206050c02786c28d03203c2b940c3995a263406186808e4b2cd430486b50be227d2361c6110c16169e21b8c7681a3024401080cb0ca6213459c80d102ce00b463b8421229d034659c8653109a1aec09c8a41229e0fbc068453b8c221084635444b86f60d444f041978be21d8209cc5ef0f35034682f89fb0e4a1a5c1a883470dbe220a061c0d104810246010870d241e014c2f686bb00e309c450940218272024401086f90a261f7431185a10b6a32642d3402182720244038844b12ee024409c802103ba065c11183410e5a14ec361838501860ebc49d837a8e5b2a6c4b789d112022a442ad8119010e14bc28781c50a9a2a8a361d10d028e000c361872d0eee26244f8808716151cb641589628d87234448b808711c514ee86c80a7092d065e09c809100e2065c225c5970df2174c4e585b5193209e434d4197832e18c409c8091004207740388223068214ec1c2844b131627cc4928b0d0416021c42181c68897024411180710c620d6c1c2813901220d04803855b11a62464225841324c2030c24c83af1f66048229dc631060e14ec4c58a5313e61924492453b8c6240042ad88d311f2491447241978c6200844bb8071153a25c44bb80710c6204e404882230682240c549855b023248d2010c07112ee00840cb813901221be429d86390d862b4c39690070ab6242c0ef83af0dda0f2454b8661064e1f4a396c63915a604e40488a330eee242c0b08341125a2b1c56f922f15e914ee038802115e648045a44197956618e454440218c7e01c43188ad5012214ec0cb8a35070a04cc3f2802106d22434088864504be2bec77891bd15c22b242538fb2832f18fc0388631012204e41a08ac908261ddc486838f02c208ac3ef8111032d14ee31f80710c622b5409c809112f214ec51a81a315f627742b88ac92512293424c8fb315c115c637c872d0caa2914463453b8c7e01c4318809102721ddc4868161068224b4564929f15c1112e47c81a311c9056e7359072812304e4225815b0c72024447b8ae91262112c47b815b0c722ba44bb8aab012201c409c8571047e266449c820b0a263e4458d853b14ce0e140d18a03010e28f466d453b8a26266449c820b0d7a0d6c08b853b125e40bc44f8fe50dca1b7c21689a31ade3b3434b49a38a920cdc1b99013074924be429835b076914ee2898d1f0a762ad40a148f78122056c3618639089604e42b888f70d8e24c465a86ce91ef15c44d180910896144c80385611f7a3a5448b88d1042224bc47b838503460dac4718111221524be468821102720d6c4ec89bd0a2616842d18549125e163478949d991a2215c289837b02ce14ec0a1889f0241268e2b8809102b618e4225897702722a244d189318d7a24c24d1c9010ac208fc4b7820d12de3e4454889a314460e140d1836913a209fc04380ab19c1268e7c089008ae302444bb80711335154e2b890248123056c31c844b00e204e40488ae9167e28b449c855314ce1afc1c2836906d6068c502827f04de044469d8a131de227645ae45538eee2cfa048c44b0122268c6998552940b068c01249d98366059c1d5837d1cce49fa048c15b0c72112c0388139145a1b1c0489006924724e42a9c5531245268e95b815a9277059c69d415b889625dc0388b7b1276401c2b0855d1286056c579499b8d7a056c4ec493b889601c467f444b945e281c318897700e204e42258aad1276401c3c380bf1f222c74498899b222613a41d78a69074a0e141b481a3058a097c9328a049263144c387859b0dba40bc7d086cd025a106c474861b004a428c80989a289d3045c382444b945e281c318897700e2294451890070ac23e4448c844b11f20e141b481a311c209fc47280ab047e234c043821119b5112e03885130d7a04e422583af09d2234c2cd83a51f421b34809841b11d113a61ad8513036e08444de85a10b461524498816709d2227a528ca2f0c6225dc0388ae3120528f629d80aa946302fc8034a2f940e01c409c8a2d871e406473884551082282e4c68e84940f01c4318863f15d6281c571890c940f01c4318863f15d6401c2a98ad513c71af44eccf9b1fd20fe450749bd879e0c9c2d349a3839a0be24bbc139123f0edc48f49339e6e1a020d3c51b034d1896339845d0c4923b635e85150d6d14ee216853b092d) (ReplayFast.packedGroup 6 0x35fa48cc1611259245e2c885ac921b31dc429404b98f210c42cc865914c6135402580191356028c06384b31cbd1e162ca86f90ce224344e587849223135c15f490d894635b227fc65709fd242653f90dd0d2a003c129805307e22a1a27fc347053e13fc17d490398f2352c094813718ed24060108e9a91fb16440d683fe914b31e421889ab051200623bac6550ee9135e7c884d70f191dd62ca86710eea35b411a88a5094523e6193922491ef1e64065430b9fc23aac7e9830b1a0923be115867081a3334c06847f993561fe48d148e58862018242ac02b068e1e5c32b885490c314544ed886091c7100c8b448dba332032a469c89711a33f643f148c79c7a15ca44dc13d025a31da435c6951486003a422c31b159d04fe43591e519ee2aaa09cc5ed0271004e09f80128f2711843c943558b22211218bc31706a907a601481e8848317bc12045c580fa17123a6c5170e9922462cc889a811300c40444871860a2422149c03705250c4600e83108f27121c3c9481b8df2206a434c84911de21a2435c96f11a2084c4cc42038cae080a3ebc65d01321f5a432c1410a65210e7b1883780a211020a6c7bd029920ae28d88d88e830e1414f8e991a4d153e1c2836907fb0e1414f837d0d7e059c4fe874086433954190854e86df0ff43a0836e8a330e5428c85170c891ef6216841b07fa26ec8dc4299867a0f44913425d85320972229c59b205e3e84366812d08361e5c01682cf0756073417944018be6114c20c8521080118d63de86351fe90976167825c8fff146c2d7929a8fcb109c80547bd935a18c44d3477782220182396c49920511c961a18cc8833b10ac6af419b833a040c0cd47018856297a367c41b1f411b264dd8189028600b420d8018831314e40c487608d8f06a40164201813608020d8c1b11ade16120d7c3a5074e0b340d780d48d8715cc2c246a9817e18c435446c18366260a354cd33124519ce2d98c988c730da4137813b06d51896201926081a3195c1a38d0f04fa034417d45718cae10c468745638cc221aa142c5a1050914ee32e895a873b13e41ce45338d7a32da27fc747057913360a3800288df103459343718ce61174315430785520ad41be4241884220fa0b1c2c306e20af2048c6590a7501be014851f16e90086010806f01220566215816302b105762158240812305740488021171211bc183863522a10c1e51c863914f5058e14081628467112c1198536833326ec29b415d82ba190431a835b00de0244010846f02b2066418384cd086e108c27f88e90be2214a27fc51306b625e47c0856116ea3bf457544cd80420c1c36086cf0ac21e3457541598a260562183c1991219074624c927882bb01bc010815d08563fac6d3844a82bb0744048806f0042057431c830708622c04565922f15c62b9415f8aee860f02440378ae30f1a2bba0aec1d102ba02442b18afc83a305741ad81d08483053422582338a2e14642b541d180de008428981d102b310ac7f58f4f08960534372859b0e4a1cb40ac41d180de02440108199129a18e44884199902e1f943728b3482bb0244237802080df01bc010809108de06640ae86351712294a037c021012211bc037819902ba18d46b58b8911f105760108091033205745c48a5682bb0084048806f02ba066423781d10466156c010809108de01bc95b81d0846718e447e8281046507c61c5834300c50666010809108de090431a864102ba07c480386c90ab62b545a8909503322c3415f8b3709361efc1d78e1f058a1aa432541f18042024423782410c6a19040ae806f0cee1b1c8b5894b0332246484b85a103e2239432d902b03f6059c71941f18cca1b0437683af212e07c42d087bd0f6216fc18381b722b2240c4b6918f0762137427f874a860f2494332835b028e0c1c1b087df19ba1aac4b2838b12da240a0ccc659033207ec0b3892c84830084048806f08de090495b84cd0ab6400c5ab44cda006254215fcfb3245a1c02120cb530eee2532119c951122249e41c1849912363ecc917893483a313345a9415d80420244037846f02ba18d4518415d812201bc803814b927e2d142b0892880df05841c780210d7601bc14182710296088c03b8c8303360a3c2a4856503f216f48b98607092d052e010806f04e20a0c0b0809108de1aec09c8a1280df05841c7809100421aec363806f044601dc1198c83021e0afc0cd86ff053638ac07b865b0dce05740e8824080df05841c78021012211bc35d85710cb209dc29981390c1a052c0378fa28a6718940b085330041189601085710cb202442378677071e1b0c31286350c8246d45758ac909fa3792312c62515de2b645728b0121622b2a361c0210ceb1aec8b946258c722e145a98b2b254e2dc22b8c1610042182c299c091027211be35d85ed053e3ad475c912d1d321174839846f0ad614cc33e456b850609c401645338632258422b8cae89ef459c4268283005911be14f912d08ba3ad41c78f2911210bbe4dd82ee8333109c2378e550919052e0b088db033208ac0a544738a362692225c60d0c221ad443241638c1a0db42f785f107f9030e2f6843710e1024601086530122030c3fa81fb0df23bd40b186f90ca6147c0b385490b6a321a0b1c3510ca607ec9078473053e0ac40b180d485df1d848dc40c38186008404886f90ca61a5c17784f50c45)))) (q (q (ReplayFast.packedGroup 6 0x13d434d47a18a3e1e82428c51d0059210e16783a48fa73a5443d8068831326ec0c447bd81ee32823dac43f124a2a7a3bdc0a10b3a412c3bd81d68f53167404e8dc48f4f06a41d54385992a0e14680477b820a2a2a3bcca8b09a91d5613382de8ea714347c147418932485a399c4031fc91c9e48c85af0c490c2e24c830a8e470ebc4174703853e1ea2367c267010e3392346c58d10c109762fa825c8a2f145c3da44538a26114a076c51301d919f60678f728c7f1af4224463980921c8a312c58d1966227a1b6c59310a104ae095836c8a9f19943464531841a071a284c6fd251911162f686bb12c241cc22244e5886e07a463b88ec87d7033c2c98f4f07d5138628989f487d7164c40b83ea891b1ad444d8f5c888b10dc486441d8a26058420e43d98a2640bc36683d887d740c439b851307b3053c5ba81428733058409c40f581ea0bea0afc6250f19008e0af8022870b11147cc427984f22bb434d436b99820e9a1b1c2d10a610a3e2c58582817f02fc368427f9ec6051213bcc7713d102fe8cb80be84df1b7c1ff41a385fa17720ccc937093624720a2ce3f1f59005e1f5801709c1012e472804a82832e044d48211157104ee27283e0819f153c1cc81411202068c1c28b890276033c0668ac30a0a4874883413b84ee09fc13786bf14260e141b5828f1712068c0a089010276056c3228ac30bee491c648858f222e06641d783f9002209e437386550a0a0d8c5838145047e0f647c8863f000e36a2225d11d09a50a06193923a842f085c15e4141870a050443f82810db20092140c141070a0dac1b4828110fe18e447089010d7e210c1fc80cf091a14220a0c3850d7e0da41b5887f04de0a0413f844b13ce284c72c85f707f219f41c2836904de112c1b5858d0281142621c82a30a11112e1c2836904de0dac43f864487fb10ac22542a387fa0a8a1b7c36f16611abe5a7855517010d8e5608ab906c62af21ddcf7b1ec617da1d6c02d051e3502067cac307820da413780cf0776009437c90f70b6a32641d6467d960e335a0ccd173248e3eca09fc601027d050609781410d7e00b47b181988c7f084c10589a0872b0e5431f8213134119164c180cf036918fe482839512e5033e06782d3243d17ce5818acd09362b9a1b1cabf06c627522ebccb1057914664a9866512a911be4aa908912090c7e18f88d482db1dec0b68c7a842f011c10b8078833305040cc4425884a11ba23bd09521d9119e317868e88cb1be437686ef0cc216843e985d688c7118c5b784651bee11ac6f8446388c6119c6f9846d1bdd119623b84651c01142600385050cee37f2249cba905e90ff61fe8493169d12a6302908f115d124e206841116510ff6207841116250f8e705893487b325546d6894e877b160c2c486e5249a14221cac20d04162ac219bc62f12a90c7e4a08211120908e649986410c7e251a0efc645191104ee0ef813b127a09dc1ca813b04721bf418f893b07b20efc1de80d5066e16542da9040866f0e5418f8d3b02a604ec37e827712760f641de83bf047203541408f51066d0c7e09d827704de0c7a1ecc3dd054a0dfa19bc45509190c7e0a985930f7a146429b41e59d561d4c325413b9c96394c0a981e5072a23cc1df9005069e0c7c11e826f02561afc09d8c9108a2123218fc0752142282a0f2c1531ca609bc13f81e502560c7c1de833705021afc1ec85f708a23d8c24643d99ca609bc13f86bf14250cde22c8eb9053e18ac2f98e410cf90c7e0f2812b1ca60e541bc82a904de054c35f83d883cb394c140839503ca24ec1be829f1a761afc0ad41e59ca609fc13781530a26079472483e3077e0c7c19b858d0b790f8e1ca8e5307c609bc7aa831e87c70a943aa41e5825e09bc1ca81e507c61b7c18f41e582a609fc13782b3005a106c0f243d99a2a32440f243778ef225521b7c41316b50c7e1ca8153025e1b3c1b741a7834e12a439942518dbe0f640eb41e588a2124a0a9c39502a6394c72582b3031a0edc1ed416f87f2152a0a9c31f127a0ff437d815303ca392c72983950d7e1abc1a7816f06ee09421fece9d03ca0c7c1ca88e10d7e3e3472981330c720ff41fc8e6f0e05038e07182928e0719dc1458007016624c2237c46f1699107e506863d142d0c7e3a083950d7e2e2418f815b1a76077e1db81de863f0c7c1ca841e863f39bc1ca831f0d7e0fe40f28e531712068c13787410e4e283c28f87030a910c7e0f28e530d7e09bc18f816114810c7e5c4895b072a1d0400381e51c961e9c18f416f82de0de23d3ce4b025e2e244ad81a30f4e394c78f826f04be0e5435f892d192224ba4adc34f12b50c7e35f831e92b71bec1ca893f876e0f72128c37d04a2290414783f9089227ea3bdc77b02f205cc68c4929927e24a4244847d0906326a4a8d07319d600b24a5cd57220a353249fc929127e11fc23b8ca8927f327c2428df6927300a421f4929925224e423c847b195524e665384811c0924d65828acd09fa2bc20b6c16d190912a625480d49267255431e89489263382484f8df48c2f24c430b86191bb524c66dc86151b7d24be6f18dd3097a3402496cacb1592197c56349299bf637cc2438c9c924b014421f491b85d60eaa322c91b1b050516014801f0289139606280cf047908e637e8238883f166428c84e50a72107c0978644924713e4598491b88f6) (ReplayFast.packedGroup 6 0x195c19f8b9305963f4c1628b9d165a0b2c1f9886316e50fce02f8b8708c64acc80642cb8932126c41e8b7284030b2c36f805f004a236c5c9843916aa004c53e83470402437453f83f304be267a21cc05f004a07d40d0805f170e2af424189ed075e20b44a742cb80be009432b8b9d0e1e2d54165843900490b2e02f8b870e1244d4596823ba1622dca02fc05f03e9030e16780cc80bf017c1d783a5058a0e9c0cf902716e60d6c061856f0dd220b411d8235173908ee088823a81871ab4287836123222d5202fc1a1157a165c0618b73035a017c5cf908914220f2c103913705960444277ccd51041017e0618b730b2e068455e81dd00be28445c982670796081c42c91368187068455e835b01862cb42798b930796081c2778b9f03ba239c1af86ab0c0620748d844ef818613bc59644f38b2e017c5cf84ef973a139e24d8b248187068455e80c3173e4224508848387960f2410383272096369c53f40c383ba1be40614463965a168c5ce8e210d4a20ba21cc3470f6d0dfe32e87a910d50a3e106828e867f18240654333997a071a123c1170a6108ee840903116a908d66e1864c83eb033c53e41a1a0ba297416782d5123e07f493583b7078a0e2c1bc85050cee31146e68fdf06861b741ed8dcb060606847238d0319220aa406e8deb1baa325c1998f071f850686103819f0106072c0e189ae818735a40668b92816b033c48081f5016a1be42e986e50d420ac436c40b5816a1be42e9858b0b2e188c6b680c30bf20a8c0d08235130a2c648d08b12846b068437c86231ada02d406185f9054607d412f85d30b2e08ec11a91bd12b508ee11a910124e908d68478b588343030c37c85d30b16188c6b68a65149629640d0850f24e9030e0fa86f90ba6165c6b685d5040e030c53b896914960684885827d138d06866b68a4b0df2188c52c80b5147610342e9858b14ca143c2cb8969015e126c9548e1481871be431180b50ba6162c2cb8d6d046a030c201870d034208ec49d824702462614206897c848f2c4c917895a847735c40fa41a1967a2c642068ae6818707d437c85d30b16165c31180c3167a265c0918d7081871be431181f5016a174c2cb8d6d0baa081c3308d710f0608dc74480c30246143c4c2895b093638541e783cb0c9e068426140c38b2e263c589895b093648bc930893b13f21c343888289018508d615189a916da46845a741f5816a1be42e986e503ea297c30591671ee247620fad06f0df2174c2cb8d6d0baa13bc1a382fd016a188c21c858b054607d42798e25193243440a387831aa635446a7894b09062b320fac46314be28ec57c8acd12fa277c15186ce816b1be42e985d5016a08d486886e50fea0cfc29240b58df2174c2cb86e50baa02d43fa8351069e125c11d8e3b055a0adc0fb837e816b1be42e985970c46051c48084610dca1fd419380b5092a019415682b70db21e0c6a18d291a62351c6a484e7048e186476b40b58baa1be42e985970dca1fd41a8834f047607dc0fa81dd1ada188c0a38901091639b40548eeb016914964368e7089df1be429244ed819e02ba1fbc8e514ed0d2e6a283f681fb03f41a544ab8956270474d8b04896309f401244ab93820084582428f8aaa4122137c3912415030e35d80c31f45090e83282de8213194c67784b102121a6c888867482cb0a2413a802c821304240b28577051e1a7c3298cef247a15aa084c1650ca629243088243086e31dc0848b168487194c5248cef245a17c430881650afe0a3c34f826f19d2090a137c61119f2305a0b2c65304de0594305426f8ca633bc35a880f04de0ef20b2c4ab0ca633bc277856b19320ac40b2837a8957194c6778697095a1b7c27685830a4615aa147c6530df2414434b8ef509de44448a7860b0956014c147858b0afa1ef4771428f8ce60a3c13889e6934f2bfc3358b0293470c048bf41e78dba079a4cdcae904262a220edc1db03ae04144f2499984a6033c1464869a1f6430c201825f10d1119e33184668f5f1bf435d899882f716bc2c58a6a814f03ac7518f1705aa12d405341719456344c3d7817102f631fa3d7cd130f5e31d249cc01b1271266632c8e1a93170d0c13e8a7e931346944754979804e006c14648cb91962552304c42b091a18224bbc09f16bd108e29b84230ec125ce388802d05120242450c6b5114226ea4b8c2c50c9911467f484510ec125be3cb82f292c70b148e9477b8ef61a520dac59305de26ec2118536826b165c09a902c821b04340da91b884672bfc5088b9f165a13ec872840304650efe2c98812815302a447541978a0a19dc6ae40a9923a051c3c180a914aa2352033c6530f02019c59a8196821717b475a829f0c5213cc08583bf0699042e14f85ed0d763ad4085862909e639fc2b583ef0c123ca405c45a78b4e1232432c6090c16014c509412f825e21923a0c591035a0eac3a090aa92b726cc0918b5892772d5409189ae926b0b14493493393f2048c4ae493193fe003a00ad0fb002a192a3f5c5130fd6204a1dfc3bf02d20dfa497c95d022e23aa496d19314751d3614582a308720f8c6f9414f829e1d32492d11d0961248e09e842d1eb923a628b88e9086604f429f48ed8206385a472ca830c5e29f21f1c3e3171a248c58248e1a026124a44dc855005921fe2cc84ca854305844ca82a106f921ee2168fe490c3)) (q (ReplayFast.packedGroup 6 0x42bc2b981e284b7163c2ed41e38caa228a080c1e3013a195408088630b1e228a0f1c1010b1e195485785730afa0eaa080c6550b1e04040f1857d0dce1afc2b941e3813a04042c78655094e078c4d8825b1cc212943508c8721ae096c00e858f0b762f0c078885308762d7a0f1d2730779040632a858f0dce19548c586b3134a02742c786551e2a220a04fcc1117ae2fdc5d58c0d1826305401981e3078e040204ec09f013a163c17781b1053a026482b80d4853b02742c78fb8813f02742c782ef036202641668fb901a9027604f858f0afa129404e83471ade0e9c1d58b0f01320ba204ec09d013e15e425384a50afa163c32a80270036313c6b783ab161e2bb404c82fb16be1fcc14e8167060e03e214ec6fb0df208fc7a4801b0db61bec11f8ff722e6063c303814505420c3a04ec09f0af2129c252857d0b1e40cc66681f915da29fc72d829d005a04b4081809d1e8e09e204fc2cb0b1e48f42c0852105de027c44d42ef8caa462a174c65505ee0bec5af82cf19190b2e0678572858f06b449382c5075500563328014857f1e0c26641db8e8e076a10ac2150f76173a146c2cd07720ea2051c4d5014647ac43f41cd809204140e681428513240447f402b8056007c14642818c3a0fda13bc09b05ed0496140828904ee27bc3698b45024a39b466986dd167e33145a1412585121b4c5a2839105022d04333812485030a2415f8a9905020ebc369826f168a0e945a0896316850afe73782888503033c527828905020e441e486ed064e1a9c362835f1682097c73f4281851209dc4f78661070e1fbc5a24277851209dc7378a9884ef0a2415f8b4505aa00944c3828104ee248215fc6d3051324045a34281968a0cbc16a839307920ebc56142778416463a120c0c506320f9a11dc0cf028508ce2fe875083cb13d406a41858206010c0c281e483eb07d48dd894883eb18c419b4107828e050c08385368297052c1bb41e5819e0522080c5c702fe1ce408041a197ce1b9a00ac5e30029059631792b882170e2c08540bb8176003a092c6771bd501660d683ab03d20ffc1678277051229e402c409d80ce1a54007893907e212943cb843f0f6a212453f87d714f207cc5e1409184da286a02dc09d086a134a00bc05b0102005a033c067199a412c082827d0121019e0338165014216744b9812521a9059621085ef1ca1019e0338085805600a400f886a80cf019c8cc8cd300dd019e050865b2192019c6bd808502ca39041678848810b196c35d8fc9226a17444104067801e09044b9898b110e12cc4c586bb0a4606ac0fc869508d21adc3038a7e8033068455e805f135e019c5aa8019170e0844067808514f903ee42b83a681bb08441e7828123a900660fa801903ba019c02f893b135e2d546b38b9d0a0a1a9c9528234810b39cc8f1850680cf02145128066810b2e4c00c808503ba2e742828b1f1222017c4e99030810b068455e805f135e2e1c108801900ce197425a82d5116639cc1d783b107660f3c1d3819f173a495c6788fd70bc60b1401c80dd0c9a19b476d40678342006416a8abd00be26bc4598b2d00ce2e1c10880fb0cae07945c98e73075e0ec41d983a7033e495c5ce8fd7058a02147e988930f161ba42e641e5803209f407d81a1157a017c4d78067170e0844596870115fe13e480e85cd20d2253a07dcb9f165a019c5c384fd03422af402f89af042217342d085a310a62dcc2c689c480cf2e7402f83eb00cd032e162872c80cf00640ee8b9f0cca2cb40f2849b057e2dca00cc0cf14fa28440d08abd00be26bc00c893b1976284402f89af00322d540678a7d127649145c981a1157a22cc5ce8d670fbe344435586ad0d4e100c12f852f14be2e7c2829089257225b4375864b076211f44b280fa803308cc5c98a251422033c53e81a1157a00641978b9f04662e4c5998653109a019c59a805f135e2cb4055808700061d840e3820b129d019e3298b3503422af402f89af0222045c40a894f165a019c177808715fe2e1c27c8211019508ce0678a7d11ce08061af83650d5606d608887330c0500660678a7d1422068455e805f135e00645c988e7058d00660da8b2d0b32033c53e865908620ba4100825f0506216400c4201836a2cb40678a7d1422068455e805f135e240c63c894f022219220dac0cf1422068455e805f135e12d4043850304be239c5c983cf05c2084410582c5170e253c584859307fa06d4599823281974394201833280bf017c0d08abd01962e7c508832f04022e4c0678a7d0eaa41941e4405f819608045c981a1157a033c53e823b00be2e742f1840321f6120c3018007075e097c21484190b92212202fcb9d00be2e1c0658b9f165a13f411d8403019e0b2c53e423b819e29f40658b9f00be2e1c34a8b2d047613f45ce82cb898a1e94041849b05962dcc5aa835502221f7a11dc2011726371c8d8420180be2e1c0658b9f07e62cb427e823b004a0804162865b173a1aec0d0843916e61bfc89a4439893649bc404865087e7032c02f81a10dfe35a211dc05f096108060d08201157a492c1d2420180be009432d88f8825706a4400891b0255032e02f8025173a2e1c1008b2d07e62d5421c8b9301961e640f4823a8873017c5ce8201165a0fcc5aa8025237a10e41628fd30932126c2398b728873097c66743f3973a0804596805f004a) (q (ReplayFast.packedGroup 6 0x50e6e3878d02d2059c04f86bd032e0da43a2814300920bec7928fa10dbe16642c683df120224940aa8d7f191235cc6c38cdb1b02077c119419786ea0dcc4db836a8317059c11d406f833a196c5908513216601bc486409f8a261af4423809f02c20e4c1be8e931025027e42383910d7a027c7b18853205e144c36680cf02e204b436a802d0dba095480982f9039a0eaa0b8c0f90285049e2fb8145003a238207ac74701ea01e206bc41b1fc902fe3c681670a261af472b8549136e13c40c5806f089246fc1c0409f908e3e8200dc16702ee049c0fe851f0a92118407c87a10052006c0138f470a4a065c35f86e10d7a1b6c3718f510c8e134405f8e831106447c06b80f1032a17743db8163013d02fe37186e10f4200a432384d103fe026406a83c1035d027e35f86b90d7a08fc0b8809f03ea02fc4c4419782ce147c7a3812702b505de2458e56824f059c00d80270d76049c2458a40824f03e400d80270d76284c64180cf0a3e42cc0b385df084e24042a4842b03fa100c4e08783024e16bc0f186770a0a065c63e8d1b02ee15aa093c783047e05c414487df125503e607c8127019e051c215818b8d7a059c28f8f4706a505561ca831e81f305540b3801b1cae01bc0c580f90562066a07cc06f01f206fe1c588ec81f300a400d8027075a055403781671cae062c0df8127019e051c28f80f9047e1744859867d0a763a9a0dfc167167503e60aa81671cae01bc00d818b019e00a428f8027075a13c408280f9216619f4753809905d60a8207cc1671cae01bc0aa8127028e03e400d818b0a3e187c34d40f9803600a40378027075a06fc07c801b005201bc75a843c81f300a400d8027075a08140b38e5709e210c474188ed0cba0bdc15a80f9161d055609381050a3e033c0a3853507b223b42228ea705360adc0f98155028e1af4461429b819e051c35e83d902ce395c28f80290036009c1d684f1053e0e041028105057a32c44614239847212ca0cdc51f08922d2a093c02700521d840938e5d12720a6c32c916700dd049e8f3819b024e0a6e35d860720e5049e0b38027003626540cd8e571cfa122c28f85650a92117c0148761024e05ac0888e8321e20a9c41685d905360b5425a8205159e03541c2857721ea0d4a2bbc3650501066e1c7819a88bf0e3c12f819b82ce0dec5a5802900361e3c0138e57075a13c422f82050336035407b82c28ad724744a990bf126d1586010910f0da20a242b083da8a7f1e0c1b2453190860092297c45911e9149622a8e5710a2152a28bcbdd0dcd088649789c683cb07e40f2413585e21b34433853881470884753404b8ff204d42cc8517009610c432c8137136e028a28ec0cf08d10a6614c895689e7009c096864489d74a3c1e7433383ea033c140811d0666045c08884eb231218d2275d189219a26a20fac1f5129a250c072c63b0031036606c80e501be31b206ccc8b01b2337a26ac11d0fbd134e00c90e716522db49178b968443009c406893880470884011424985fe092483f41f39f7601240a387d30e8d072e0f981cb0975041e218804b10be013c08344cd829e10c4165887e820f041c29f44b393822404489410186ce040218cd02f0dbe1b520f9c1f306310b2e165868080b7167402d44b18b3623a2226c38f0e0502d605a881a85230e3c148438d871a1132254c02710a9129e136825c88d3240454144638dfa19fa22dc5f9095110ee32a878482df14740b740ed8f1a03b221cc06719f510d669986ae88533e8414543ff91de1dd21f9c11d116d0c4616e91d480e3045c3a4405984de2704038831108060164218890112fa494c56d43119382016421a84310842019c02f82710621017e363898280b31aec1f9890116062b3402f8cd3003248bc573859100b1017e566805f0be2214c936405f9606116c4c18ae7033e48bc70a925b00bd0fce201890107e50fde35d886487e70fcc4ef897d159a2c0c93084990be6494c56d873b0a2a1684859873100310fce66983f280e309bc35d83f700e218321fbc9c10bda0fce4808b0307e3400c00c405d806a01744d14283951e0cbc4ef4071850601c21f5c1231a221f7c12f84031ef909be13786d307d509be1378a89120239bc57c43eb92022be2137c4ab07d60e941628af51202474c1378af887d70ebc25583cb1b5a2bcc1f587f712150fae1e283eb133509be1378af287d724048378af887cf0e2c7ef43dd8ca60cfa1edc901138229ba11ec267139103be1a1926b076e0e2c05c83dd07b6391c37e81cb01de07cc226823c877b1b9432e83fe870f1664452433780420a04199833700310dde47589c7023a27e219bc11d03e90cce010916c8633072c422430f80420062177c11719750b2e00888c68513270414441e383c60b2c2ea41998332254a174c0cf14750b2e37c90510b6a16dc64c429d8cd602ba0f1c6530df213ac32986f9016a1a5a080c04f0285027648e8ef311a90046067809d0202078c008425b85a2415a04ec58f0caa0a7404e804d09a102762c78101053a027437c802504b61b6c32a918b110603c434d882b13190a7606781e284b7009c36042538c2e243a0f1c1010db602742b9851b094e191c4614101813a040495a829d03c6040404e858f0caa42bc12d802b0c8e094c1d542a190820ea2129c2531361078e04e858f03c50a7604e858f0caa) (ReplayFast.packedGroup 6 0x9f40774045812a2102005c04501c201f43d980cf101601ec0828117001501f6067804501020414071807d00f60e840e281110631011603f8045020a049c7ec87fa80ff01ec03f8fef01c6049c0808fd9020b041407087cd008a1f2407186d3208a1f8a040c10501c201f403d87cd10163fb441240458102011409380ff201221f2093d06f01c50206022810500fa0204093900d0fa9049e7ec804501c201f4040900d104d01160718105025a04bc093813723a222542c5804523e504de7f18fd90fa1049e09780e3020a04dc3f088b91a12162c0934137826e038c09d810500fa020403d807f027e342432b858b0b1a1f640928fed1fa647341ed888d050e1ec209fc08100fe225c2c58fd30b5a229a09dc6f30dea225a09bc0e3020a04dc37988d0826f39b4071412f825a038c0708823025e1b4c41a412f81c2038c7f18819105104b607180e1010201fc2c786cb025a20cc8148834825b163c07186cb0cba47cc096810511a504b62c780e3020a19748f991d10fc2049e7ec889481c7049c08287e700fa01ec0e28111113e038a093c1050fce038441c807d00f622247ec889d038a0444804903110ed038e43b8fed01c504164e08127100e0414070883900f601fc7f788c503c622b482a80e2824f04144e0807d00f601fc09381ad117e04b46688bc50b8a34e4462873d0cca3362096c127020a026c04a88210b6216cc06a82cd20ad049e4e08889138204b2082c9c1024e22240828807025b01f40408fcf009e21da093c9c1204a0ebc082880701c220e4067881f113a154c73b81110f8e04c4277410585aa0092080c6d3112d03fe0278124814b02942ee40e181c2087c45f80e11fc222b40f191d11189038607f80e11cde403c44440ff9cde2272070ce6f01c10116067804481c3038431687e681c30384071c0cf103d038603e807b01c6201c7f68877038a03843bb40e3a3f221dc040807f04d6231481488be81c3100c040807b00fe415445692610862217205fc3b9027502ce35e828b1881016602c8a3a813f261454a821116450266116828d034d01be4a9819920522552030d03d0059013e030806f016602dc02785130d7a38fc13f8f4702ce3242027cfe51b8e013c42980ff0a26062c7a3406180c202cc03785130b36267435e8e3f013209fc6384061813202dc059806f013e144c35e80bf10a638fc0a2827f248e0fec3c6823f01c6033c1da814f0a7a018437286df01c20acc84c8747060e0aa406280c722421a84139867b1a3a094c4c040e1847e03840038347020903866c38c951bb2377c0708dd281c702fc05b86bd0a2601bc0598099013e09fc3c68853028a0fec71f92470bbe056c080853d056a08fc12f82b1020a04fc6cc8c8f1b22365c0718d7c820b1b947b48006817f02640a980b7016601bc28986bd10a609fc1da85130a7a1b7c0824099816609ec05f8099033645ba04cc8530d7a144c05f853b0a660a7c0b383810cba16645a583d3013e40c429e877d0366059c32e83210dfe134404c8371108102fe28986bd20da02cc05b806f013e1c7c21e80bf0a7a10a430d806f0a261af4836871f053e02dc04f812d037e059c1c083af200e050a05fc5130d7a41b4037843d016e166c09380bf0475049e28986bd20da01bc21e8fe4820b0e2c1a1893e816f02dc4f18fe90a261af422491e6816702cc0828127016f02dc1488450820b04140598e7502c2144c35e8fe50a6e04dc372849302de404c3b04127820a02cc7cd8fe909e2058403785131ef63a9c1f788130ec200b450786e50c7e01340238f2d05f61ff40ca4105816603660b085131f2245bc7c18433033902ce05980d91b8e106c2898923016e04b401682970a2602cc06c8dc7020a151c8d984550916175a082c0b301b2371c28981050702152c1028455091632c40b14105816603646e385131246106c05b812d005a041408886bd202615140b48f911b8e26e43ce806f013e12a41d2883d08a619dc1b98cb10b6a049c01086170031049e201856109a5041605980d91b8e106c2898923016e04b4297802c81b302cc05b851301b214dc366819681b302cc05b806f0a6a214c06c80ff819e0ed206cc5131e8e11640978745091d02de7c8806f0a261af481780d71fca214c07f86e5085a006c29981268167144c08280b3016e036429e86e5053e0e2c15c40d9816e02cc14f838b057502de0828fe50166184c0829031013e144c35e81af0b32166c836823f120218840aa804d008e13fc14f83e301b2366c6cf8c8b1aea35dc24480b6835f144c0828538828705541e58ab1151e48c454a40b38166144c0828f8281670414037809f035e02cc0a1826e835f01bc35e83bb10a5050e0308901160617cc4d38eaa81eb24041f140b3820a01bc28986bd10a60eec7ae853d01661b941fc81268167214c082806f0a261af47ae853d01661b9407a801f024d041603781050cba1b94227410580de144c35e8143020a007400f804905f6214c2fb81df089211741c08345108104160d7814301ea06740f9806f005a04b4082809f125209bc8b7890109261a3458185f3242d07ce0a18853035e17d43cd41df828644fa0d7c1430d7a05ba070c0e105250676289854b0a920fbc507819b8a261af442988d9097e03e20a1c06f0a261af40b3814300a23d8c21e802d202621240cbc0cf02e1))))) (q (q (q (ReplayFast.packedGroup 6 0xbd416288930cc2363428c40ab815212d406780d10f06235406380c11256250414487c30bf2002c3ef83651ace0fa401f86ad04960d646d88551082d02a6067828901a21e0c6b880cf051203443c1892b0fbe02a4475891d1256100c2099131129102a648e80cf01a2051c3c188d5018e0b5404380a9057e031407890d91e3e02ac00e82d31a5612dc6978d3f05ae34da068c0d101820092068c0c70932003c063849908e60662063c0c701a2255403481eb1209034606882c5018e254c7e991d3025a2522068c069120a031c49580c101a2097c1a480e312920d0c7ad82f3123a232c0418a2081c701a44828541018d034606380d100d2150448240d180d2241406389490686254c49580cf051246f448e836521ba1e0a063c0c1019e0a2447580c701c60b6c06840e392a6033c09380e31312194432785df14921462063c0c7024f097c071c0cf05120304068c0250a7d031e060802511d6033c3c18147057e038c06880a90156289c063801f095a34b416b8d3c81a3033c3c18127098e03447be898881c7033c15f88eb01c6049c26484c705c6254c0678d251311049e06781470f060304696898907060a2c6ac40e3819e051c3c180a901560314063801d003e0b4c2568d348183033c0718127026e03040cc813b11d602740a18783028e02a415f80c5018e02ac07884af003a34f469682d305ae34d20a1c13b11d6049c0608199026e23540af891c8277038c03480ef1209030606780c112aa078c09d81dd131104ee060895503c625240678127123a254c8de892b0b5e2562060c58b12a601a448286fd0cca04ec2d680c1129104ee2a68137024e027446a80cf05123fb40e2892b022214548dc413780d224f4482412780d2241449e80e300d224140778069120a1ebc0a180cf051226241b24109893204062018f5681c7097c067828906ca033c0348905022224f409d40d1819e0d94144406f819e383c1444069819e0a24084895300d2255403780d1020204dc4a080e30b3a120c1d78b630e62006429883a7024e06a412f837f09fd04de037810100d2255432b8109019e1be409b891d0142003c2518572826f254c068894900d225540378657021224dc24d929c820303444a4806f019e0a2446a8101123a495409b410180d225540808109078a10ea0a1c0cf022204ee8188782820301bc0278100807700ec1b24101878a033c14480d111aa04040aa83cf0606038c25a894100d224ac3c18d11007700ec8ea40d180de01a44aa80cf05120f140f1894101a2247403388d5047e15c449581470eae0a2c67340d1821224dc034895503c62504037865712a6126c068833f12562d8c7cf40d180de01a44aa84b501a101be034895512a6042406783c511d601bc48e81990276235404e92610982100c0a181e300fa25040aa823f1b1247540558b330f05050e47580cf1292262475592910a0504ee084806f123a254c475806912aa24dc0678289004a078c4a489890bc629341b2860306da24aa037c06912aa195403789490d762b44067828900d2255403789490caa23541f584cd125501be4a988eb019e0a242f18267019a235492283650c0624ac08888e280d3033c144806f129204ec03488eb047a033446a413b80de252434189530212066428c8eaa80d304ec08880cf12a601bc4a4868302861e0c034823911c643ea0a1c06f1292033c14489530cba119c00c84a7027604442f1868310d2120c6398239075e09ec3948a86827701bc4a48109019e0a244a9865d06ca0d8412f86a708ce006414f841506d60e9c2ce80a118e606a4027877880df033c144806f0276254c0a183610d4e1aac0a7cd21028b41943df414380ce04441c38782827701bc4a981090332437c096406f91d60cbc34183c500de247409d824308dd04ee32c895304be459c1c180190966198c31b92b880df23ac4a98683021224dc25a849b21be006409d825f12c2100c26182db00dd04ee34183c508de41947064137809e24aa093c109126e033c14483c512822d8c1b28111117a4382084c0cf051204244aa8127129204dc46a823d11d6254c09d865d028624ac3c18d110fbe17f46624143827604240678289024e25244aa813711aa08f447583c50a76135c37f413f9d560a14375413b824e25244a981090a32033c14480e3018303047554137824e252408489530a32178c4b88862824f04241e28127026e1bfc48b8024826f127c093c12712a604be801812d99a60062093c10912aa23ac19783c9075e049c04e906305c1049e084895511d6033c14488d5024e04b41f5892a825b033c3934127878a05548c74109819e0f14008891d020a078c4a0812711d62b5c46a809d02aa04044af81c7075e067c3c1858d0a2a04242c341278022041409381e911ed049e00880d0820b004448e80cf0512252408288eb024e235492a892b0406038a093c011019e0a242c881ad03d2038c36182030b620eac1cb82cd158904160088949019e0a24133891d12a6038c8de858b088624aa080c90502aa0f2a071c941123a25244a981011256495420980e311aa1f7c4aa88cb02221e94510819901060d52080c94912a60d6c2f1804f131206d41b240e392920d6c8de825f1312195c1a382f5058a038646788928103292c4b48087138d01fe29d814701422a92005c901001501f681b82ca80f7) (ReplayFast.packedGroup 6 0x5e400b40d386020a5440840b3890211e45de40238166008c4e780d301660f440b4812d176505a605983d507a2034c0b08bfd0d7231040bf80f79202005a069c02301660df41e8838080470a7c01140b3816605a401186b3053e0e0410285488167008c35880b301a60902059c0b300460a7c1b88c988167008c35880b301ee0a7c06a845d0c5102ce01186bd228a0164059802121fe06bc63140b380460a7c8f391450dc61b6c2ee805900461aec35c86bd01660a2c3a682b718063a640aa87b51251032e33b85051889008e06586bb0d72092c11d833d000e008c1c586b90d760ccc37186db0d7a1b8435f8517028e133c12a424b84760e2c621423b9202032c12586b90cee08ea125c25d06720d1412586b304c203540b485e5236646fc58b42618d761ae4065800704961af4359845521e6151c58382b3055a0adc713809d07c9097606586bb0d72001c12582550bb20e3c18b901884ab19a435f86bb0d720a0435e809d0666301a125c0cb0d661f74125834506723202125c24b0626415a125c6e30db638ac2ee423b8a0a31a2113c49700b1008e03b802321e60d32096c6bd030a02aa065c351019605a429340cb8db61b8434b80cb07020d443598a810a91049e62f8bbf00b21d9c7b8847b18a1032e15682a5062a0d1c155835118820c943598c0f1886008411390f301aa46cc0b4820506f5016602c83910dae0162064c593024d029e08b836480b3240417480c909560164053826104de2c0c2f990e2814f032c4be826104de032425582c7160501661ad80a70192016454784ab019625f4137812d13be0a0c133918f06ca0b94103811101064652096c26f019212ac065897d00b22a3c24183af0475032e06484ab0196199458140cb9606032402c8a8f04c209bc06584ab1096224c75582c5074a0ebc09686f10dda0f2c19884e30d4e082458a826306bd08ee1d289351605032e02c8a8f019212ac11e825c80b3032c0a980588197054c51d80c90956032c4ef823b088d032e58180cb02a628ec06484ab0407199482e804f071a0b143c1823481970324255893d019609bc58180250406005411dc35d235d080e49e802516062bc406484ab159a419c1258ae681972c0c49e802500ce080c49e8025019212ac11d886301961eaa125c23b0af5080e49e8af1159a0324255906715cd032648f80cf1476092c0f1826f0406277c13380c912fa49141b28adb04a704441af86ab132628da064c24b03c609bc0678a3b0406277c13386f90b2e094c2d080c915b60d9482c892c8193078c37c80c910a61e341fa871e84a7092c2cb820313be078c13786f9019e28ec1298ae704aa2b6c0648acd16063884286888e84ab092c2cb81e304de033c51d820313be099c1298ae71cf20d940cf8111198e24b2101c24b03c609bc0678a3b04a62b9c1018adb0a1e095469c834708722b34151926700e61f7a12ac24b04062b6c0f180cf147625f412a85a124a635b415142558496080c56d8b0304a62b9c287824b019e28ec71092530ada2b34201874284972a3c1298ae710962bc4125897d0422168c58180fb1ce617340cf83b31aca40341e7849b032d092e012865704a62b9c57885a30496126445585f28497094c5738f9f0495094e17482530a5a0954130c5f904bb0d6c02c425592fa094c4ef826f248a167c56d425385d22c0c0f9826f0e8207cc1378011159a25f492a824b809e2b6a11dc5a103d612ac89e823986ba00620d7c557035d08ce7b1844a83fb0c441b241f383e635bc669834710c209e20f9c6bb0e22196c43285ef0d6a1db41a3827d05f6013444d81670a9107a688e82ca83bf24044e08aa0837f09d412e41af8aba04920d3c6bd0a2640c439b804f122213cc46c419d8cb229b2053c5f900b1002e00580a68337002c3a5400980160022006c00b001906660059180832f002c438419580163cc20c5c00b1d7505be0058db682bf002c395415b80161cd20a5c00b0f45050e005870a8277002c383413780163a8a055c0ab188104b61e48a8e824f228421185388213162c2d78508820b2d9495d8aa881e3013c59e40d181a20b6c16e8c2a81a3302c16c8c0c818f0c3435e861a815701cc5ee40a9861a0d9c52d409d83ea052c35484350c5e0062037c06f1b961a2c6f2406f8d0a1a1c6e440178182250403489550152232c48e89530a321a4400b84990f4a3f748148eab0c96100c16c89490bbe3944475401780d202a40678519002e027428a858d0e76161c2d086eb00de26dc09a804f09ca262204ec0c1128201a44aa80a9123a005c0cc87a508063f740278dc7013901a6054891d018225044a980691292178c055893703322d8c3288e21058a1a9480692b3105d02ae0828069802e0f7402788d511d602a448e8017018225044a980690bbe179c3c0801909660e7438640698152254c3298069120a1bec00b8fbf0332158c32540a9802e01a448287cf002e16644a980cf05121464054894901563ddc87d8eab021223aa055c0a9002e3e4411c40a9818202a403380248153005c2cc80cf020d005e05588eb015212d4067828901a223540a38783018e0304495836504be262413082650cb20e0c8b3828b1b62429c67a8511126e005c201858f17063552055c0cf051203443c18d710155038e2019182815702a432e8069120a254c05589490686)) (q (ReplayFast.packedGroup 6 0x6000800d80461eda000c08d071e0084000808b00b200f4065800d00561ae4017868b025900be35d86b10d72317c86b83328057003404680210002022c02c803d01961aec35e86bf00da00ac6008be318be14a40a3907b0152040c3bd8bf1092205cc0b4402b8dc61b6c35e86e10d7e1a2c60281a1185241ec08187ad17e900360468001011600f406586bd0d7e0034612802f17c6051c01581b7039e304c0448bce805f00bc00686bb0d720ccc62f402f8196022c0d780588057008c20386bb0d7a1afc0a380a9036e073c16a808f179d0036045805901961ac486b803d00421a24345808d00460004203808b01961b8c36d86bd0dc21afc6148c69001a1c4c39f806b17a600cc09381a0801b0c0402a802b18ce1374006814b189207bc1b98bf480573af427a8ea5238630b2010c02301960b041c5803d0196022c000802b005e0c0435c838f00ba0084018803592022b02010c6e30d761b6c35e86bf17ee301401087b917aa14a405482d500fe259c8788bfe8063240435c86e30db6005c10985dd171900be0118407184a2fe401a8037006200bc6108bc902d625ec7828c2718461c742e384d91f3900d603587130e363b143b787ed183e0dcc3af8bea805f1aec35e86bf005e00cc01b8031006a2f646108bc9181205240a381cd015233347a8402b8046032c15e808d01961aec35e802b185202cc16a80bd015200843dc8bd8817b032c046818f17b201cc61340b3811a032c0158c29184a008c00084070116016401e86bb0d7a02cc0b5818f1e0a2f6424b84950e3a00cc02983ef0f221fc422080bd1ee902ce35e86bf00421ee45ec8147036e073c5e4808f806241dc39f402b80460004203808b007a0c04015833502ae1daa015c03d011a097c35c86bf08d20004045802b00420e3c3dc836480571aec35f82d512f200ac35c846904be1b8c36d86bd0dc21acc047904f169a0e3c0638947023a0682047c6b90d7e11a435d8b99011e034c0199178811f1aec35c88b11731023601180cb058100060458227177a00f4000868b177d000601e806d00a602cc5d180fd01962eb41808bbd01d6022c35d86bd066a1da43b887210f22023c1368001096a12e47a88c8d1775000601186e10166022c5de803d01d601b45d1805301fa032c5d68301066a1da439087710f22023c17b8db5011a1c5c26c800117822eec30991c4811f1ae435f84690d761af43cf89f7142e12d404792490a1503f635d82d505b226645d740b3977e02cc5de897b17761364036803d01962eb418080eb01161aec35e868b1b6a0cd425a876b21e21dfc1f78bb90c323bea059c06d0d761afc16a89790166032c011838f058102ce5de803d0d7a1afc83d8ba5177e1a2c01087b88117032c01182bd08c21aec35e808b01662edc5de91ed07de2ee42368bbe8167022c5de8479177d022e04580fd189602cc62f4127839e051a07ec08b08c203f462a847518bd03f635d86bd0196008c22b8f6681171e4c036c0cb040900f60118c33176203f40118c331762101c09387190e9e032c02c803d011601b40db8c2f02be1ae401186bb0d6230dc86b81f482bf008c0c3818f186a2fb44eb8bfa80db022c0118c331762032c60e8407007a1af435f8147004630cc2038c2f030e063c61a8bed17f646340f083c900d9022e0118bdb00e630d201ec1270e2a1c84011803d17b605f461a403d82d6008c35d86bd0d7e14a40a381b702be2f34018803d011630c425a883682bf05ac35e86bf028e008c19481cf02062fec0b98bec824f008c35d86bd0d7e086461881271f621cfc0358f05181a2f34019816b17b630bc0548529028e028441b4127804603f62428c3481970a7c01186bb0d721afc0658c3318be0a040108255049603f41338b99065e0e2c55c40fd80460904203829f0d761ae40658c5f000e118412a824b1f621c6c3b782a718661af437086bf04ba0bec0b1838f066e311c5f18f59028e073c60040cb8046090414f86e30db61b8435f80cb04aa049c16a838b02c60e3c1ba83a702be30dc60c8c4917ea0b740f68bd3039a072c0d0816d01f9057e01186bb0d721af435f8021066e07d40af8bed17b605cc0a381c917f5057e35d86b90d7a1afc3458b9915820b9c6088bd7078e051c0e48bf6824f09541c582550196008c120829f0d761ae435e86e10d7e09840b1838f06ea049c14086690042097419b81f505f605bc345815f15822f5c60883c709b6073c5fb416f80461af45ed8bed09b6073c0b98bfa82bf1d6438e8791006a121c34587f1017a27b490441278046101c02a8c37183231245fa8035060607b40af8c69238a049c62d846109b205ba130c0cb00460904203829f0dc20bd412e8c37183230b413084610ece049c82f8c6920fa316a130c023053e1b8406582f504ba30dc61682ff0482306401a87f10d1219dc634425d8d761ae401088fa84ab032c01182c281970a7c1538c430d720084065424184820a9c5d94241853e2efc01086b90d76008c5d88bbd0d162e6446086bf050203ac37082c317560904173826705f625ec5dd816306ea13645da8ba7060607b409b424b98260a9c61f40e58c5e0392120cbab0bfa2eda068c02301a22f345e382d7179508ee0c78638840b008c15e41af8d62435a0bfc619003105e65f0861917b105a635d86b908b207d2096c901180a) (q (ReplayFast.packedGroup 6 0xbe162892716ed008e10e91fe801b005400680cc802b00ec480802f16f222144cb803d002a010458c88f100462cf409192531ace344492a8ffd080600fc20486ab0d4e097c5b6814312c21d945bb85051a4225943df830912da0b22011c02f12022ddc0178901008e2db400a803b00822c645bc80370046199402a8a0112da057427d805880ab03240df83f0808f00bc4808015132e00f401d8b79006e08f405b8a00808300dc06c803b120200bc5bc8997007a005459e92531a2201045b6823d0bfa2804006c65d00190106480802f132e00f459e8d1104be494c20180370cb21f941cc860e807b033c01b802312022864532403b806e2404067824f14ca008c0f18901006e093c5b6899705220efc59e81230fbe100c208900b00b1005600a80370046240450c8aa8806f00dc480802320de030201bc901005e033c5328015155213a44cb4031a3c60702017d06f004500ae0738136804700ac369802280570054017802b004600dc3298901132e033c532801503e6280408281fd0222048c08b884d167a01a459a803116662c644dd802d12be067c7a440379202033c5328997002a008c3418b6d020a39cc1818037167a048c92a803a806f033c4808997002a2db45bb8e73020a0c0c2f18a65006e280413381b503f900de06789971ce60ebc53285e30422221416a83a5058a19347e983b30dd203ec2e6819f19e23f5c08f878a8067099c100403180fa194c218887e805f2404554402b92022d92011c901005600bc0118120805f00ac4c8801512d624044cb83af0796084c73e88cc805700ac00a8901005e00cc01b8aa9139a00c41d78aa7002a199437686a71ace013c0ef4037920200dc5b28031005600dc1d78b6110f219941e58b250792083c104832b0de2138c0cc4037806624040158015042239cc1d783b307620e9c1d2819f058a00c44428b770cca19340e081050d4617a42f5811f022a0cc42d2818a806700540678a1f07b624045328e73075e00c61d3912107220dea017c01513822aa44ba8b64805724044e08b7880470e444cb40218dfa0f9a00ace6f120200545bb80cf14ca247c1018b78802b005448f8b78802b280434180cf14ca00545b68b7702160fc200ac2670cbe08e2006ccc516ed002e24685ef0be210dc02f4007802a0332001c6370c820062000c00700061ac490280070002000c01186db0dc21a7403b800d00161aec35c80211872314c6308c69188a1a2c3c382b5173217f460d402180161af4003800100ee000c01186db0dc21a7435c850508ee1e1c2ad8c371da6317a006c001000e000c245901100161b8c36d86b90d7a1b8435980770a9601cc0c28be917c206843c3802e800f008400180010d62001c01582af0c4d001e00180230db61b8434e805900161aec35c9011000e31642358c5e8017000c01186db0dc21a64005800300021aec35886b90d7a00346318077030a31045f282af0c4e0cca006c00300021aec35886b90061002e00180010d761ac435c800b001a00c663180070c4e0abc620400b8006008c36d86e10d321acc2a5884f0016300c0fc800101e61ae463180650d7613c406a803100ee00f2018c0030d62345a005c00318ca008c61a8c630d0e11845f98057060a00040f080310916313462e84df032e12f40058bd08063318c0018c650d72315c8088615061d00be30a8018805700c402c800300461b6c370869d0dc61aec35c86bd000e417c6348c3718be314426586890849000e000802f056a000c0398c63120200bc0008033006e0abc015403780e6000a019c00300662404000848b00e6008c36d86e10d421aec35c8c35006e3052001c033120200bc00080230d761b6c35c86e100060abc61a8c1518c600ac24586a1006f3174626868b0bfa2e62015cc2718c61ac435c8c570c5205fa001c02b000600cc00086bf0d7a01d401782af13ca040c013852900860eb4540838080071b84011803705f600ac0198901005e000437186bb0d621b6c35c86bd0342000c46e82af0fea435c47d40378d7224040158017006600bc00080230d761ac435e86e1055e011c02a805d006e2f5c2fe84350fea435c33b403780020104019802f0d7a1afc2948147047627940c28027006e0eb202ec001006600bc37186db0d7a1b8435f81a104760614602817517e9011e00080330dc61b6c35e86e10d7e011c0d089e5030a05da02ac001006600bc35e86bf17be08ec0c28bff02ea2fba023c001005e0abc019890100461b8c35d86b10db61ae435e86e10d7e122c3508629013a00642ee823b02f100ae0158033805e0e3c019400380462f5c5ed82dd000500ce0238059120200bc00080230dc61aec36d86b90d7a1b8435f82b50e8e076c17d878300660afc5eb8bdb05ba0abc02a81a1042e107a023c901005e000401186b90d7a1b8435f80f303260ad40c680790e8e007402382fb00aa0ddc73280d080ab1b8401182fb0dc61aec36d86b903422f5c5ed8bdf000617f416e8a0c807b0ccc0c181f4806f00bc000834b1ea500ce00086bd0d7e06440a3402f805e008400080771882310c00080230d761ae435e86bf0d6602ac4f281031e8e1edc04e402b80ee0002010cc4300b200ac02c8031004230ea018c0010d761af410d402f80021b8c36d85dd0ba603cc54081e506460de2015cc3d08e23102010c47d1881) (ReplayFast.packedGroup 6 0x24045c640df9202271a069c90112d1029e480898e8043240443940179202033c0578a5d24d60edc0cf838d002e029c4d9807100422e2a053c901071a005c06780af014e003452e81f11716013c85d8b58814f2974077890101be034c0188a5d04be03cc2c6826b014e0414597826d03120164207845a820b240452e80f304d6163412f80d300623e44457860508063e82053c9010c5a26cc06780af04be029c00b40f38c5a097c27680f192022d6468889b281bf297413d80ee81a701ec52e40d1809e2972065c901171600347fc839e818324040668d69006102f664980d48163240450b8665142900ee01d8468813306ac006407591fa019a02bc581001900c601880cf013100c60188ab900ea005c0678a77016226a402b81091701015e0068031157202f402b8b2924d6013c5cb819f25062d3a05ec03114ba2ae2058c031020a00945c080cf14ee01d400b810b001901d60688031817a01d44d480310162082c00b40b18062081c05880c1169e01d44d480df0ce203aa018c075135203045a78123006102c603a89a901822d3c09180b1141a0f145c08141018903060588a0d018201d44d483c501a62e040a080c5022e032c4a440d380ea26a40588a0d018e252483480b10182037c03a89a9141a031c4a4838f01a6164c37c81a3105a0ebc1e183cb122a043410381bc81bf01d44d480b1141a031c4a48b9901b3004c84440d380ea26a40588a0d018e03644a440c784160bba058c075018e26a203ac0d30b2e037c02780b1169e03c40508ccd00ea08ac0f380170806135206fc0d301e62e64506908901a603cc5cc8a0d172e1994060800d11520ebc1d983b115860e9c1d2838f033e0b1400b832f12da08d443782e105be193406f84d90236044c1f6824d0315042e85d811481d7494c201900b0545031646491d4813302640628b8101822ae44d48a7701d6005c084c117247e1d22075c0c101a30e3455c40c581822ae406888b501822ae406880c50132162c312813524d5031628a86fd0b16054c0a6875d018a09641128462818b03141b140d181a2005c04c89a9169e04640608ab9150a067c863817a81a303040848ab8818302644d480d10182082c48c8948818302f404c89a9018200c601883ca8183026406040d181a20ebc5c080cf14ee03ac5a789ed105a2522075cb81019e29dc04c83c5135216340278a0d01d62e640088b29010e091c4a482911025034604c8b811ce626a204cc0991572127c06940998132042c012409981321974050810b170206b44488ccd01a208a44a440998b22146c0d69023134a02644074115809e2d3a085c3c5020b2ae40f889451571034e085802507962e041098949026629dc10380d3021604540828ccc822b2e5c59486ef122a1a940888e21226e0032085c10b009e0092085c3af074e067c812800d1702034c73c8b4e820b2e040cf80fd020706b400640fd8b4628fc41740b18162127c006804f169e1974050819f10e903ce24f800d06822ca45cb80f1033e48bc70a80190a1e069c5a740f19652165c07980f117322e5c24f800d0cae48bc00c81a70756260c0678e61003a009c8f390e881e3127c00683a7075e03c2079c49f001a02c48f780f28163067c594849f001a2e5c05885a101fa2d3c81882570ba903f60cf9283001903ce0328b99165203c62738b9681d725d455c40d38b7e16842bd8a6081a316fc03b80d1001a06b466683d7204903465a7828f126226a2065c41d1ade3e6a064d23f1cf1031e5cb90030032013c5a781230e0a1fdc4a440c193520444091889f169d02f60678a76816f24045ad40b3a15a077a055c0570a620dfa02bc65d0b2a015a000c001046502a600081e8813b000446c408f80021faa046c0012481022e000911c811300044a84085800219e203fc001079901f60008d3880f30004509407780021c2203ac0010c6501ce0008e2280db0004568406b800241ca034c0010659019e000917280cb000446f405f8002431202ec0011185015e000910280ab0004809405380021b9a023c0010d6d01062c7800c807b00044ce867c801b2704006403b8cca02ba01bc63700b100562af805880270ebc416400d9202004c5b6803704be00540068b790cae0d1c17a82c50d3619844498b76801b00dc0098b6d007600f40098b6d001a2c642fd854f16ed00ee01b803b00262db40678a6500b2097c00a85fd01ca113400b84d501e100ee01d801316da2de431e800d1632103c01ed0fb16ed00ee0068b1900262db4207825f002a195c1a382fb0106131427c86a10df22d9201bcb7700262db400a800d163246f40784015819e29940068b1900262db4500826706be0d9435581110c06100c2098fe51679004e009812f16ed004e0098b791402005401b894521122aa201bc015128a0ebc0098b7916ee1994500800d16322aa419783a5058a193c77082e08027000400a865315a1003600a800d16f200bc5b68037019a00bc01d86950026014c028833a8027000434a80a10caa167421f801303d2134201dc085019900de0668695001e106406782ca805f000432a806715a1003600a800d16da019c32c8d7b005e1084426805e805f00540068b6d1af6019c01785ef0be2017a017c00d107e2db2006c00d019a0052006c00d01ca0054050865d005e0bdc424832706860ac455489c30791)))) (q (q (ReplayFast.packedGroup 6 0x42ac2de404d948e006201dc03b00ca11a201dc0f300621a0c03780030076013400c80e50d8a475c080813f0305013603780fd01e61a0c01880030076023402c806f0802163c32e8eab0932224c162800f2316132c0268091003600b2080c65d0d1d0236341803b01e600c40018eab093201bc31e8cf3120e43ec093815f080616347ab406f800603cc046800d00621994755849b02be19742338cc5003218f402c8459252e18ac37b82af00dd02360068661011a1bac35287c50de1023600685a10d0619dc0018661011a0f6c07980311d56126424d815f0cba1654662863d00b2116494b800f1d510236046800c81fb013c341803b02be03cc01881270306000c07e86e501e600c44498eab237a0b1424c825f1f6606c47dc83db196213f485482f281fb057c093800301e600c40c186830076241c02c87ff07b613f444991bd0f961312079ccd3000603c6801801881d313f40af408f811e205a046c003009e28740934065800607ac0f9812d0062178c03280d301d20b14449829d0032023400690bd02be0d0402783db024e08448248ced148e338a046c1eb00ca07cc018800301d20b14449866101a604b432b808d07b6084427540e980120e92032c009204a003432b8065009e049c1ed9215074d036e06d8cf081c3223c01840dd871a03da065c0cf02bd03062078058813f224c018401182be099c0b14009809e002432b801124bd01d627c805880230ebc008806780324294001401183d60ebc0ee801104be000c0f980750012218c00481eb075e0774008825f000607cc03a87a70cae0034044819f00ce09dc193809f250602be1e48156813f03f4092408980120eaa03ac031002e46f40254067910212a40444011819e00440ee800303e600c42f1806704be0d1c3f9869b0dbe470430185730201019e00483471eb500261a38008809704940ef8e73014d005e04f83cb02ad0026162800303e6038401840038006013c0044003802e04840798067023201d40978003006208f4276400380ea04bc025815d01e6005c090806702320cbc00480030a06097c1fe400380ea04bc025815d01e6005c090806702320cbc02c84fb0a064394349825f08062584001407581e6005c090806702320cbc1e480f3002e04840338119065e00241d783a5058a01d4018875505be02bc12f8ff080eb0ebc1d381a90012169c429404b8012012c09784b100ea0ebc06680c1074a096c01886dd08623a3a03ac0670232005c090908901e5012e0678075022a06dc004859900ce04640798017024202bc11e80310096041a03ac0f3002e048403389750231019e0798009002e048403a812f00ce166406780af0682045410887db0189019e2768017024201d409780f302ba019c08a8087048e39cc00980f680cf00240f1803100ce13b203ac00907ba00c4079802500ce3f44057406784ce094c1b24009819e005c03a8121025e002400680af030e019c382891901ed019e06580f3002e01d4097812101e2097c0c38009001a045467880dd00ce067c1de40cb8236005c03a8121025e033c05780f124a6491412f84030062297c4b081190032463c89e82070b4225d42ea811480eb01d4004800d004a40941d780e909d901d6004800d204a0ebc00b8121019e02bc24180748013046c0048115019603dc4f684ec8197046c00480cb004a046c2b4800902ee005c0908e79033e045407d812e819715a40bb81150a1e005c09080cb025e15bc06dd1e31ce5032e2b48177026602bc73c819f23de005c0908177022a120c1e5891502ba081c08880cb03a6171c29590a8801313b400480e9075e044c01880db0d8a0064859829f0a860e02089c0f304ce2da40ad40db802e048408d800901e603a41d785bf0226078c08c918f01b604bc06380e681b70ec41d983af0a1e06dc1d3819f1cf23f3c2ba86e901b5056e079811b04ce45e407886030a56024a074c017024203cc1e583c92112081c193811903c600c4133835f0d4e1192004c0170236048406780af05aa16fc004807d023203a42418dad02ba006466987f700620fcc07b40e9836e005c09080af05aa044c1d783b307620e9c0cf81a91cf23f3c2d486e901b60f3c198815b0f1203a41f4875b1f821284510840d00621e6402c40e989aa039e41680f681b70f1c348819501d21e240cd875b09a9002608d80170242143c089812f01e2061c6b392530d4e00fc00483af07660ec41d3819f1f9e3fb4283857501b643aa004cd670d4e3ff447892530a1e36c41e483cb122a1bb407383050412082c2d4800903161e54202816c8063240401840eb920203aa040c901010106464808220813f240404f418f92020dda0aac90102a9063648082be8033240400c4189920224ca0c3c90112b506164808dc0830724042f0417f92020dba0bec9010f0505ee480850482f32404744417792023fe20bac901100505ce480889882df2404460416d9202159a0b5c901156105a64808b1282c724044f5415f9202292a0aec901165d055e4808a9482a72404598414d92022c8a0a5c90110b505264808984828724044d04141920226d209ac90112b904be48089b2825b2404514412792022962090c901157d046e4808b58823324045d0411592022e2a089c9011175043648089f88217240450b410992022822082c90113a903ce4808a1481df) (ReplayFast.packedGroup 6 0x3c2c9859b01ca16640188015002200b408480df005e013c0888097032100b6133808707b600dc0888733098a21ec03a4017801e166c01880e50b26005c016803301a500b600785930b3603942cc804f002e00c400a801104ce021c1ed803702221ccc3d0802d098a035c03a4037a3aa49ac0964017809e042406f8017005f0d843538723074d005e027811103221e847f28fe907de00b200ac00f0b32013c2cd80310b26005410080de802b0e9c93583ab075e0b149328016801f2704007902f000e1e3402882230029003e003902f001e00547d040238b9e01dc0844015811e0142007c00f0a26013c01e8007205e3e84028838d021e32fc2ec400f800e40bc289800f1f421b3407c805105221b22007c0070a26003c1ed808f01ee0054011400f809e001c28980470bbe00c4817800f021204d404780f700a2005401b914d0bfe00bc03a8388806f013c084808f01ee001c09a80310182058c017c24701062d7a011c3db01a63a2c2d085a30ae6015a007c51301c1002e03283da800b0014000800f000a0e9c1d7800700d601a427b8066800b067c0058023000a000400380371ad200bc4a286ff1cf23f3c2d0849900b638d488f85d4806f067c067800100da009403f8003000a002c011850f00c238540ab815f006e054a005c00700fa097c000800b0c1501f6067800100fa01fc012407d9f56001c1ee86ff00c240c40888365025a26fc234407782d6463c077406581d211a2003c065000d01ce1ed8ce3024d0196032803100020332032c00100ca001436e81030b2e0e9c1d58983063a007494580a503ae2b1409785d280cb01940658061000200c404980650b2e099c1b29053022214ac817816880cb000c01880010126018424d922f1fa6006403282db0986100c68380c080cb178c300908f0806341c0bb40618002001c00180cf01be400c00c87f7034e03dc0c7810d00a7135460384031a0e061a022c3c9075e0e9c1d2819f02060b148fa4037865e42241d783a5058a1d5401880370032474c0014037a4fa3832011c001021a033c0938045016e001c03f81df065e008c018826704860004844810c8047008c00c85ed22ce09c41fb40238002043402280b70d8a199c011807f03be1bb40b283af00620e9c0d481fb006e4ae2022c00100d9008e09280050b4644ea002c10300020014007c6b500b900160038005022a04aa002c007001e03f40298001000a00340d285d103ae0eac0568e69161e0e9a002c007001e03f40008107075639644c184ad05a2030c7348ac50062075c002860e801f03f4097818a800f0094000c0030046003c00383a30352040c0cf807d009e00040228153250602da000c5970cba028442480010f2d011600783af0046040c273800703e2008c00783a3075e06a403e80af008a0c9c3b984a7199625ba007c04f074a0b140798031000e01f4011810300c2000c0cf8e150bc619444498499001e064a030c0030a1e249c05b4045803205ec74f4023809e001c2cb80f30062008c32e80a1199a033c0ec822b048a432454584990f4e0b147e980028047001c079802300fa00c41d58003058a178c32690bd0325008e00385970316001c2cb804503ae0e9c1178022808b001c2cb809b012a01840978045024202f2022c0070b2e026c030812f0089018604c800d020e0182011c12f1081001e003806500ee02a401186fe80cb001c0818089000e03f408180d5000e03f408186ff00a60e9c00380fd020601cc16782ed03ae07640fb808b0256056c0328107020202aa045c08b101e12b404c80ab910e04c4720407382060eaa003c007011203cc01880030bc602ac039800702a6126c39783aa8157001c03b80a901761bfa039c007000619940798031163e0eaa003c19f000e01cc0a680ff000501ce0398007068604cc07780f30062437449a800280e7001c09986ff00e602ac0a64007800e02ae0cf8118800f013c09981a9033e03cc018811b00ee1bfc00183b7015624c405b816d000d046e2d1811a8267067c0548119029a168c027811b9cf205a208cc0030936403407fd28301fd0356146822d011a046400640bb814201dc666825107ae2422011c59d0142008c0818ccd051a08b405d80d5026604aa073c9ed01cd046608c811b01a904ae08180fd02b902a6039859d0de6002429880a90256054443540a98152003a0cac555180d018e10f80cf2322018c0be872514b9018e8ac81110462165c0ea81ff0716018c2da834c832719940a9418d81f604b401d818d0b2a41020c6c6fd0c4602042ea823705fa063207dc03b0326020406980fb12fe070a07dc19701f5064e07d819308d206540cbc2070ba9065601d918f01bd064e6b680fb81a60f6c07d819319e204440ca851d032e168c856856f0ea6049a0cbc0410ae6023402b419587b6034c01d897501bd064e06983db0076037c4af815e81f7067c07d418b811a003207dc3db01f6034a02cc47f00b1061e2ac80588307140402c417788fa01620b8c55100b105b631e8058801b160c006415d8b0a00320adc587001904fe2c4800c82671294006412f8b620032090c5b30019046e2dc800c823316ec00641158b5e0032089c1b30019041e290800c8203148c00640fd8b220032072c58d001902462c5800c811b146c006405180a205c2037c5990339016e32c805a80cb)) (q (ReplayFast.packedGroup 5 0x42400b88572031007e007800b00262974008801d020a043409a810b06b6078c00f83ff01d5007e007814701ee082c68f83cf079612ec18d8327075e0dec90588051e99007652e8105026a042c1c780f70416005c1e783cb064e0ebc34d80b5074e0bc402f401781ee082c0868175021223740c082151cee10bc8be883103da0ec426e81368023004c0058017003a078c008401d828200d400d864901ed005e00b801b82c20e3c1bd83af23ce0a7c033401781ee005c0b580c70285005e00780f7002e06540ef401782aa03dc06289ed014d004e52e80130d06002c1ad8003002e45e4018801b0cc23ad40bd401b86c21a9c0a28234802f003c0be80d902f1004e34180b1002500560b481230291004e001800b001e04340c48013003204d40ba8d670fbe0d943f4835706b200fc16290df20ba0fa4082813b0ec60b2412483090791004e007800b0312043414f91e700a603da005c0cf001e002c00983b70df6034c1a788f307360f840be820723c20702005c00b0026034c00a83db041a037200ac00f0026005c00a85a10319005e04881152081005606481268017004c069800b00c648fc0e0400b801e034c00983db002a023400b85a1003603dc0be80730e9245340cf800b0082003200dc3db002e168404684690036173c005818300824a6c001805703a2006200dc5a1011a003c234812702e2170494d80190cce3a7c3218691075e0a04193839b01723d540fd81130019005e00781270b960e34671401587b6003c23481272092168c6718171227a0132009c00f025a03ec2d0812701a6037c009846912ea0cbc844918f07b60ebc08a8e79033e06ec41d83a88027003c07d85a1024e034c00a8013040e08441ed81e3022a00c43388e790a1e057c0dc92748027004c1e54015801e03ec2d0812701a603dc0be820b1062071c1ed808301021f040718114802345e4018400f93820344007804f0022007400f84370e6e138400a8043009204f4011801b00de005a011c159001d006e0aa823f166610dc6c58c8b00b2008a00bcb3301e900560078011086e3f92008c011121a003a008c00f0022009c0b3813900f100460078feb002204a448640118a26003c7f5842b019e448c0b380ed16760ff2007c0cf001e1b7c736800f0b32166c2c9804f0a2600c40088017002a0a44016819f00b9005e008851300aa4172008c00f0b32013c2cd803101ca164c008819f002a005c0168f9b003635bc78d401b801e166c01484e10036028a016c0f702aa070c0e081170101005e36f838d20ba0a6405f82d2802b166c02780148023003c027859b0062005c008801581a600cc09a4011809e) (q (ReplayFast.packedGroup 4 0x291c07b4011842200ec16a8021074e036c1e783cb074a067c08f830307660b140e1878b0ca1003604880848017013c008800700120e94162800101e600c4001800b033e0d04449866f096a0b540098015014e0084092800d00963f5c10883b3007246a471840158022001c00483a5058a03cc01880030016067c1a088930cde178c328849d0d060b5473c90ad0b561ba40b983c900560f2a009c0b302d500460038009074a0b14005819f01e600c4001800105aa47d40ab88930cda19bc067803b009e052c0a4801502d2460c0e081c506ca00fc104820f1db5003605381df19e20492005c089000f003c00180f1000e000c06780f30062178c01d8001029e1a9c1b087f702f9001e07980030062000416a814102de00d4067803b11e2003c0c280b701b60d943ef80ef04d2100c0bf840b0cba165418584ca800b002c4a2800b004a0014372800d0022004c00380050006196400d80cb0a1e38540cf80168037001c00286530a39005e24d84e71a1a40a2009c011001e033c09340118016001c00286530cb2000c030800f002202dc0ef8169065e0112008c00b000a009400888d701ed0036046811502060032008c11d0006001c26a83650806097c80189610031002e005835b001e004400d817c80232974009800f002204d4082801d003e) (ReplayFast.packedGroup 3 0x186d70001000e1c88001800600040f580048007000c002400180020012001c00706ba39bc0f5905d02f6000c162807b013d0006067800b011a03cc01880030002001c005800d0076003c0048011028604941d3900324aa494c0898019029a100c04e804112ed0046000803b0012004407380a68023000401880030076178c0048013002e3e94108917d0b420054008401783be05e460340138006003401d801303be222c2aa80f7002e1cc485c8018802f16842e180158ae6141c0cf813e8027000c01d85e3002616842b9813f033e01c480d80f68027084400487310b9a0064008855502e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34319 : (runProg 6 (evenMask 217) (s34319,get4 s34319 0) p34319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4243,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z5290,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z6330 u104 104),Z1706,Z1706⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7825 u104 104) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z905 84),(R Z5413 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z6754 u28 28),Z1834,Z1834⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u1 Z398 1),Z4832,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5702 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,(R (R Z6999 u28 28) u116 116),Z2047,Z2047⟩,Z3317⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5007,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5841,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2342 u125 125),(R Z7447 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z5345,Z790,Z790⟩,⟨Z1744,Z6418,Z1744,Z1744⟩,Z2655⟩,⟨⟨Z293,(R Z4678 u117 117),Z293,Z293⟩,⟨(R u91 Z958 91),Z5615,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1894,(R Z6864 u104 104),Z1894,Z1894⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z458,Z4861,Z458,Z458⟩,⟨(R u71 Z1172 71),Z5735,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z7077 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R Z620 u29 29),Z5040,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1440 84),(R Z5869 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,(R Z7482 u104 104),Z2401,Z2401⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z808,Z5366,Z808,Z808⟩,⟨Z1763,(R (R Z6554 u28 28) u108 108),Z1763,Z1763⟩,Z2683⟩,⟨⟨(R u71 Z319 71),Z4721,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5650,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6894,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z486,Z4887,Z486,Z486⟩,⟨Z1217,Z5769,Z1217,Z1217⟩,⟨(R u107 Z2228 107),(R Z7128 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3441⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5202,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6026,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2459,Z7661,Z2459,Z2459⟩,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R Z5393 u117 117),Z869,Z869⟩,⟨Z1818,(R Z6686 u104 104),Z1818,Z1818⟩,Z2825⟩,⟨⟨(R u7 Z339 7),Z4777,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5682,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6942 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4945,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5819 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,(R Z7200 u116 116),Z2261,Z2261⟩,Z3519⟩,⟨⟨(R u7 Z710 7),Z5258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u94 94),Z6142,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2509 57),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z761,Z5296,Z761,Z761⟩,⟨Z1717,Z6350,Z1717,Z1717⟩,⟨(R Z2607 u116 116),(R (R Z7851 u108 108) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z4643,Z268,Z268⟩,⟨Z909,Z5592,Z909,Z909⟩,⟨Z1838,(R Z6783 u28 28),Z1838,Z1838⟩,Z2888⟩,⟨⟨(R u65 Z424 65),Z4842,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5710,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z7016,Z2055,Z2055⟩,Z3322⟩,⟨⟨Z577,Z5015,Z577,Z577⟩,⟨(R u91 Z1424 91),(R Z5847 u117 117),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2347 u125 125),Z7462,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z5350,Z796,Z796⟩,⟨Z1751,(R Z6442 u116 116),Z1751,Z1751⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R Z297 u69 69),Z4685,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),Z5630,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,(R (R Z6876 u104 104) u116 116),Z1908,Z1908⟩,(R u57 Z2945 57)⟩,⟨⟨Z470,Z4865,Z470,Z470⟩,⟨Z1186,Z5741,Z1186,Z1186⟩,⟨Z2145,(R Z7085 u28 28),Z2145,Z2145⟩,Z3380⟩,⟨⟨(R u93 Z631 93),Z5045,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5970,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2415 63),(R Z7488 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4502,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z5370,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z6594 u116 116),Z1788,Z1788⟩,Z2735⟩,⟨⟨(R u71 Z327 71),Z4739,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1044 u29 29),Z5658,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1960,Z6898,Z1960,Z1960⟩,Z3079⟩,⟨⟨Z490,Z4892,Z490,Z490⟩,⟨Z1223,Z5774,Z1223,Z1223⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z7135 u28 28) u116 116),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3447⟩,⟨⟨Z679,Z5235,Z679,Z679⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6050,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7692 u28 28) u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4055⟩⟩,⟨⟨⟨Z163,Z4567,Z163,Z163⟩,⟨Z884,Z5398,Z884,Z884⟩,⟨Z1822,(R Z6710 u116 116),Z1822,Z1822⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z343 7),Z4781,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5687,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4950,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R Z1336 u89 89) u94 94),(R Z5824 u117 117),(R (R Z1336 u89 89) u94 94),(R (R Z1336 u89 89) u94 94)⟩,⟨Z2295,Z7335,Z2295,Z2295⟩,Z3546⟩,⟨⟨(R u7 Z719 7),Z5265,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6166,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4286,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z5305,Z774,Z774⟩,⟨Z1726,Z6366,Z1726,Z1726⟩,(R Z2612 u116 116)⟩,⟨⟨Z284,Z4655,Z284,Z284⟩,⟨(R Z940 u20 20),Z5602,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6823,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z440,Z4846,Z440,Z440⟩,⟨(R u7 Z1149 7),Z5714,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z7026,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3328⟩,⟨⟨Z586,Z5029,Z586,Z586⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5854,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u126 Z2384 126),(R Z7466 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z5356,Z800,Z800⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,Z2668⟩,⟨⟨(R u7 Z306 7),Z4699,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),Z5636,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6886,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2951 121)⟩,⟨⟨Z477,Z4878,Z477,Z477⟩,⟨Z1202,Z5750,Z1202,Z1202⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7097 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨(R u93 Z641 93),(R Z5051 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u63 Z1562 63),Z5986,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2429,Z7509,Z2429,Z2429⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4526,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),Z5376,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),(R Z6622 u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z331 71),Z4745,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1060 93),Z5665,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1974 u104 104),Z6920,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z515 u43 43),(R Z4898 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),(R Z5779 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2253,(R Z7148 u108 108),Z2253,Z2253⟩,Z3489⟩,⟨⟨Z691,Z5241,Z691,Z691⟩,⟨Z1637,(R Z6086 u108 108),Z1637,Z1637⟩,⟨Z2490,(R (R Z7743 u28 28) u104 104),Z2490,Z2490⟩,Z4079⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4578,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z894 84),Z5403,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1826,Z6725,Z1826,Z1826⟩,Z2848⟩,⟨⟨(R u71 Z363 71),Z4789,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,Z5691,Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z550,Z4986,Z550,Z550⟩,⟨(R u91 Z1372 91),Z5829,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7399,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3551⟩,⟨⟨(R u7 Z725 7),Z5271,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6214 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z7801 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4299 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z5340,Z783,Z783⟩,⟨Z1739,(R Z6394 u116 116),Z1739,Z1739⟩,Z2623⟩,⟨⟨Z289,Z4665,Z289,Z289⟩,⟨(R u84 Z947 84),Z5610,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z6856,Z1871,Z1871⟩,(R Z2926 u116 116)⟩,⟨⟨Z453,Z4854,Z453,Z453⟩,⟨(R u71 Z1165 71),Z5730,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z7051 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R Z596 u108 108),Z5036,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1435 84),Z5860,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z7477 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,Z5360,Z804,Z804⟩,⟨Z1759,Z6530,Z1759,Z1759⟩,Z2674⟩,⟨⟨(R u7 Z314 7),(R Z4711 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1017 84),Z5641,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,Z6890,Z1928,Z1928⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z482,Z4883,Z482,Z482⟩,⟨(R u84 Z1209 84),(R Z5764 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2185 u108 108),(R Z7118 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3425⟩,⟨⟨Z653,Z5197,Z653,Z653⟩,⟨(R u93 Z1581 93),Z6002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2438 107),(R Z7590 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4543,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z5380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),(R Z6646 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),Z4772,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5669,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6931,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u91 Z522 91),Z4926,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u57 Z1245 57),(R Z5784 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2257,(R Z7159 u108 108),Z2257,Z2257⟩,Z3503⟩,⟨⟨(R Z703 u94 94),Z5248,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1652,Z6118,Z1652,Z1652⟩,⟨(R Z2504 u104 104),(R (R Z7752 u28 28) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4095⟩⟩,⟨⟨⟨Z189,Z4621,Z189,Z189⟩,⟨(R u84 Z901 84),(R Z5408 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,(R Z6744 u108 108),Z1830,Z1830⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R Z386 u104 104),Z4794,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1127 u94 94),Z5696,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z6986,Z2041,Z2041⟩,(R u126 Z3304 126)⟩,⟨⟨Z557,Z4997,Z557,Z557⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5835,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z2332,(R Z7419 u108 108),Z2332,Z2332⟩,Z3633⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7812 u108 108),Z2560,Z2560⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4245,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z5292,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z6334 u108 108),Z1712,Z1712⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7828 u108 108) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R Z4635 u117 117),Z247,Z247⟩,⟨(R u84 Z906 84),Z5415,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1835,(R Z6760 u108 108),Z1835,Z1835⟩,Z2878⟩,⟨⟨(R u65 Z415 65),Z4833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z5703 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z7000 u28 28),Z2052,Z2052⟩,Z3318⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5008 u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u91 Z1421 91),(R Z5843 u117 117),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2344 u125 125),(R (R Z7448 u28 28) u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,Z5346,Z791,Z791⟩,⟨Z1746,Z6426,Z1746,Z1746⟩,Z2658⟩,⟨⟨(R Z294 u69 69),(R Z4679 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z961 91),Z5626,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1898,(R Z6865 u108 108),Z1898,Z1898⟩,(R u57 Z2939 57)⟩,⟨⟨Z459,Z4862,Z459,Z459⟩,⟨(R u71 Z1174 71),Z5736,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7078 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R Z625 u29 29),Z5042,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2404 63),(R (R Z7484 u108 108) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z809,Z5367,Z809,Z809⟩,⟨Z1764,(R (R Z6562 u28 28) u116 116),Z1764,Z1764⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z320 71),Z4722,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5653,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6895,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨Z487,Z4889,Z487,Z487⟩,⟨(R u84 Z1219 84),(R Z5770 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2230 107),(R Z7130 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3443⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5203,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6030,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2461,(R Z7673 u104 104),Z2461,Z2461⟩,Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z5394,Z873,Z873⟩,⟨Z1819,(R (R Z6694 u108 108) u116 116),Z1819,Z1819⟩,Z2826⟩,⟨⟨(R u7 Z340 7),Z4778,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5683 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6947,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u91 Z531 91),Z4946,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5820,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2262,(R (R Z7253 u28 28) u108 108),Z2262,Z2262⟩,Z3521⟩,⟨⟨(R u7 Z713 7),Z5261,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u94 94),(R Z6150 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2512 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z5298,Z770,Z770⟩,⟨Z1720,Z6354,Z1720,Z1720⟩,(R Z2608 u116 116)⟩,⟨⟨Z269,Z4650,Z269,Z269⟩,⟨Z910,Z5593,Z910,Z910⟩,⟨Z1848,(R Z6788 u104 104),Z1848,Z1848⟩,Z2897⟩,⟨⟨(R u65 Z428 65),Z4843,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z5711,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2056,(R Z7022 u104 104),Z2056,Z2056⟩,Z3325⟩,⟨⟨Z578,Z5016,Z578,Z578⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5848 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u126 Z2377 126),(R Z7463 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,Z5352,Z797,Z797⟩,⟨Z1752,Z6450,Z1752,Z1752⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4686,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),Z5632,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1919 u69 69),(R (R Z6879 u108 108) u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2946 57)⟩,⟨⟨Z472,Z4866,Z472,Z472⟩,⟨Z1191,Z5744,Z1191,Z1191⟩,⟨Z2151,Z7087,Z2151,Z2151⟩,Z3382⟩,⟨⟨Z632,(R Z5047 u117 117),Z632,Z632⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5974,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2417 63),Z7506,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z819 1),Z5371,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1789 u43 43),(R Z6610 u104 104),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z328 71),Z4741,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,Z5660,Z1046,Z1046⟩,⟨(R Z1971 u104 104),(R Z6899 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z491,(R Z4894 u117 117),Z491,Z491⟩,⟨Z1224,(R Z5775 u117 117),Z1224,Z1224⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7136 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3469⟩,⟨⟨Z680,Z5237,Z680,Z680⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6054,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7696 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4058⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4571,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z887 u20 20),(R Z5399 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,Z6713,Z1823,Z1823⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z344 7),Z4782,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,Z5688,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6972 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z546,Z4983,Z546,Z546⟩,⟨(R (R Z1337 u89 89) u94 94),Z5825,(R (R Z1337 u89 89) u94 94),(R (R Z1337 u89 89) u94 94)⟩,⟨Z2310,Z7336,Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u7 Z720 7),Z5266,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6182,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,(R Z5307 u117 117),Z777,Z777⟩,⟨Z1729,(R Z6382 u104 104),Z1729,Z1729⟩,Z2613⟩,⟨⟨Z286,(R Z4658 u117 117),Z286,Z286⟩,⟨(R (R Z941 u20 20) u27 27),Z5603,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6844 u28 28) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z443,Z4847,Z443,Z443⟩,⟨(R u71 Z1158 71),Z5715,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7038,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3351⟩,⟨⟨Z589,(R Z5032 u117 117),Z589,Z589⟩,⟨(R u91 Z1430 91),Z5855,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2386 126),(R Z7470 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4455 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z801,Z5357,Z801,Z801⟩,⟨Z1756,(R Z6514 u104 104),Z1756,Z1756⟩,Z2669⟩,⟨⟨(R u7 Z308 7),Z4701,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1008 84),Z5638,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6887,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2952 121)⟩,⟨⟨Z478,(R Z4879 u117 117),Z478,Z478⟩,⟨(R Z1203 u20 20),Z5761,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7110,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨(R u93 Z644 93),(R Z5052 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u63 Z1563 63),(R Z5990 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2431,(R (R Z7527 u28 28) u108 108),Z2431,Z2431⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),Z5377,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z6626,Z1794,Z1794⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z332 71),Z4746,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5666,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1975,(R Z6922 u28 28),Z1975,Z1975⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4899 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1228,Z5780,Z1228,Z1228⟩,⟨Z2254,(R Z7150 u116 116),Z2254,Z2254⟩,Z3498⟩,⟨⟨(R Z699 u94 94),Z5242,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1639,(R Z6094 u116 116),Z1639,Z1639⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7746 u28 28) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z4082⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4581,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z895,(R Z5404 u117 117),Z895,Z895⟩,⟨Z1827,Z6731,Z1827,Z1827⟩,Z2857⟩,⟨⟨(R u71 Z365 71),Z4791,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),Z5693,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6977 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3301 126)⟩,⟨⟨Z551,Z4989,Z551,Z551⟩,⟨(R u91 Z1373 91),Z5830,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7401 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3611⟩,⟨⟨(R u71 Z733 71),Z5272,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z6218 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R (R Z7808 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z5341,Z785,Z785⟩,⟨Z1740,Z6398,Z1740,Z1740⟩,Z2632⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R u91 (R u84 Z948 84) 91),Z5611,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1879,(R Z6858 u104 104),Z1879,Z1879⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z454,Z4856,Z454,Z454⟩,⟨(R u71 Z1167 71),Z5732,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7052,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357⟩,⟨⟨(R Z597 u108 108),Z5037,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5863 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2393 126),(R (R Z7479 u104 104) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4474,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,Z5361,Z805,Z805⟩,⟨Z1760,(R Z6538 u28 28),Z1760,Z1760⟩,Z2677⟩,⟨⟨(R u7 Z315 7),(R Z4713 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5644,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R Z6891 u28 28),Z1931,Z1931⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z483,Z4884,Z483,Z483⟩,⟨Z1212,Z5765,Z1212,Z1212⟩,⟨(R Z2186 u108 108),Z7120,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3427⟩,⟨⟨Z654,Z5198,Z654,Z654⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2440 107),(R (R Z7593 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z5390,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R Z6666 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),Z4773,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5670,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6936 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u107 Z523 107),Z4932,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1288,Z5786,Z1288,Z1288⟩,⟨Z2258,(R Z7164 u104 104),Z2258,Z2258⟩,Z3505⟩,⟨⟨(R Z704 u94 94),Z5251,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1653 u94 94),Z6126,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7753 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4622,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),Z5409,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6746 u116 116),Z1831,Z1831⟩,(R Z2874 u117 117)⟩,⟨⟨Z387,(R Z4795 u117 117),Z387,Z387⟩,⟨(R Z1128 u94 94),(R Z5698 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,(R Z6993 u28 28),Z2042,Z2042⟩,(R u126 Z3305 126)⟩,⟨⟨Z559,Z4999,Z559,Z559⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z5838,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2334,Z7428,Z2334,Z2334⟩,Z3635⟩,⟨⟨(R u71 Z742 71),Z5285,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R (R Z7813 u108 108) u116 116),Z2570,Z2570⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5293,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z6342 u116 116),Z1714,Z1714⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4641,Z265,Z265⟩,⟨Z907,Z5588,Z907,Z907⟩,⟨Z1836,(R Z6762 u116 116),Z1836,Z1836⟩,Z2884⟩,⟨⟨(R u65 Z418 65),Z4836,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5705,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z7003,Z2053,Z2053⟩,Z3319⟩,⟨⟨Z574,Z5010,Z574,Z574⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5844,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2345 u125 125),(R (R Z7449 u28 28) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4431,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,Z5347,Z794,Z794⟩,⟨Z1749,(R Z6430 u104 104),Z1749,Z1749⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨(R Z295 u69 69),Z4682,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),Z5627,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,(R Z6867 u116 116),Z1899,Z1899⟩,(R u57 Z2940 57)⟩,⟨⟨Z467,Z4863,Z467,Z467⟩,⟨(R u71 Z1175 71),Z5738,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7079,Z2136,Z2136⟩,Z3376⟩,⟨⟨(R u93 Z628 93),(R Z5043 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5958,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2409 63),(R Z7486 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,Z5368,Z810,Z810⟩,⟨Z1765,(R Z6566 u28 28),Z1765,Z1765⟩,(R Z2690 u20 20)⟩,⟨⟨(R u71 Z321 71),Z4723,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5656,Z1023,Z1023⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6896 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z488,(R Z4890 u117 117),Z488,Z488⟩,⟨(R u84 Z1220 84),Z5771,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2233 107),(R (R Z7133 u28 28) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3445⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5204 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨Z2463,Z7675,Z2463,Z2463⟩,Z4042⟩⟩,⟨⟨⟨Z141,Z4565,Z141,Z141⟩,⟨Z881,Z5395,Z881,Z881⟩,⟨Z1820,(R Z6698 u108 108),Z1820,Z1820⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z341 7),Z4779,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5684,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6951,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u107 Z532 107),Z4947,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5821,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2263 u43 43),(R Z7297 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),Z5262,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z6154 u108 108),Z1659,Z1659⟩,⟨(R u57 Z2515 57),(R (R Z7762 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4266,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z5301,Z771,Z771⟩,⟨Z1723,Z6358,Z1723,Z1723⟩,(R Z2610 u116 116)⟩,⟨⟨Z270,Z4651,Z270,Z270⟩,⟨Z915,Z5595,Z915,Z915⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6789 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z431 65),Z4844,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5712,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z7024,Z2083,Z2083⟩,Z3326⟩,⟨⟨Z583,(R Z5017 u117 117),Z583,Z583⟩,⟨(R u91 Z1426 91),Z5850,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2380 126),(R Z7464 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4447,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z798,Z5353,Z798,Z798⟩,⟨Z1753,(R Z6486 u116 116),Z1753,Z1753⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z302 7),Z4687,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),Z5633,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6884,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z2947 57)⟩,⟨⟨Z473,Z4876,Z473,Z473⟩,⟨Z1196,Z5745,Z1196,Z1196⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7089,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u93 Z635 93),Z5048,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5978,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2423 u43 43),(R Z7507 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z821 1),Z5374,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1790 u43 43),(R Z6614 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z329 71),Z4743,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1051 93),Z5661,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1972 u104 104),Z6900,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z492,Z4895,Z492,Z492⟩,⟨(R u84 Z1225 84),Z5776,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7146,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3471⟩,⟨⟨Z683,Z5239,Z683,Z683⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6058,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7740 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4071⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4574 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z891 84),Z5400,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1824,Z6716,Z1824,Z1824⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z361 71),Z4787,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1112,(R Z5689 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6974,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z547,Z4984,Z547,Z547⟩,⟨(R (R Z1339 u89 89) u94 94),Z5826,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7337,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z6190,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R Z7798 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,(R Z5308 u117 117),Z778,Z778⟩,⟨Z1732,(R Z6386 u108 108),Z1732,Z1732⟩,Z2619⟩,⟨⟨Z287,(R Z4659 u117 117),Z287,Z287⟩,⟨(R (R Z942 u20 20) u27 27),Z5606,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z6846 u28 28) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2908⟩,⟨⟨Z446,Z4852,Z446,Z446⟩,⟨(R u71 Z1161 71),Z5727,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z7043 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨(R Z594 u108 108),Z5033,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5857 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2388 126),Z7471,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4459,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,Z5358,Z802,Z802⟩,⟨Z1757,(R Z6518 u108 108),Z1757,Z1757⟩,Z2671⟩,⟨⟨(R u7 Z309 7),Z4703,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),(R Z5639 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨Z479,Z4880,Z479,Z479⟩,⟨(R Z1205 u20 20),Z5762,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z7112,Z2180,Z2180⟩,Z3390⟩,⟨⟨(R Z647 u69 69),Z5054,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5994,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u107 Z2432 107),(R Z7553 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4535,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),(R Z5378 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),(R Z6634 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4749,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z5667,Z1076,Z1076⟩,⟨(R Z1976 u104 104),Z6925,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4901,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1232,Z5781,Z1232,Z1232⟩,⟨Z2255,(R Z7154 u108 108),Z2255,Z2255⟩,Z3500⟩,⟨⟨(R Z701 u94 94),Z5245,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,Z6110,Z1640,Z1640⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7747 u28 28),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z4091⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4582,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z897,Z5405,Z897,Z897⟩,⟨Z1828,Z6733,Z1828,Z1828⟩,Z2858⟩,⟨⟨(R u71 Z366 71),Z4792,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),(R Z5694 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6980 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z553,Z4992,Z553,Z553⟩,⟨(R u91 Z1375 91),(R Z5832 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7406 u104 104),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R Z5273 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z6226 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z7809 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z5342,Z787,Z787⟩,⟨Z1741,Z6406,Z1741,Z1741⟩,(R Z2634 u179 179)⟩,⟨⟨Z291,Z4667,Z291,Z291⟩,⟨(R u84 Z950 84),Z5612,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R Z6859 u108 108),Z1885,Z1885⟩,(R Z2928 u104 104)⟩,⟨⟨Z456,Z4857,Z456,Z456⟩,⟨(R u71 Z1169 71),Z5733,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3359⟩,⟨⟨(R Z598 u108 108),(R Z5038 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5864 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2394 126),(R Z7480 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4486,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,Z5363,Z806,Z806⟩,⟨Z1761,(R Z6542 u28 28),Z1761,Z1761⟩,Z2678⟩,⟨⟨(R u7 Z316 7),(R Z4714 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5645,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z6892,Z1937,Z1937⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z484,(R Z4885 u117 117),Z484,Z484⟩,⟨(R u84 Z1213 84),Z5766,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2187,Z7122,Z2187,Z2187⟩,Z3428⟩,⟨⟨Z657,Z5200,Z657,Z657⟩,⟨(R u91 Z1584 91),(R Z6010 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2451 u127 127),(R (R Z7595 u28 28) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u89 89),Z5391,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u107 Z1808 107),(R (R Z6674 u104 104) u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),Z4774,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5680,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6940,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u91 Z525 91),Z4935,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1296,Z5817,Z1296,Z1296⟩,⟨Z2259,(R Z7169 u108 108),Z2259,Z2259⟩,Z3506⟩,⟨⟨Z705,Z5253,Z705,Z705⟩,⟨(R Z1654 u94 94),(R Z6130 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z7754 u28 28) u104 104),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4623,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z903 84),Z5410,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1832,Z6747,Z1832,Z1832⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u1 Z389 1),Z4796,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5699,Z1129,Z1129⟩,⟨Z2044,(R Z6995 u28 28),Z2044,Z2044⟩,(R u126 Z3306 126)⟩,⟨⟨Z561,Z5000,Z561,Z561⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z5839 u117 117),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨Z2336,(R Z7442 u116 116),Z2336,Z2336⟩,Z3642⟩,⟨⟨(R u71 Z745 71),Z5287,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6310 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z7817 u116 116),Z2576,Z2576⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R Z5294 u117 117),Z758,Z758⟩,⟨Z1715,Z6346,Z1715,Z1715⟩,⟨Z2596,(R Z7847 u104 104),Z2596,Z2596⟩⟩,⟨⟨Z267,Z4642,Z267,Z267⟩,⟨Z908,Z5591,Z908,Z908⟩,⟨Z1837,Z6767,Z1837,Z1837⟩,Z2885⟩,⟨⟨(R u65 Z422 65),Z4839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5709,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z7010,Z2054,Z2054⟩,Z3321⟩,⟨⟨Z575,Z5014,Z575,Z575⟩,⟨(R u91 Z1423 91),Z5845,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2346 u125 125),(R (R Z7451 u28 28) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R Z5348 u117 117),Z795,Z795⟩,⟨Z1750,(R Z6434 u108 108),Z1750,Z1750⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4683,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z998 84),(R Z5628 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R (R Z6874 u104 104) u108 108),Z1902,Z1902⟩,(R u57 Z2941 57)⟩,⟨⟨Z469,(R Z4864 u117 117),Z469,Z469⟩,⟨Z1182,Z5740,Z1182,Z1182⟩,⟨Z2140,(R Z7080 u116 116),Z2140,Z2140⟩,Z3378⟩,⟨⟨Z629,Z5044,Z629,Z629⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5962,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u63 Z2411 63),Z7487,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4498 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R Z5369 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R Z6582 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2691 u20 20)⟩,⟨⟨(R u71 Z322 71),Z4735,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1027,Z5657,Z1027,Z1027⟩,⟨Z1957,(R Z6897 u108 108),Z1957,Z1957⟩,Z3071⟩,⟨⟨Z489,Z4891,Z489,Z489⟩,⟨(R u84 Z1221 84),Z5772,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7134 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3446⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5206,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z6046,Z1614,Z1614⟩,⟨Z2472,(R Z7676 u116 116),Z2472,Z2472⟩,Z4043⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4566,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,Z5397,Z882,Z882⟩,⟨Z1821,(R Z6702 u116 116),Z1821,Z1821⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z342 7),(R Z4780 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5685,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6953,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4948 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1328,Z5823,Z1328,Z1328⟩,⟨(R Z2267 u43 43),Z7308,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),Z5263,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z6162 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,Z5304,Z772,Z772⟩,⟨Z1724,(R Z6362 u28 28),Z1724,Z1724⟩,Z2611⟩,⟨⟨Z271,Z4654,Z271,Z271⟩,⟨(R (R Z938 u20 20) u27 27),Z5596,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6791 u116 116),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z436 u89 89),(R Z4845 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1148 7),(R Z5713 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z7025 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3327⟩,⟨⟨Z584,Z5019,Z584,Z584⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5853 u117 117),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u126 Z2382 126),Z7465,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3694⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨Z799,Z5355,Z799,Z799⟩,⟨Z1754,(R Z6494 u28 28),Z1754,Z1754⟩,Z2667⟩,⟨⟨(R u7 Z304 7),(R Z4695 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),(R Z5634 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6885,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z476,Z4877,Z476,Z476⟩,⟨Z1197,(R Z5748 u117 117),Z1197,Z1197⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7090 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u93 Z637 93),Z5049,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R u107 Z2428 107),(R Z7508 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z5375,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z6618,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z330 71),Z4744,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1054 93),Z5664,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1973 u104 104),Z6919,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z514 u27 27),Z4896,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1226 84),Z5777,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7147 u104 104),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3472⟩,⟨⟨Z689,Z5240,Z689,Z689⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6082 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7742 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4074⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4575 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z892 84),Z5401,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,Z6719,Z1825,Z1825⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z362 71),Z4788,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,Z5690,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6975,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z548,Z4985,Z548,Z548⟩,⟨(R Z1340 u94 94),(R Z5828 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7338 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z7799 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z5310,Z780,Z780⟩,⟨Z1735,Z6390,Z1735,Z1735⟩,Z2620⟩,⟨⟨Z288,Z4663,Z288,Z288⟩,⟨(R u91 (R u84 Z945 84) 91),Z5609,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6847 u28 28),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z452,Z4853,Z452,Z452⟩,⟨(R u71 Z1163 71),(R Z5728 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z7049 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨(R Z595 u108 108),Z5034,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1432,(R Z5858 u117 117),Z1432,Z1432⟩,⟨(R u126 Z2390 126),(R Z7472 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z803,(R Z5359 u117 117),Z803,Z803⟩,⟨Z1758,(R Z6526 u116 116),Z1758,Z1758⟩,Z2672⟩,⟨⟨(R u7 Z310 7),(R Z4710 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1013 84),Z5640,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6889,Z1925,Z1925⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,⟨⟨Z481,Z4881,Z481,Z481⟩,⟨(R Z1207 u20 20),Z5763,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u108 108),(R Z7113 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3422⟩,⟨⟨Z652,Z5195,Z652,Z652⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5998,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u107 Z2434 107),(R Z7563 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z5379,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z6638 u108 108),Z1797,Z1797⟩,(R u126 Z2813 126)⟩,⟨⟨Z334,Z4768,Z334,Z334⟩,⟨Z1077,(R Z5668 u117 117),Z1077,Z1077⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4924,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u57 Z1244 57),(R Z5783 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,(R Z7158 u104 104),Z2256,Z2256⟩,Z3501⟩,⟨⟨(R Z702 u94 94),Z5247,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1642,Z6114,Z1642,Z1642⟩,⟨(R Z2503 u108 108),(R (R Z7750 u28 28) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z4094⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4583,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z899,Z5406,Z899,Z899⟩,⟨Z1829,(R Z6738 u28 28),Z1829,Z1829⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u71 Z368 71),Z4793,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u94 94),Z5695,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z6981,Z2035,Z2035⟩,(R u126 Z3303 126)⟩,⟨⟨Z555,Z4996,Z555,Z555⟩,⟨(R u91 Z1384 91),(R Z5833 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2330,(R Z7418 u104 104),Z2330,Z2330⟩,Z3632⟩,⟨⟨(R u71 Z739 71),Z5274,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),(R (R Z7810 u104 104) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4307,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z5344,Z788,Z788⟩,⟨Z1743,Z6414,Z1743,Z1743⟩,Z2651⟩,⟨⟨Z292,Z4675,Z292,Z292⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5613 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1893,(R Z6861 u116 116),Z1893,Z1893⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z457,Z4860,Z457,Z457⟩,⟨(R u71 Z1171 71),(R Z5734 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7072 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3372⟩,⟨⟨Z599,Z5039,Z599,Z599⟩,⟨Z1439,Z5866,Z1439,Z1439⟩,⟨Z2396,(R (R Z7481 u104 104) u116 116),Z2396,Z2396⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4490,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z807,Z5365,Z807,Z807⟩,⟨Z1762,(R (R Z6550 u28 28) u104 104),Z1762,Z1762⟩,Z2680⟩,⟨⟨(R u7 Z317 7),(R Z4715 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5648 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6893,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z485,Z4886,Z485,Z485⟩,⟨(R u84 Z1215 84),Z5768,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u108 108),(R Z7123 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3430⟩,⟨⟨Z663,Z5201,Z663,Z663⟩,⟨(R u91 Z1585 91),(R Z6022 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2454,(R Z7596 u28 28),Z2454,Z2454⟩,Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4558,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z5392,Z864,Z864⟩,⟨Z1814,(R (R Z6682 u104 104) u116 116),Z1814,Z1814⟩,(R Z2821 u117 117)⟩,⟨⟨(R u7 Z338 7),Z4776,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5681,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R Z6941 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u107 Z526 107),Z4940,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5818,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2260,(R Z7198 u108 108),Z2260,Z2260⟩,Z3517⟩,⟨⟨(R u7 Z707 7),Z5256,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u94 94),Z6138,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2507,(R (R Z7757 u28 28) u116 116),Z2507,Z2507⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4631,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z904 84),(R Z5412 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z6749,Z1833,Z1833⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z392 1),Z4797,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5700,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,(R (R Z6996 u28 28) u104 104),Z2046,Z2046⟩,(R Z3315 u127 127)⟩,⟨⟨Z564,Z5006,Z564,Z564⟩,⟨(R (R u91 Z1392 91) u123 123),Z5840,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2339,(R Z7445 u28 28),Z2339,Z2339⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R Z5288 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6318,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7823 u104 104) u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4239 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34319 ok34319)
