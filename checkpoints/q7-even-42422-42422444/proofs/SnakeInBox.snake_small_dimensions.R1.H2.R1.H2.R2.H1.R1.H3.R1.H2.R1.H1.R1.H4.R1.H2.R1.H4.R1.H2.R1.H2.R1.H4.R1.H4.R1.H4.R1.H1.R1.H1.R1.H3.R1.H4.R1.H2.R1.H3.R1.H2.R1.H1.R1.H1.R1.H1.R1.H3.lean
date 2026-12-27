import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23972 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1008905279020417076) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 172627285393434) (lf 1053965465221333076) (lf 172627285393434) (lf 172627285393434)) (node (lf 13208400238163494748198) (lf 108863999754272) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3383707)) (node (node (lf 5570224147) (lf 864791189650931766) (lf 5570224147) (lf 5570224147)) (node (lf 44535120437257) (lf 1130488177992351752) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952559) (lf 972886383914582086) (lf 17248952559) (lf 17248952559)) (lf 1026943869403299936)) (node (node (lf 55528894275619) (lf 119852807815226) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734814781461) (lf 7305577260705321746440) (lf 46734814781461) (lf 46734814781461)) (lf 2056381) (lf 123155503644744)) (node (node (lf 11745452199) (lf 8634058116775067467840) (lf 11745452199) (lf 11745452199)) (node (lf 6510338135) (lf 8191291192222633558024) (lf 6510338135) (lf 6510338135)) (lf 3522875) (lf 1053936877918699564))) (node (node (node (lf 4630814725) (lf 1008905279020531764) (lf 4630814725) (lf 4630814725)) (node (lf 1581121) (lf 8412724221582542372950) (lf 1581121) (lf 1581121)) (node (lf 2040037) (lf 104465954013220) (lf 2040037) (lf 2040037)) (lf 136349643530360)) (node (node (lf 99516071190661) (lf 1080963973643829302) (lf 99516071190661) (lf 99516071190661)) (node (lf 129207314768067) (lf 137998104789004) (lf 129207314768067) (lf 129207314768067)) (lf 2007219) (lf 981879286968041516)) (node (node (lf 125906229502117) (lf 1026938369496236090) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311441748167) (lf 891787497707929608) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513) (lf 1053959970750283862)) (node (node (lf 12148170899) (lf 9150639008433912496192) (lf 12148170899) (lf 12148170899)) (node (lf 6510338129) (lf 104465953816588) (lf 6510338129) (lf 6510338129)) (lf 3277139) (lf 1008900880974020652))) (node (node (node (lf 83572078723204) (lf 8486466143189543338036) (lf 83572078723204) (lf 83572078723204)) (node (lf 15235326147) (lf 8634103167064992415834) (lf 15235326147) (lf 15235326147)) (node (lf 16175177963) (lf 118759604551728) (lf 16175177963) (lf 16175177963)) (lf 9060286522)) (node (node (lf 14698143899) (lf 8265123229802647207990) (lf 14698143899) (lf 14698143899)) (node (lf 14027448519) (lf 138004682096672) (lf 14027448519) (lf 14027448519)) (lf 991351) (lf 1116991673835913268)) (node (node (lf 1368201) (lf 1080990361923141690) (lf 1368201) (lf 1368201)) (node (lf 66526426882121) (lf 7674611221371986198536) (lf 66526426882121) (lf 66526426882121)) (lf 3227927) (lf 1080990364607578214)) (node (node (lf 1499191) (lf 1035947767908483144) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 104465953882132) (lf 1859683) (lf 1859683)) (lf 3539301) (lf 8855401020266358947884))) (node (node (node (lf 1695919) (lf 8634103146174271488052) (lf 1695919) (lf 1695919)) (node (lf 56630687899719) (lf 8855491120846208843872) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090855) (lf 130854635896942) (lf 132507192090855) (lf 132507192090855)) (lf 136348502523976)) (node (node (lf 2617548835) (lf 9150620988537844842550) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (lf 1117028512710705334) (lf 125354526933050)) (node (node (lf 1053937981793255562) (lf 1008911876090396736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376087579) (lf 882809989696618504) (lf 6376087579) (lf 6376087579)) (lf 3375405) (lf 819749695819005996)) (node (node (lf 106115288719513) (lf 1117021358502264904) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772442787) (lf 12752191510) (lf 15772442787) (lf 15772442787)) (lf 3359091) (lf 8634112148975479734316)))) (node (node (node (node (lf 1335429) (lf 864790090139303988) (lf 1335429) (lf 1335429)) (node (lf 12953559213) (lf 1053967664244621396) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 130854232637472) (lf 16040911047) (lf 16040911047)) (lf 3506559)) (node (node (lf 12013756563) (lf 8412580088802280210486) (lf 12013756563) (lf 12013756563)) (node (lf 12101460469257547055112) (lf 134699301601288) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 17248952529) (lf 1071971073275052112) (lf 17248952529) (lf 17248952529)) (lf 1053968765702455398)) (node (node (lf 12148056227) (lf 128649974579258) (lf 12148056227) (lf 12148056227)) (node (lf 5704818709) (lf 101164196741128) (lf 5704818709) (lf 5704818709)) (lf 2007277) (lf 131951596798024)) (node (node (lf 16040583343) (lf 8486511185782886891584) (lf 16040583343) (lf 16040583343)) (node (lf 123710025195727) (lf 6124985642184786214924) (lf 123710025195727) (lf 123710025195727)) (lf 3440961) (lf 864785692092792876))) (node (node (node (lf 13221568645) (lf 1080962874132201524) (lf 13221568645) (lf 13221568645)) (node (lf 106115624304824) (lf 8486529212276024311894) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076604459) (lf 972868784883105830) (lf 61030076604459) (lf 61030076604459)) (lf 1026915282100977708)) (node (node (lf 152837887811602) (lf 1008906378532257846) (lf 152837887811602) (lf 152837887811602)) (node (lf 14027415693) (lf 1103500665357533196) (lf 14027415693) (lf 14027415693)) (lf 2023603) (lf 1053936881006100524)) (node (node (lf 1368103) (lf 1026940568519524410) (lf 1368103) (lf 1368103)) (node (lf 122609976631495) (lf 999873890375434248) (lf 122609976631495) (lf 122609976631495)) (lf 3195139) (lf 1026940572009267290)) (node (node (lf 1482805) (lf 123151745450056) (lf 1482805) (lf 1482805)) (node (lf 6510288929) (lf 1071957875780075532) (lf 6510288929) (lf 6510288929)) (lf 3424599) (lf 1116987273641525292))) (node (node (node (lf 1663115) (lf 8265123228703135580212) (lf 1663115) (lf 1663115)) (node (lf 14161633475) (lf 8855473103149164445786) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 972885277557686320) (lf 16175177957) (lf 16175177957)) (lf 136348502523962)) (node (node (lf 10403094669) (lf 9150566945342316298294) (lf 10403094669) (lf 10403094669)) (node (lf 14966972619) (lf 16443179056) (lf 14966972619) (lf 14966972619)) (lf 974951) (lf 963870386016665654)) (node (node (lf 101166211170440) (lf 1117024657037197370) (lf 101166211170440) (lf 101166211170440)) (node (lf 66526963769417) (lf 882780298319101960) (lf 66526963769417) (lf 66526963769417)) (lf 3244315) (lf 1117024659184746608)) (node (node (lf 105015777091751) (lf 1026943867054456904) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 7305793440084505690132) (lf 7181492323) (lf 7181492323)) (lf 3359083) (lf 8486484153190006341676))) (node (node (node (lf 401421) (lf 8855473082258443518004) (lf 401421) (lf 401421)) (node (lf 963883583311200390) (lf 8855473108646722584676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411994799) (lf 1071964475802632260) (lf 131407411994799) (lf 131407411994799)) (lf 126452897726548)) (node (node (lf 3422871587) (lf 105557948629050) (lf 3422871587) (lf 3422871587)) (node (lf 6107619411) (lf 6272523563778688778248) (lf 6107619411) (lf 6107619411)) (lf 206716307161176) (lf 136349643374650)) (node (node (lf 24741897609229) (lf 1080969471202066496) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245001371) (lf 1071961174046523400) (lf 122610245001371) (lf 122610245001371)) (lf 3375413) (lf 8412535047308448284716)) (node (node (lf 136901614297241) (lf 1026938369496236116) (lf 136901614297241) (lf 136901614297241)) (node (lf 195719848542244) (lf 118759604551702) (lf 195719848542244) (lf 195719848542244)) (lf 3252619) (lf 7084369478396991160372)))) (node (node (node (node (lf 1597575) (lf 8412580087702768582708) (lf 1597575) (lf 1597575)) (node (lf 1548461) (lf 1080990361923141716) (lf 1548461) (lf 1548461)) (node (lf 16175128805) (lf 999906875724562464) (lf 16175128805) (lf 16175128805)) (lf 10201653320)) (node (node (lf 46732801122323) (lf 9150449851752004452406) (lf 46732801122323) (lf 46732801122323)) (node (lf 181425458995266) (lf 138001461084168) (lf 181425458995266) (lf 181425458995266)) (node (lf 974899) (lf 7969885260326791331908) (lf 974899) (lf 974899)) (lf 1117021359509012586)) (node (node (lf 125906229436579) (lf 119852807913530) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232775720983) (lf 972852292208476168) (lf 52232775720983) (lf 52232775720983)) (lf 210014640652382) (lf 123155503644756)) (node (node (lf 7583834161) (lf 8486529200181396406336) (lf 7583834161) (lf 7583834161)) (node (lf 122610245099679) (lf 76967961608204) (lf 122610245099679) (lf 122610245099679)) (lf 3342663) (lf 8412580083304722071596))) (node (node (node (lf 13221666949) (lf 1008905279020630068) (lf 13221666949) (lf 13221666949)) (node (lf 140750441906360) (lf 8634112172065223917654) (lf 140750441906360) (lf 140750441906360)) (node (lf 1630361895557480490) (lf 101166478655530) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116987274648551468)) (node (node (lf 118757524668552) (lf 1080963973643927606) (lf 118757524668552) (lf 118757524668552)) (node (lf 14027366541) (lf 137999715434528) (lf 14027366541) (lf 14027366541)) (lf 1859795) (lf 98966247637044)) (node (node (lf 12282290339) (lf 1026943867054456890) (lf 12282290339) (lf 12282290339)) (node (lf 1108007568621101254) (lf 828752500516749320) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3326211) (lf 1026943870544150624)) (node (node (lf 169328347742228) (lf 1008923970718318664) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490649) (lf 999880487445200916) (lf 141302345490649) (lf 141302345490649)) (lf 3318163) (lf 1026915279752036396))) (node (node (node (lf 1302667) (lf 8855419039062914973748) (lf 1302667) (lf 1302667)) (node (lf 55531042021443) (lf 9150666044325327929434) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676909) (lf 972891874627551280) (lf 15906676909) (lf 15906676909)) (lf 1116998269764829248)) (node (node (lf 10335977612) (lf 8855446061760190873654) (lf 10335977612) (lf 10335977612)) (node (lf 16040845519) (lf 138004682096688) (lf 16040845519) (lf 16040845519)) (lf 7986798647) (lf 1080963976328511542)) (node (node (lf 1342130966025822242) (lf 1008911876090298432) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 136904298930329) (lf 999873890375565320) (lf 136904298930329) (lf 136904298930329)) (lf 3309861) (lf 8043591158634331406380)) (node (node (lf 1107986675685277862) (lf 1035953265466703944) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504023779) (lf 7969885233938512265236) (lf 15504023779) (lf 15504023779)) (lf 3285391) (lf 8412724198492798189612))) (node (node (node (lf 663561) (lf 9150666023434607001652) (lf 663561) (lf 663561)) (node (lf 8486466157489704943750) (lf 9150666049822886068324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080995317645164718) (lf 1071965575314260038) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 981902375571374166)) (node (node (lf 15235063971) (lf 1008911876090232890) (lf 15235063971) (lf 15235063971)) (node (lf 14698602707) (lf 7305541231908302716936) (lf 14698602707) (lf 14698602707)) (lf 17249018041) (lf 1026926278358106176)) (node (node (lf 1351104630041640972) (lf 8412679173491640680512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1126021967331803290) (lf 7969876220142187741192) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522869) (lf 9150404810258172526636)) (node (node (lf 12416622745) (lf 1008926169741606996) (lf 12416622745) (lf 12416622745)) (node (lf 15369789637) (lf 936857579513495574) (lf 15369789637) (lf 15369789637)) (lf 3449251) (lf 8264961099116549947444)))) (node (node (node (node (lf 1597603) (lf 9150449850652492824628) (lf 1597603) (lf 1597603)) (node (lf 105565935550622) (lf 1117024657037197396) (lf 105565935550622) (lf 105565935550622)) (node (lf 1974503) (lf 972891874627551264) (lf 1974503) (lf 1974503)) (lf 123155503964256)) (node (node (lf 99516071190675) (lf 1008906378532159542) (lf 99516071190675) (lf 99516071190675)) (node (lf 14698504387) (lf 1130517864806744072) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 8191327255104513048646) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864785696656195628)) (node (node (lf 12148056197) (lf 128649974677562) (lf 12148056197) (lf 12148056197)) (node (lf 65426780905495) (lf 74770012176392) (lf 65426780905495) (lf 65426780905495)) (lf 17249018097) (lf 131951596798036)) (node (node (lf 3959873587) (lf 8634112159970596012096) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926440472734) (lf 972854491231813644) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244363) (lf 9150449846254446313516))) (node (node (node (lf 1368199) (lf 1080962874132299828) (lf 1368199) (lf 1368199)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234498218) (lf 972881984525893674) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 100064618414134)) (node (node (lf 972878684850651272) (lf 8486466144289054965814) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 129756332376204) (lf 138002265882656) (lf 129756332376204) (lf 129756332376204)) (lf 2040053) (lf 1008905282778824756)) (node (node (lf 8486322024707295297670) (lf 1053967664244621370) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106603593) (lf 7674593206973476683784) (lf 48934106603593) (lf 48934106603593)) (lf 3547567) (lf 1053967667331678308)) (node (node (lf 9002857885867424759972) (lf 1080981565829988424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709958062288) (lf 8781397857995132813332) (lf 123709958062288) (lf 123709958062288)) (lf 3375461) (lf 1116987273641623596))) (node (node (node (lf 1433735) (lf 8634085131775761973300) (lf 1433735) (lf 1433735)) (node (lf 15369543813) (lf 9150612004428334268512) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 111063426596938) (lf 7584211051) (lf 7584211051)) (lf 125353386082376)) (node (node (lf 12617678988) (lf 8855464076158700388406) (lf 12617678988) (lf 12617678988)) (node (lf 7583965257) (lf 138004682702958) (lf 7583965257) (lf 7583965257)) (lf 16712130743) (lf 10201235514)) (node (node (lf 783720904639398026) (lf 1080969471201968192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 136354006220952) (lf 936849886690279432) (lf 136354006220952) (lf 136354006220952)) (lf 3195179) (lf 8855247897879028072492)) (node (node (lf 12416639157) (lf 1053968763756265544) (lf 12416639157) (lf 12416639157)) (node (lf 15772475619) (lf 114354578259990) (lf 15772475619) (lf 15772475619)) (lf 3408241) (lf 9150593961442522431532))) (node (node (node (lf 1543675923) (lf 1026920777309962294) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 1130480481410842632) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713616) (lf 936856487383924804) (lf 202317723713616) (lf 202317723713616)) (lf 1035947770123173978)) (node (node (lf 8338730055520019054755) (lf 1080969471201902650) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 666607513789169672) (lf 14698569875) (lf 14698569875)) (lf 2056427) (lf 1116998270905679936)) (node (node (lf 1062944631225090188) (lf 9150548936441364922432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794709) (lf 7969885227341442498568) (lf 794709) (lf 794709)) (lf 3359035) (lf 981879282807029804)) (node (node (lf 136902151184537) (lf 1080983764853276756) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892455) (lf 114354578391072) (lf 1892455) (lf 1892455)) (lf 3187075) (lf 864790088797077556))))) (node (node (node (node (node (lf 1106053) (lf 1080962874132086836) (lf 1106053) (lf 1106053)) (node (lf 172627285327898) (lf 1080987063388209236) (lf 172627285327898) (lf 172627285327898)) (node (lf 16040911075) (lf 114361557975072) (lf 16040911075) (lf 16040911075)) (lf 3408255)) (node (node (lf 10403094675) (lf 7896071254737473241142) (lf 10403094675) (lf 10403094675)) (node (lf 48933166948361) (lf 134699301470216) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194321) (lf 1071965575716913222) (lf 16175194321) (lf 16175194321)) (lf 1035951068658057312)) (node (node (lf 55528894341157) (lf 123151745351738) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973385285) (lf 7674512142180183867400) (lf 5973385285) (lf 5973385285)) (lf 2105589) (lf 125354526933064)) (node (node (lf 12819226795) (lf 8855419045659984740416) (lf 12819226795) (lf 12819226795)) (node (lf 6376087639) (lf 8781587002582412951560) (lf 6376087639) (lf 6376087639)) (lf 3350935) (lf 1080958476085575724))) (node (node (node (lf 9463472261) (lf 1026919677798449204) (lf 9463472261) (lf 9463472261)) (node (lf 21475369008) (lf 8486511197877514797142) (lf 21475369008) (lf 21475369008)) (node (lf 2040049) (lf 882806693040783396) (lf 2040049) (lf 2040049)) (lf 94567060275244)) (node (node (lf 12147925125) (lf 1116992771199664182) (lf 12147925125) (lf 12147925125)) (node (lf 8634058124478159274122) (lf 1130493675819008012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056439) (lf 1008900884732313644)) (node (node (lf 125905692565637) (lf 1035945568885194810) (lf 125905692565637) (lf 125905692565637)) (node (lf 122610110881991) (lf 909801896485847048) (lf 122610110881991) (lf 122610110881991)) (lf 17248821441) (lf 1080981568514555990)) (node (node (lf 12282388643) (lf 9150666030031676768320) (lf 12282388643) (lf 12282388643)) (node (lf 6510338081) (lf 882806691430170636) (lf 6510338081) (lf 6510338081)) (lf 3391829) (lf 1026915279751938092))) (node (node (node (lf 1155211) (lf 8634040095779488186420) (lf 1155211) (lf 1155211)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 118760007204912) (lf 15906726117) (lf 15906726117)) (lf 126452897726522)) (node (node (lf 14698111123) (lf 8412697182392592056374) (lf 14698111123) (lf 14698111123)) (node (lf 14966989007) (lf 1130496975964553252) (lf 14966989007) (lf 14966989007)) (lf 8121147495) (lf 864791194214334518)) (node (node (lf 1515685) (lf 1117019159478976570) (lf 1515685) (lf 1515685)) (node (lf 53332287332425) (lf 8781415865796572561416) (lf 53332287332425) (lf 53332287332425)) (lf 3277079) (lf 1117019161626607718)) (node (node (lf 30239992635415) (lf 1053962166686400584) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 882806691967041556) (lf 6913040483) (lf 6913040483)) (lf 3359079) (lf 9150548925446248644652))) (node (node (node (lf 927837191354269830) (lf 8855464075059188760628) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 56630687883331) (lf 9150639026026098540640) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192090831) (lf 891820490707484740) (lf 132507192090831) (lf 132507192090831)) (lf 117656804573268)) (node (node (lf 2885984291) (lf 8855491097756464660534) (lf 2885984291) (lf 2885984291)) (node (lf 5839167571) (lf 630578716099051528) (lf 5839167571) (lf 5839167571)) (lf 2039929) (lf 126454038577210)) (node (node (lf 1417261) (lf 1026926274868314176) (lf 1417261) (lf 1417261)) (node (lf 6107586635) (lf 891817188951375880) (lf 6107586635) (lf 6107586635)) (lf 3391789) (lf 7896026213243641315372)) (node (node (lf 136902151184567) (lf 1117024657037197384) (lf 136902151184567) (lf 136902151184567)) (node (lf 8634112179769926238370) (lf 107764488110102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391859) (lf 9150620983040286703660)))) (node (node (node (node (lf 1597573) (lf 7896071253637961613364) (lf 1597573) (lf 1597573)) (node (lf 1581245) (lf 1080989262411497556) (lf 1581245) (lf 1581245)) (node (lf 16577781959) (lf 891820483057057824) (lf 16577781959) (lf 16577781959)) (lf 3539327)) (node (node (lf 14161240211) (lf 8486367065097252634678) (lf 14161240211) (lf 14161240211)) (node (lf 12101460473106039095304) (lf 137997836484616) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1153054011731837136) (lf 999917877283504216) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1117019160485757030)) (node (node (lf 15369281699) (lf 131948912115770) (lf 15369281699) (lf 15369281699)) (node (lf 12544182333624451366932) (lf 882780298318888968) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1941693) (lf 136349643374664)) (node (node (lf 4362477613) (lf 8634085138372831739968) (lf 4362477613) (lf 4362477613)) (node (lf 123710025195679) (lf 6272559594774731063308) (lf 123710025195679) (lf 123710025195679)) (lf 3473729) (lf 7896071249239915102252))) (node (node (node (lf 10000375941) (lf 1116991671688036404) (lf 10000375941) (lf 10000375941)) (node (lf 1153027620231151800) (lf 8634103164865969160278) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1630363545429098570) (lf 882806693175001126) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035922481355735084)) (node (node (lf 119307280490633) (lf 1026920777310175286) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713357) (lf 1103489670777962516) (lf 13624713357) (lf 13624713357)) (lf 2056419) (lf 1080958478770372652)) (node (node (lf 161631833481250) (lf 1053962166686400570) (lf 161631833481250) (lf 161631833481250)) (node (lf 999917878962176198) (lf 1071931485487104008) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227907) (lf 1053962169773539418)) (node (node (lf 169328347856932) (lf 125351037141064) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510223393) (lf 972881982512627724) (lf 6510223393) (lf 6510223393)) (lf 3490135) (lf 963864884029325356))) (node (node (node (lf 1155085) (lf 8412697181293080428596) (lf 1155085) (lf 1155085)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 936857579513495600) (lf 1974509) (lf 1974509)) (lf 105562176651328)) (node (node (lf 12684845205) (lf 8412724203990356328502) (lf 12684845205) (lf 12684845205)) (node (lf 16040714443) (lf 16845832240) (lf 16040714443) (lf 16040714443)) (lf 974935) (lf 1008906382290452534)) (node (node (lf 1400875) (lf 105558754000960) (lf 1400875) (lf 1400875)) (node (lf 136904298930391) (lf 891787497708060680) (lf 136904298930391) (lf 136904298930391)) (lf 3277083) (lf 7084360466799689891884)) (node (node (lf 855785096552530086) (lf 1053965465221333064) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6913024067) (lf 7674728321559367811092) (lf 6913024067) (lf 6913024067)) (lf 3391851) (lf 8634058105779951190060))) (node (node (node (lf 663565) (lf 9150620987438333214772) (lf 663565) (lf 663565)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317913796814) (lf 936857586492899398) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 128651921014868)) (node (node (lf 6644097059) (lf 105558753935418) (lf 6644097059) (lf 6644097059)) (node (lf 5839151171) (lf 630578717843881992) (lf 5839151171) (lf 5839151171)) (lf 25233924184) (lf 105563317403712)) (node (node (lf 26941055082509) (lf 1116998268757901376) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410684874907) (lf 7305793433487435923464) (lf 120410684874907) (lf 120410684874907)) (lf 3391797) (lf 8486322023603420708908)) (node (node (lf 12953526453) (lf 1035945568885194836) (lf 12953526453) (lf 12953526453)) (node (lf 1603336999258325028) (lf 122058139484182) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375481) (lf 819754093060210740)))) (node (node (node (node (lf 1597579) (lf 8486367063997741006900) (lf 1597579) (lf 1597579)) (node (lf 106115691372719) (lf 1117019159478976596) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711999717) (lf 936857579513495584) (lf 16711999717) (lf 16711999717)) (lf 10201653332)) (node (node (lf 46732801122309) (lf 100061195862070) (lf 46732801122309) (lf 46732801122309)) (node (lf 181426532737090) (lf 1130512367248523272) (lf 181426532737090) (lf 181426532737090)) (node (lf 811091) (lf 7969930296323065118788) (lf 811091) (lf 811091)) (lf 1117024658043895920)) (node (node (lf 12148121765) (lf 123151745450042) (lf 12148121765) (lf 12148121765)) (node (lf 48934106488855) (lf 999873890375352328) (lf 48934106488855) (lf 48934106488855)) (lf 25636552814) (lf 125354526933076)) (node (node (lf 1466419) (lf 8634103152771341254720) (lf 1466419) (lf 1466419)) (node (lf 1008928926708973774) (lf 76969035431948) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457353) (lf 8486367059599694495788))) (node (node (node (lf 13221798021) (lf 1026919677798547508) (lf 13221798021) (lf 13221798021)) (node (lf 4765294659) (lf 8855473100950141190230) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 104465954062378) (lf 131407411962027) (lf 131407411962027)) (lf 98965106786356)) (node (node (lf 118759605084308) (lf 1116992771199762486) (lf 118759605084308) (lf 118759605084308)) (node (lf 15906513037) (lf 16442064928) (lf 15906513037) (lf 15906513037)) (lf 1859763) (lf 98966247735348)) (node (node (lf 15503515811) (lf 1053965465221333050) (lf 15503515811) (lf 15503515811)) (node (lf 1108007568553951430) (lf 7969732104954111623176) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3449251) (lf 1053965468308422752)) (node (node (lf 101716973740181) (lf 1026938369496236104) (lf 101716973740181) (lf 101716973740181)) (node (lf 141302345490641) (lf 6272640663966070390804) (lf 141302345490641) (lf 141302345490641)) (lf 3342687) (lf 1035922479140995116))) (node (node (node (lf 1433739) (lf 9150566944242804670516) (lf 1433739) (lf 1433739)) (node (lf 55531042054213) (lf 8486529217773582450784) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941677) (lf 999917870841004080) (lf 1941677) (lf 1941677)) (lf 9060384840)) (node (node (lf 12617728148) (lf 9150593966940080570422) (lf 12617728148) (lf 12617728148)) (node (lf 1712209) (lf 16443228344) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 1116992773347541046)) (node (node (lf 129204361732267) (lf 1026926274868215872) (lf 129204361732267) (lf 129204361732267)) (node (lf 136354476007638) (lf 104465953783816) (lf 136354476007638) (lf 136354476007638)) (lf 3211559) (lf 8264952087519248678956)) (node (node (lf 1107989974287311014) (lf 1053967664244621384) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15772459235) (lf 8191246162823429537812) (lf 15772459235) (lf 15772459235)) (lf 3309935) (lf 8486511174787770613804))) (node (node (node (lf 401441) (lf 100060390441014) (lf 401441) (lf 401441)) (node (lf 44535120453701) (lf 9150639029324633423974) (lf 44535120453701) (lf 44535120453701)) (node (lf 1076488969238724782) (lf 972891881070067792) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1008923973335646294)) (node (node (lf 11476983971) (lf 1026926274868150330) (lf 11476983971) (lf 11476983971)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (lf 141303956054201) (lf 1035933477612863552)) (node (node (lf 103915460059277) (lf 8486466149786613104704) (lf 103915460059277) (lf 103915460059277)) (node (lf 1126020317460381850) (lf 8191237149027105013768) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359031) (lf 864785690750566444)) (node (node (lf 16711622837) (lf 1026940568519524436) (lf 16711622837) (lf 16711622837)) (node (lf 15906676933) (lf 101166210138144) (lf 15906676933) (lf 15906676933)) (lf 3473785) (lf 8412535051706494795828)))) (node (node (node (node (lf 7158066364012550996100) (lf 98961684234292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105565935485086) (lf 8265123247394833252438) (lf 105565935485086) (lf 105565935485086)) (node (lf 2040039) (lf 999913472794427424) (lf 2040039) (lf 2040039)) (lf 125354527219812)) (node (node (lf 12147925139) (lf 1026920777310076982) (lf 12147925139) (lf 12147925139)) (node (lf 15772246211) (lf 1103500665089097736) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 8781623065464292442182) (lf 2023669) (lf 2023669)) (lf 94568201125932)) (node (node (lf 15369412773) (lf 131948912214074) (lf 15369412773) (lf 15369412773)) (node (lf 103367511432038939215151174) (lf 101164196823048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018081) (lf 136349643374676)) (node (node (lf 3959840787) (lf 8855473088855513284672) (lf 3959840787) (lf 3959840787)) (node (lf 1004422578034032798) (lf 828752500785184780) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293515) (lf 94563637723180))) (node (node (node (lf 1630343) (lf 1116991671688134708) (lf 1630343) (lf 1630343)) (node (lf 13356277955) (lf 8634085152666482901082) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234301610) (lf 1071961176328224810) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1035927978913873974)) (node (node (lf 1269787) (lf 8634040096878999814198) (lf 1269787) (lf 1269787)) (node (lf 129755929673868) (lf 138002668584992) (lf 129755929673868) (lf 129755929673868)) (lf 2007269) (lf 1026919681288339508)) (node (node (lf 1368229) (lf 1080989262411497530) (lf 1368229) (lf 1368229)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (lf 3383707) (lf 1080989265095950436)) (node (node (lf 9002857885867424759956) (lf 1117010363385823304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140752589668568) (lf 882786895388868628) (lf 140752589668568) (lf 140752589668568)) (lf 3391845) (lf 8265105209906579554348))) (node (node (node (lf 1695879) (lf 8855446060660679245876) (lf 1695879) (lf 1695879)) (node (lf 125357547602052) (lf 8634112177562782056544) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211047) (lf 114361961480272) (lf 7584211047) (lf 7584211047)) (lf 126452897726536)) (node (node (lf 12819095707) (lf 9150611981338590085174) (lf 12819095707) (lf 12819095707)) (node (lf 15101206735) (lf 138001864179780) (lf 15101206735) (lf 15101206735)) (lf 16577781975) (lf 117657945423930)) (node (node (lf 8633859947400709554314) (lf 1116998268757803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1117015867454570648) (lf 972878683709308936) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244331) (lf 9150395803058917769260)) (node (node (lf 101717107974297) (lf 1080990361923141704) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007363) (lf 882796790993436694) (lf 15504007363) (lf 15504007363)) (lf 3441009) (lf 8634103141776224976940))) (node (node (node (lf 1812111379) (lf 1053942375476838454) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 1103463281693196296) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723713584) (lf 972885284402954308) (lf 202317723713584) (lf 202317723713584)) (lf 1080983766396960858)) (node (node (lf 1351717) (lf 1116998268757737530) (lf 1351717) (lf 1351717)) (node (lf 5973385299) (lf 666607514862911496) (lf 5973385299) (lf 5973385299)) (lf 2056411) (lf 10201235528)) (node (node (lf 1062952877763674252) (lf 8265123235300205346880) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 191321466421332) (lf 8191246156226359771144) (lf 191321466421332) (lf 191321466421332)) (lf 3391803) (lf 1008900880973905964)) (node (node (lf 16711622809) (lf 1117012562409111636) (lf 16711622809) (lf 16711622809)) (node (lf 61029808136231) (lf 118753161773088) (lf 61029808136231) (lf 61029808136231)) (lf 3219847) (lf 98960878813236))))) (node (node (node (node (node (lf 1138821) (lf 1116991671687921716) (lf 1138821) (lf 1138821)) (node (lf 1414162721943142426) (lf 1117015860944044116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007367) (lf 118759604551712) (lf 15504007367) (lf 15504007367)) (lf 3441023)) (node (node (lf 12013707411) (lf 8043645207327418089526) (lf 12013707411) (lf 12013707411)) (node (lf 48933703852041) (lf 137997836353544) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303419363537) (lf 972888582937837642) (lf 141303419363537) (lf 141303419363537)) (lf 1080987064931844192)) (node (node (lf 10773348923200854310916) (lf 125351037042746) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973385237) (lf 74768938352648) (lf 5973385237) (lf 5973385237)) (lf 2105581) (lf 126454038577224)) (node (node (lf 16040452267) (lf 9150566950839874437184) (lf 16040452267) (lf 16040452267)) (node (lf 1576312652513886294) (lf 8191327221019652587528) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3375425) (lf 1116987273641410604))) (node (node (node (lf 10000343173) (lf 1035926877187407924) (lf 10000343173) (lf 10000343173)) (node (lf 21475368992) (lf 8634085150467459645526) (lf 21475368992) (lf 21475368992)) (node (lf 136355549855972) (lf 972881984123240484) (lf 136355549855972) (lf 136355549855972)) (lf 94567060373548)) (node (node (lf 810731505810817156) (lf 963870381587464246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14027415749) (lf 1130496974353940492) (lf 14027415749) (lf 14027415749)) (lf 2023651) (lf 1026915283241828396)) (node (node (lf 125906229436549) (lf 1080981565829988410) (lf 125906229436549) (lf 125906229436549)) (node (lf 135804653084887) (lf 936823494652723208) (lf 135804653084887) (lf 135804653084887)) (lf 1157561459784024256) (lf 1117010365533585494)) (node (node (lf 12282388627) (lf 117653516222536) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018385) (lf 891813890684928012) (lf 53332690018385) (lf 53332690018385)) (lf 3490133) (lf 1035922479140896812))) (node (node (node (lf 1269899) (lf 8855401024664405458996) (lf 1269899) (lf 1269899)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 1941739) (lf 891820483057057840) (lf 1941739) (lf 1941739)) (lf 131950455947322)) (node (node (lf 120407194820755) (lf 8486484158687564480566) (lf 120407194820755) (lf 120407194820755)) (node (lf 16040730831) (lf 137999715532836) (lf 16040730831) (lf 16040730831)) (lf 8121147479) (lf 100065759264822)) (node (node (lf 1351817) (lf 1080992560946430010) (lf 1351817) (lf 1351817)) (node (lf 66526963769429) (lf 101164196954120) (lf 66526963769429) (lf 66526963769429)) (lf 3326231) (lf 1080992563630833770)) (node (node (lf 1396180759362289702) (lf 1080983764853276744) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 7181475939) (lf 891813891221798932) (lf 7181475939) (lf 7181475939)) (lf 3424615) (lf 8265123224305089069100))) (node (node (node (lf 106505) (lf 9150611980239078457396) (lf 106505) (lf 106505)) (node (lf 1468229559387742274) (lf 9150666047623862812768) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 132507192090799) (lf 936856486981271620) (lf 132507192090799) (lf 132507192090799)) (lf 119855827861588)) (node (node (lf 3422855203) (lf 9150639002936354357302) (lf 3422855203) (lf 3422855203)) (node (lf 6107603027) (lf 630578716770140168) (lf 6107603027) (lf 6107603027)) (lf 206716307161176) (lf 128653061865530)) (node (node (lf 26941055131685) (lf 1035933474257272896) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586587) (lf 936853185225162760) (lf 6107586587) (lf 6107586587)) (lf 3440941) (lf 8043600165833586163756)) (node (node (lf 12416639129) (lf 981902372551442516) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 108863999754262) (lf 1876069) (lf 1876069)) (lf 3424627) (lf 9150638997438796218412)))) (node (node (node (node (lf 1204359) (lf 8043645206227906461748) (lf 1204359) (lf 1204359)) (node (lf 12685058221) (lf 1117018059967332436) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 936856480001851424) (lf 15503777959) (lf 15503777959)) (lf 98966248153140)) (node (node (lf 945853788618653843) (lf 8633941017687197483062) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12101460473106039078920) (lf 134702523547656) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974947) (lf 1071975471321563224) (lf 974947) (lf 974947)) (lf 1117019160754192486)) (node (node (lf 99517413499043) (lf 136347495497786) (lf 99517413499043) (lf 99517413499043)) (node (lf 1761367) (lf 891787497707847688) (lf 1761367) (lf 1761367)) (lf 1153058959936815292) (lf 117657945423956)) (node (node (lf 62126769446957) (lf 8855446067257749012544) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025162911) (lf 666609713886167052) (lf 123710025162911) (lf 123710025162911)) (lf 3522881) (lf 8043645201829859950636))) (node (node (node (lf 13221601413) (lf 963869282075836468) (lf 13221601413) (lf 13221601413)) (node (lf 140750441922748) (lf 8855464093750886432854) (lf 140750441922748) (lf 140750441922748)) (node (lf 1630363545429098538) (lf 7969876236634862157862) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1053936879865249836)) (node (node (lf 119309428007061) (lf 1035927976699134006) (lf 119309428007061) (lf 119309428007061)) (node (lf 15906463885) (lf 134703328296982) (lf 15906463885) (lf 15906463885)) (lf 2056403) (lf 1116987275789402156)) (node (node (lf 161635054706722) (lf 1080983764853276730) (lf 161635054706722) (lf 161635054706722)) (node (lf 1108007568621101266) (lf 6272631650169745866760) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3260675) (lf 1080983767537811546)) (node (node (lf 169328347856916) (lf 131948912214088) (lf 169328347856916) (lf 169328347856916)) (node (lf 12986944728738332016672) (lf 882786895388655636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178845) (lf 981879282807242796))) (node (node (node (lf 1155205) (lf 8486484157588052852788) (lf 1155205) (lf 1155205)) (node (lf 8338874188302428700867) (lf 8855491117547673960538) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 972886377069330480) (lf 16175177901) (lf 16175177901)) (lf 963875882433953856)) (node (node (lf 12684845197) (lf 8486511180285328752694) (lf 12684845197) (lf 12684845197)) (node (lf 14966972615) (lf 134703462531120) (lf 14966972615) (lf 14966972615)) (lf 974903) (lf 1026920780799967286)) (node (node (lf 58827831877675) (lf 963875879145504832) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709622509721) (lf 936823494652854280) (lf 123709622509721) (lf 123709622509721)) (lf 3178789) (lf 810742495758942252)) (node (node (lf 9076653869361651925158) (lf 1080987063388209224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181459523) (lf 7969876226739257507860) (lf 7181459523) (lf 7181459523)) (lf 3441003) (lf 8855419034664868462636))) (node (node (node (lf 270345) (lf 8855491096656953032756) (lf 270345) (lf 270345)) (node (lf 1035945575395639430) (lf 8855491123045232099428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080995317913796782) (lf 972886383511928902) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 131950455947348)) (node (node (lf 11476967587) (lf 963875879145439290) (lf 11476967587) (lf 11476967587)) (node (lf 5839151123) (lf 828739306377019400) (lf 5839151123) (lf 5839151123)) (lf 16712130777) (lf 105563317502016)) (node (node (lf 1351106279510458404) (lf 8043744292016778559552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1126021967331868874) (lf 7453367386077380771848) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424565) (lf 8633895976193365557292)) (node (node (lf 106115288703129) (lf 1080981565829988436) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848296484) (lf 936856480001851414) (lf 195719848296484) (lf 195719848296484)) (lf 3408249) (lf 819754093865517108)))) (node (node (node (node (lf 1335443) (lf 8633941016587685855284) (lf 1335443) (lf 1335443)) (node (lf 106115691372703) (lf 1080992560946430036) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 972886377069330464) (lf 1892581) (lf 1892581)) (lf 117657945825366)) (node (node (lf 1243039678052057092) (lf 963870381587365942) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 14698537163) (lf 1130514566271811592) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 8781623064364780814404) (lf 811059) (lf 811059)) (lf 819749700382408748)) (node (node (lf 11611185285) (lf 125351037141050) (lf 11611185285) (lf 11611185285)) (node (lf 52232641470487) (lf 738665108095631368) (lf 52232641470487) (lf 52232641470487)) (lf 25636552798) (lf 126454038577236)) (node (node (lf 3691421747) (lf 8855464081656258527296) (lf 3691421747) (lf 3691421747)) (node (lf 1008928926708973726) (lf 101164465258508) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490121) (lf 8633941012189639344172))) (node (node (node (lf 7231862348606289805445) (lf 1035926877187506228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 5570601027) (lf 9150621006130030886998) (lf 5570601027) (lf 5570601027)) (node (lf 131407411765419) (lf 882806693443436586) (lf 131407411765419) (lf 131407411765419)) (lf 1008905281637974068)) (node (node (lf 972878684850651272) (lf 8265105215404137693238) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15906414733) (lf 16844718112) (lf 15906414733) (lf 15906414733)) (lf 1728691) (lf 963869286505037876)) (node (node (lf 12282355879) (lf 1080987063388209210) (lf 12282355879) (lf 12282355879)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 3482023) (lf 1117015863091724384)) (node (node (lf 103916265447589) (lf 1035945568885194824) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345441489) (lf 747678905225494548) (lf 141302345441489) (lf 141302345441489)) (lf 3490145) (lf 1053936877918912556))) (node (node (node (lf 1695883) (lf 8412724202890844700724) (lf 1695883) (lf 1695883)) (node (lf 55531042021381) (lf 8634103170363527299168) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 107764891713604) (lf 1957999) (lf 1957999)) (lf 117656804573256)) (node (node (lf 12617728140) (lf 8486529194683838267446) (lf 12617728140) (lf 12617728140)) (node (lf 62128917192777) (lf 16845881528) (lf 62128917192777) (lf 62128917192777)) (lf 16712130791) (lf 105563317338170)) (node (node (lf 129204227498147) (lf 1035933474257174592) (lf 129204227498147) (lf 129204227498147)) (node (lf 123159866687640) (lf 882806691161735176) (lf 123159866687640) (lf 123159866687640)) (lf 3309863) (lf 8412526040109193527340)) (node (node (lf 1107989974220161190) (lf 1080989262411497544) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369789635) (lf 101165404733462) (lf 15369789635) (lf 15369789635)) (lf 3342703) (lf 8634085127377715462188))) (node (node (node (lf 663585) (lf 100061195747382) (lf 663585) (lf 663585)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 999917876880851032) (lf 1974385) (lf 1974385)) (lf 1080981567373705302)) (node (node (lf 12013887651) (lf 1035933474257109050) (lf 12013887651) (lf 12013887651)) (node (lf 14430134419) (lf 7674476113383164837896) (lf 14430134419) (lf 14430134419)) (lf 16711884985) (lf 1053947876122378304)) (node (node (lf 846771849111306380) (lf 8634040102376557953088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794715) (lf 8781532959386884407304) (lf 794715) (lf 794715)) (lf 3424567) (lf 94562832302124)) (node (node (lf 12953526425) (lf 1035947767908483156) (lf 12953526425) (lf 12953526425)) (node (lf 15369543845) (lf 107756703318048) (lf 15369543845) (lf 15369543845)) (lf 3506553) (lf 8855256909476329340980)))) (node (node (node (node (lf 2483200005) (lf 963869282075738164) (lf 2483200005) (lf 2483200005)) (node (lf 864796144030826654) (lf 8486484176279750525014) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16712081637) (lf 828755800930730020) (lf 16712081637) (lf 16712081637)) (lf 126454038847590)) (node (node (lf 10268876933) (lf 1035927976699035702) (lf 10268876933) (lf 10268876933)) (node (lf 15772377291) (lf 1130522262853320712) (lf 15772377291) (lf 15772377291)) (node (lf 2007267) (lf 8191327260602071187536) (lf 2007267) (lf 2007267)) (lf 94568201224236)) (node (node (lf 15369281669) (lf 136347495596090) (lf 15369281669) (lf 15369281669)) (node (lf 103367511405016791359471638) (lf 104462731706376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249018049) (lf 1008923974476496982)) (node (node (lf 12282405043) (lf 9150620994035402981440) (lf 12282405043) (lf 12282405043)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3342667) (lf 963864884029227052))) (node (node (node (lf 1122313) (lf 8265105214304626065460) (lf 1122313) (lf 1122313)) (node (lf 13624713411) (lf 8855446081551400173658) (lf 13624713411) (lf 13624713411)) (node (lf 9224435015574619766954) (lf 12752191536) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116992772475125814)) (node (node (lf 155037179535378) (lf 8855401025763917086774) (lf 155037179535378) (lf 155037179535378)) (node (lf 129756332327052) (lf 134704670638112) (lf 129756332327052) (lf 129756332327052)) (lf 2007221) (lf 1035926880543096884)) (node (node (lf 12416508041) (lf 1117018059967332410) (lf 12416508041) (lf 12416508041)) (node (lf 53332287348809) (lf 765686706665242632) (lf 53332287348809) (lf 53332287348809)) (lf 3277077) (lf 1117018062114979940)) (node (node (lf 9002857884217955877012) (lf 1008926169741606984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140752589668560) (lf 891794094777827348) (lf 140752589668560) (lf 140752589668560)) (lf 3424613) (lf 8412679162496524402732))) (node (node (node (lf 1433759) (lf 9150593965840568942644) (lf 1433759) (lf 1433759)) (node (lf 1630279) (lf 8855473106447699329120) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 118760007991384) (lf 7449960551) (lf 7449960551)) (lf 128651921014856)) (node (node (lf 14966579355) (lf 8634112154473037873206) (lf 14966579355) (lf 14966579355)) (node (lf 16175079633) (lf 1103500669115629636) (lf 16175079633) (lf 16175079633)) (lf 16577781943) (lf 119856968712250)) (node (node (lf 1053937981860438154) (lf 963875879145603136) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 136354476007576) (lf 999900281473581064) (lf 136354476007576) (lf 136354476007576)) (lf 3260715) (lf 819749694074175532)) (node (node (lf 136901614297269) (lf 1117019159478976584) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007331) (lf 108856349163542) (lf 15504007331) (lf 15504007331)) (lf 3457393) (lf 8855464070661142249516))) (node (node (node (lf 5570207763) (lf 1116992771199549494) (lf 5570207763) (lf 5570207763)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657386792661942320) (lf 1071964476205285444) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1117012563415990362)) (node (node (lf 29140078338083) (lf 5637734458) (lf 29140078338083) (lf 29140078338083)) (node (lf 5704933445) (lf 828743704423596040) (lf 5704933445) (lf 5704933445)) (lf 2105595) (lf 117657945423944)) (node (node (lf 8707709974640019669132) (lf 8412697187890150195264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (lf 3440955) (lf 1026915279751823404)) (node (node (lf 9150449853405433594008) (lf 1026943867054456916) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 13208400242012121219142) (lf 12752191520) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479) (lf 98961684119604))))) (node (node (node (node (node (lf 1204357) (lf 864790089333997620) (lf 1204357) (lf 1204357)) (node (lf 12953559221) (lf 1035953265466703956) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 122058139484192) (lf 16577847527) (lf 16577847527)) (lf 3473791)) (node (node (lf 14161191059) (lf 8265006136212335362102) (lf 14161191059) (lf 14161191059)) (node (lf 12101460473106039095364) (lf 1130494775062216712) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175177937) (lf 972891881472720976) (lf 16175177937) (lf 16175177937)) (lf 1117015861950873696)) (node (node (lf 11611185315) (lf 126450682888250) (lf 11611185315) (lf 11611185315)) (node (lf 48933972254741) (lf 74770012094472) (lf 48933972254741) (lf 48933972254741)) (lf 2105533) (lf 128653061865544)) (node (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 123710025195735) (lf 8781623031379431981064) (lf 123710025195735) (lf 123710025195735)) (lf 3408193) (lf 864785691287486508))) (node (node (node (lf 11074084997) (lf 1053941275965325364) (lf 11074084997) (lf 11074084997)) (node (lf 106115691421881) (lf 9150593984532266614870) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925227) (lf 101166210220070) (lf 1925227) (lf 1925227)) (lf 963864887317676076)) (node (node (lf 47832446984211) (lf 981884780365381686) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906513099) (lf 134702523580428) (lf 15906513099) (lf 15906513099)) (lf 2023635) (lf 1035922482496585772)) (node (node (lf 8412526040113556504708) (lf 1008926169741606970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 135804250415303) (lf 972852292208558088) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 1008926173499752538)) (node (node (lf 819754100241744018) (lf 119852807913544) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690018337) (lf 972878683977744396) (lf 53332690018337) (lf 53332690018337)) (lf 3359063) (lf 1080958476085690412))) (node (node (node (lf 1400971) (lf 9150548929844295155764) (lf 1400971) (lf 1400971)) (node (lf 15235342531) (lf 8634112174264247173210) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 936856480001851440) (lf 15906726061) (lf 15906726061)) (lf 131950724382778)) (node (node (lf 981871590588432522) (lf 8855419040162426601526) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893198023) (lf 138001058709546) (lf 13893198023) (lf 13893198023)) (lf 8121147447) (lf 100065759363126)) (node (node (lf 1515657) (lf 1117021358502264890) (lf 1515657) (lf 1515657)) (node (lf 66526426865737) (lf 104462731837448) (lf 66526426865737) (lf 66526426865737)) (lf 3195163) (lf 1117021360649863274)) (node (node (lf 1396180759362289686) (lf 1117012562409111624) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6778806307) (lf 936849887495585812) (lf 6778806307) (lf 6778806307)) (lf 3457383) (lf 8412697176895033917484))) (node (node (node (lf 270349) (lf 8634112153373526245428) (lf 270349) (lf 270349)) (node (lf 127008023044291) (lf 8634112179761805312100) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411994831) (lf 999906881764573252) (lf 131407411994831) (lf 131407411994831)) (lf 123154362794068)) (node (node (lf 2886000675) (lf 9150666024534118629430) (lf 2886000675) (lf 2886000675)) (node (lf 5704933395) (lf 6051162634893771505672) (lf 5704933395) (lf 5704933395)) (lf 25233924214) (lf 131951596798010)) (node (node (lf 26941055131661) (lf 1053947873035190336) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 972881982244192264) (lf 52232909840411) (lf 52232909840411)) (lf 3457325) (lf 8264961094718503436332)) (node (node (lf 16711622839) (lf 1008923970718318676) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542276) (lf 111063023042582) (lf 195719848542276) (lf 195719848542276)) (lf 3539315) (lf 9150666019036560490540)))) (node (node (node (node (lf 1335431) (lf 8265006135112823734324) (lf 1335431) (lf 1335431)) (node (lf 1548469) (lf 1053968763756265556) (lf 1548469) (lf 1548469)) (node (lf 9076870067985174806694) (lf 972885277557686304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10201653306)) (node (node (lf 1220629) (lf 8855301946572114755638) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7674737355146901635140) (lf 974931) (lf 974931)) (lf 1080992562489983082)) (node (node (lf 125905692565667) (lf 117653516222522) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232775721031) (lf 936823494652641288) (lf 52232775721031) (lf 52232775721031)) (lf 7986864223) (lf 119856968712276)) (node (node (lf 7583703085) (lf 9150593972437638709312) (lf 7583703085) (lf 7583703085)) (node (lf 122610245099727) (lf 828743704692031500) (lf 122610245099727) (lf 122610245099727)) (lf 3547567) (lf 8265006130714777223212))) (node (node (node (lf 11074183301) (lf 981883680853753908) (lf 11074183301) (lf 11074183301)) (node (lf 140750441922744) (lf 9150611998930776129622) (lf 140750441922744) (lf 140750441922744)) (node (lf 1630363545428901930) (lf 7969930279830390702118) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1080958477629521964)) (node (node (lf 101165338624136) (lf 1053942375477051446) (lf 101165338624136) (lf 101165338624136)) (node (lf 15906513093) (lf 137999044313114) (lf 15906513093) (lf 15906513093)) (lf 2056371) (lf 864790094702706740)) (node (node (lf 1324114369164140578) (lf 1117012562409111610) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1108004270019068102) (lf 738665108900970504) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293443) (lf 1117012564556841050)) (node (node (lf 1387137825643986964) (lf 136347495596104) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025179345) (lf 936830091722489876) (lf 123710025179345) (lf 123710025179345)) (lf 3211615) (lf 1008900880974118956))) (node (node (node (lf 1417357) (lf 8634058110177997701172) (lf 1417357) (lf 1417357)) (node (lf 1613893) (lf 9150639022727563657306) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 999907975236206640) (lf 1941733) (lf 1941733)) (lf 1053947874981527616)) (node (node (lf 12684796045) (lf 8634085132875273601078) (lf 12684796045) (lf 12684796045)) (node (lf 16040714439) (lf 134704670638128) (lf 16040714439) (lf 16040714439)) (lf 7986798679) (lf 1053942378564239414)) (node (node (lf 1342104577746755618) (lf 981890277923422272) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 136903762043033) (lf 972852292208689160) (lf 136903762043033) (lf 136903762043033)) (lf 3227941) (lf 810742496564248620)) (node (node (lf 1107989974287311026) (lf 1117015860944044104) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7181459491) (lf 7674737328758622568468) (lf 7181459491) (lf 7181459491)) (lf 3457387) (lf 9150566939844758159404))) (node (node (node (lf 401417) (lf 9150639001836842729524) (lf 401417) (lf 401417)) (node (lf 1035945575865442438) (lf 9150639028225121796196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080995317913600174) (lf 999907981276201030) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 136348502523988)) (node (node (lf 12013838499) (lf 981890277923356730) (lf 12013838499) (lf 12013838499)) (node (lf 102157552558725185994768402) (lf 7231754255613330292744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130745) (lf 963875883574804544)) (node (node (lf 1351106279510458380) (lf 8265105220901695832128) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1126021967331868826) (lf 7674728314962298044424) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473717) (lf 8855256905078282829868)) (node (node (lf 136902151184565) (lf 1117010363385823316) (lf 136902151184565) (lf 136902151184565)) (node (lf 15906676963) (lf 1071964470836232214) (lf 15906676963) (lf 15906676963)) (lf 3424633) (lf 8043600170231632674868)))) (node (node (node (node (lf 1597587) (lf 8855301945472603127860) (lf 1597587) (lf 1597587)) (node (lf 105565935550638) (lf 1117021358502264916) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081639) (lf 999907975236206624) (lf 16712081639) (lf 16712081639)) (lf 119856969080922)) (node (node (lf 10268876947) (lf 981884780365283382) (lf 10268876947) (lf 10268876947)) (node (lf 15772278987) (lf 1103496267042521096) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 7969930297422576746566) (lf 679987) (lf 679987)) (lf 94568201011244)) (node (node (lf 15369347237) (lf 126450682986554) (lf 15369347237) (lf 15369347237)) (node (lf 52232641372183) (lf 747672307484590088) (lf 52232641372183) (lf 52232641372183)) (lf 25636487262) (lf 128653061865556)) (node (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708908190) (lf 909804095509102604) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211) (lf 8855301941074556616748))) (node (node (node (lf 1122439) (lf 1053941275965423668) (lf 1122439) (lf 1122439)) (node (lf 6644342851) (lf 8412724223781565628506) (lf 6644342851) (lf 6644342851)) (node (lf 9224444023324234498250) (lf 1071957877793341482) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1116991672963498036)) (node (node (lf 118759605084296) (lf 8412679167994082541622) (lf 118759605084296) (lf 118759605084296)) (node (lf 129756332376260) (lf 16443179040) (lf 129756332376260) (lf 129756332376260)) (lf 9224480056518695862450) (lf 981883685014552628)) (node (node (lf 15503646887) (lf 1117015860944044090) (lf 15503646887) (lf 15503646887)) (node (lf 53332287348821) (lf 7231871349203642138632) (lf 53332287348821) (lf 53332287348821)) (lf 3514795) (lf 1035953268822163556)) (node (node (lf 101716973625493) (lf 1053959967663112264) (lf 101716973625493) (lf 101716973625493)) (node (lf 1153045214564909264) (lf 7453232284685629177876) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3514795) (lf 1080958476085788716))) (node (node (node (lf 1302663) (lf 8486511179185817124916) (lf 1302663) (lf 1302663)) (node (lf 15369543875) (lf 8855464099248444571744) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929895) (lf 108864403341382) (lf 62129856929895) (lf 62129856929895)) (lf 123154362794056)) (node (node (lf 103364428988556) (lf 8634103147273783115830) (lf 103364428988556) (lf 103364428988556)) (node (lf 6510223433) (lf 134704671424600) (lf 6510223433) (lf 6510223433)) (lf 16712130775) (lf 10201137210)) (node (node (lf 129204361715875) (lf 1053947873035092032) (lf 129204361715875) (lf 129204361715875)) (node (lf 1117015867454570648) (lf 891813890416492552) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326247) (lf 8486313016404165951532)) (node (node (lf 106115288719541) (lf 1117018059967332424) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789603) (lf 107756703186966) (lf 15369789603) (lf 15369789603)) (lf 3375473) (lf 8855446056262632734764))) (node (node (node (lf 663601) (lf 1008906378532044854) (lf 663601) (lf 663601)) (node (lf 40136939708425) (lf 9150666053121420951658) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 891820491110137924) (lf 62129856716849) (lf 62129856716849)) (lf 1117010364392734806)) (node (node (lf 15235113123) (lf 1053947873035026490) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 666607513118081032) (lf 14698569923) (lf 14698569923)) (lf 9445854497302812229816) (lf 1080969473886650432)) (node (node (lf 1062952877763674276) (lf 8855401031261475225664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 745557) (lf 7674737322161552801800) (lf 745557) (lf 745557)) (lf 3522871) (lf 94563637608492)) (node (node (lf 16711688377) (lf 1053962166686400596) (lf 16711688377) (lf 16711688377)) (node (lf 9003074083391570215076) (lf 108856349163552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539321) (lf 9150404814656219037748)))) (node (node (node (node (lf 4630683653) (lf 981883680853655604) (lf 4630683653) (lf 4630683653)) (node (lf 105015575691422) (lf 9150566962934502342742) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974501) (lf 101166076002340) (lf 1974501) (lf 1974501)) (lf 136349643497592)) (node (node (lf 12147957909) (lf 1053942375476953142) (lf 12147957909) (lf 12147957909)) (node (lf 129207314800843) (lf 1130525561388253192) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 8781623070961850581072) (lf 2007251) (lf 2007251)) (lf 963864888458526764)) (node (node (lf 99517413499013) (lf 1008923970718318650) (lf 99517413499013) (lf 99517413499013)) (node (lf 122610110882003) (lf 882780298318970888) (lf 122610110882003) (lf 122610110882003)) (lf 17248952545) (lf 1026938372986011734)) (node (node (lf 12148170915) (lf 8855491103254022799424) (lf 12148170915) (lf 12148170915)) (node (lf 6510338137) (lf 101164465389580) (lf 6510338137) (lf 6510338137)) (lf 3162451) (lf 981879282807144492))) (node (node (node (lf 10268778629) (lf 8412679166894570913844) (lf 10268778629) (lf 10268778629)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 9224444022773874507946) (lf 114361557975088) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 105562176487482)) (node (node (lf 10671579283) (lf 9150548930943806783542) (lf 10671579283) (lf 10671579283)) (node (lf 14027448523) (lf 138003608223776) (lf 14027448523) (lf 14027448523)) (lf 2023543) (lf 1080962876816883764)) (node (node (lf 1515687) (lf 1053968763756265530) (lf 1515687) (lf 1515687)) (node (lf 66526963769431) (lf 855777396815904776) (lf 66526963769431) (lf 66526963769431)) (lf 3162391) (lf 1053968766843306086)) (node (node (lf 9002857885867424645268) (lf 1026940568519524424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140752589619408) (lf 1071938082557001748) (lf 140752589619408) (lf 140752589619408)) (lf 3457381) (lf 8486466138791496826924))) (node (node (node (lf 1695903) (lf 8486529193584326639668) (lf 1695903) (lf 1695903)) (node (lf 47833655337027) (lf 9150621011627589025888) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648379043718709350) (lf 122058542874718) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 131950455947336)) (node (node (lf 14966841503) (lf 8855473083357955145782) (lf 14966841503) (lf 14966841503)) (node (lf 131956429430990) (lf 1103503967784779846) (lf 131956429430990) (lf 131956429430990)) (lf 16577650871) (lf 123155503644730)) (node (node (lf 1053936882281627786) (lf 981890277923520576) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (lf 3309867) (lf 819749695013699628)) (node (node (lf 12953526455) (lf 1080992560946430024) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 118753161773078) (lf 15772442819) (lf 15772442819)) (lf 3482023) (lf 9150611975841031946284))) (node (node (node (lf 1812127763) (lf 864791188845625398) (lf 1812127763) (lf 1812127763)) (node (lf 48933703852101) (lf 137997836271624) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723467824) (lf 936857586895552582) (lf 202317723467824) (lf 202317723467824)) (lf 1117012563684425818)) (node (node (lf 55528357404707) (lf 117653516124218) (lf 55528357404707) (lf 55528357404707)) (node (lf 5704933397) (lf 7231790284410349322248) (lf 5704933397) (lf 5704933397)) (lf 2056429) (lf 119856968712264)) (node (node (lf 1062952877763625100) (lf 8486484164185122619456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510338139) (lf 7969930263337716285448) (lf 6510338139) (lf 6510338139)) (lf 3473723) (lf 1035922479140782124)) (node (node (lf 172627285393450) (lf 1035951066443415636) (lf 172627285393450) (lf 172627285393450)) (node (lf 13208400242012121219110) (lf 107764488110112) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359103) (lf 981883680853540916))))))
set_option maxRecDepth 524288 in
private def p23972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x412696c47108de34ae1ec843c88c7118c0314d298ba2096a663c189198d345e1e9843c950b110421e4601832e07fa2fec1ab0bf715ac2c38222860f1224243850c812b0c1c04a45f9831211c22f8c0a91a2e02f22f4c0950a7b14f429640ef81de049a0bcc44702ed05d60bc850b02e9179e10580d28bcb062410d45e1888a14322efc3f504b51756223817a8ba7163411245d1848208fc25b45cf831208722a7c54f0ab517260db81d3805e02920e5c1cb0952074a2e2c4c715090cae195832c89fb2ad427e45bd8be217922dbc5f10b8916a62f885a88aeb17c42ba458f8be216f22b1c5fd0ac514ae2f4852a8a9f17a42a745318bf214c2293c5f90a4d16362c7858c8b03163c2c045718b1e15c22dac5b70b6916562db85948b8f177c2e745c38bbe171a2c9c5df0b2516fe2ef85be8b3f18042cf45b38c0217222d8c6010b85160e2c185d48b5b160c2d945a18b62174a2a8c5b10aa10bbe2e882ee8a5317ec29444998bce12622cfc5e109310dee2d6837a85df168417745318b3e0bba000c531000114be29780008a5b14b4000452b8a560002294c5290001149e293800099a7011c6694ccf808e333a65fc03b197d06f625e81bc887313e421c4161808e05820acc04702b1056e023815a82bb011c0ae4cb7808e32da0afc04702bd0dbe27d836e887b13e421e437189f60dc21b9c4fb06e50db627d836c84d700ec13543f789760fda21dc4f9087510fe27c843e886f13e421b41bb897a06ea0dfc4bd037d06e625e81b889ef12e427b426d807609b2137c03b04dd09a601d82689993090c6644139807204e254fcab5153d2a7655a8a9c95332ad454c4a93956a2a4a543cab5150d29fe55a8a7e94fb2ad453e4d2785661432692c44f0a19348e1ef801a9a4315bc2b3c5df0acd347e10481768abb08342a5c45302ed09c601d8270845f15742a54229845e141c114459d8b0616722d2c2c50571155600085a50aa92a4655a8a90951f2ad45474d1d8476096a014c02900812b5656a8d11956a344229ec5d10a79165e2fd85969a3713ec27c82a380920a8a68cc2a901a9339e27c804702c2003c0238062956b01bc0368ab481e703cc67345e38bfa178c24c4d178a8215222afc5b10abd16462c185909a2b180c2bdc5fd0af515762e8855c8c1317bc2c445a58b6214ba29bc5370b4917be2f885ee8b5716ac2db86088b4717f42d14d13832e06b2688c1471521339e09f8ad48af3088c67385789a1f33c40d54d0d85ba122a685c4cb07021452683c1970355341606d821e959713042734a95833208022ffc6010bfe33e2542c19704022a062bc86010bd6139a27eca9515010726542850109fa07245428acb095e33ce25181d0959704f428084fd0462085c09b8cfe958f020c6834a85950a04f2561c21f03c2086a542c18909f22a1402f8473083211ba552c197158d2a8e5618aa315492b0e0b5816715852b1e0d58ce104012b163008578950b086c0ef821e94f3017c10f413d827a2a1453c4abf99e2139a542c07300de051c5424a7981e629e2551c16515452aee67984e6957332ac2dc4ab187d22a8624c8d050b7115660738aa102a2154c2fd8558955f050c1184aa181ce04b253cc50109fa12bc25181d1039308c410b413d9596051c54540f381e604f45658141039104f609e8a8b00d22a840368a7895172ad40368a8a8a8317a42a041c980de2a3a079c13b030e140427e80f30436087c0e482308a7f17e429f40f381e62b140398ab081e703cc55a806d151604f456540f38bba061c02180f3157e036c06f850109fe05dc0b2807300ee2abc55d82a915712afe09f8ac6955f13ec27c84290f9601cc5578367157d03ce27c80f302c1151e2fd85469a1305ec0bf8047030603b40b04d0781b632b2682c6010bc12b0627c804715812b46021804501a917762ee8ad09a07180c2e5c5fd0b952b060c1815c8257039c09545dd80e62b0229ac5350bb93406260853b0a2532b627d80c7808a031a10cc4c11959085e10c805d042d33fe27c818908e615de02f821a8a7314e42bb4ce199c215e266eccdd0fa114de29b85f499fb339429dc53b0bfd33ee26184e499f3130428a4cd999b215e267bc19719eb13a4679c1ad19e317b42b5c5fd0ad514ce2f785330b12088a29dc53b0bd613a2677c20f0a1933b626782610635078e26c84b90a3a078c27b4ceb898213a2674c0ef0035339e29d858499cb133428a45738c0215ca2b6c56d044a14cc2c44ce38bfe3386300856899bf06540d64cdd86f21ec266dc51d097207dc27b45e58bca126266cc6010bd5335e2998575038d169e30085a699ab17c42b64cd381ee06140ad4cd18956127465c4ccf83060562666c445053a0ada665c51108f217fc30085d68a8717442a140f1880a102c25b40ef81de03c425b432b89b60cac01d82c704d5332601d82c704d1331e1688062998b0b0c16f43318662129c1954cc38766143254aca9506ce2a7a1cac2c1007608ec1354393872a017c1c94cc185820b7a020c037008132fe160826882230494088801a997b08442864cbb895a127c65cc20b0a1932de0798158996b139c1f48cb38bda16ee2fe85ba996312d425381e5195f04dc0e84cad89ce144c2f58cab8c0217fa654c4c709d1329e24881aa994b063423f4ca3833207fa09cc0f3030204e2650c18d02d9) (q (ReplayFast.packedGroup 6 0x1a2e16b85a1006e1a2c7198b7e8d1700dc16b8bb316b10e5e2d08e3f072e38bc16b8bbd04fa2edc34545978b2e154a345cbbd04fa0b5c02d868b05be3062345cbbd04fa09dc16b85a10022000c20c868b177e2a7c60acc930b0632525dfc27d07f600e40378c28977b16847198bbb80762ee60368c14976f13ac2fa85b5075b01b41d64bb588320b7a5d9c5a11c5d2ebe2b581b0872f0e5c01d8b8b80de2ef21cbc2d7072e09dc555845f171301b45d74aab8022000c25d825b1555117e02d82df0b06121c22f8af380de2eea22fc475054a0ac41838af30422117a579c039176a2e24108803917722edc02c800f02b210ec5d98167085218b222fc45f00de2efa22fc03715e60fec02c800f0472117c213842902b601945c54e478b4238ca722c06d1809390e6358c6584ee319271fc2d71c7638fc720c06d1805177e00880030bbd38fe02d82df04ee00440018a9f1c7b01b45ff4e3b807638e60368c009c6f13042884e35853a10da719c349068619ba718c453009e0af2717c0ad06b938b611c82909c57015c00680c69c4b00440018a9f883e096a1cbc05b00ae00dc27d8397153d2fae1e183e68be3040c1f645a18be22fac27a85a1007600dc00880031c4a2d5c2cd8e129c4b00dc008800304f609cc7124e299c262d5a713c2e319d938962cd8b549c4300ec710827b05022f22710c03b006e2c041398afe9c3b108c33a4e1384f60a0463143f38022000c1f9825a993311442864beb97d617c47098e1d007600dc5c2827b1931384e3088beb03f6387463a4beb8be2388401d81fb1c3a0cc45f58e1316260a143294e138caa09e470945fd832a17f25f5cbeb066e0d0c32a4beb8cae0ce433945f197d607ec2f84e238b82362a64fc03b006e2e1c1fd8b788b9f015c01d8c9707f6321c2e78c9e8be317c402d803708460b7c7108b7f183301b460c4e218c3218441a186129c3f1864308833d0c292c4e01d8037170a2c4c1898b7a97d717c401b8e1d16ba17c470e8bea9997132422d8cca97d700ec1988c7518de2fac13e83130ca9387602d805700760e641cb84d705e20cba70dc037163538660068003041e0292243c05b090d385e18382de9c2b0de43344e13807631ba708cce51c1f088c6c6c58d0c15183e1088d8c8be313d42f8460d8c1a341c3074deb8c3a184413086149ae335c40dc45f18022000c211842104b6016c16f803b006e31ac5ac8c6504ee168632983790cad166e210825a8b07016c6f5402380460102167c2cf04d5117e149845f0b42166a2abc2f30497092c25b418f852a0e3a096c07f0be1039e21480e7025a15642ab818f0b06117a706cd5109d5382e10880d501b2020c0634e0985e21244246836f06da02ec14782011b9e10aa703c0bb051e0dc2702c51f1c070b741df4e01806e02c26ffc5ed0b760f9a6fec4df096d37ee1298df9878a0f9a0edc1db1b2137de27c85dd031211b26fac29d057535e622c83c51af210aa0bdc21108a6013c0bd4df38092011c6954df18b1e176a6b9c3c507d217066b985c082fb010c0238451024205f26f7c113037d2e760b58b9c9bdb012402283709bd7120c16f4487890e0b7a6f4c34b1b81379e65585129bc701240238d170086004c00284451bc510fe21e843f088211c26f2c4550a2537462258dd09bc7096c15d4de187d2377e2df856e9bbb17b42734ddb8086011406b4dd984162b426ebc05500a201240228dc707320dc26eaccd51a0d374e2f6856b1a0d3746024804305ba0ae2201c403096d372e1068dca9b9f171c2bf4dcd878a0fa26e5c11302f914e6263853899af335c3024539838e13a429c85f69acb12f46b24dc985be0ae26e3c049008a0bc41b94dc5841603526e1c50b01a933be25e8cee9b83135c27b4dbf8b7a18126dec20904610d3e26b834f0a3a13da6ddc0f501ee12da6dcc23907f609926dbc06900e62b926dac4c90a2536ce01380409b63292c1bb8a128bff17fc2f54daf86ee271a6d6c3ed1b5732cc2734da9806634a26a5cd4b0859369e23d8da58a6a17ca6d1cd511951368601d8330812b007c04a4d9f808e060c0314d9d888a10e2044c089018d366e019801a9b330f6c26e84b69b2f113c1fb4d958646364e166826e9af70b1c6bd4d91833a083c0dd4d8f829a116461d4d8d809e03626c5c3c307d136262d885b895630f0c5584d8786a20eea6c2c09f0375360e08981b89b0314742864d7f85e20dba697c4590a25146625c85191a5d35f6220850c9af7090c1354d7987ce35de2c785cc9aeb14642864d738ae206aa6b8c4b307ed35be14e8d3c9adb17b45654d6b83da06fa6b4c51f0a19359e0ca81c69acb081c2864d63853a0dca6b0c57d19aa344a6afc37d06dd35761e984369ab70a741b64d598a4208c26abc4bb1a493556290850c9aa7093c1f343d587ae0f5400d4d518c1208926a7c18d02dd35360cb82049a9717bc2e64d49878a10c2682c1831a09351e28582b69a8b08ec1344d4387b210da624cb97189a0a0c6224b9784ee09f46244af395e62c8c0328b9695e701b40338af2871f0e3c6a0c2f106d934fe22982ba9a7b0bc41c3836c9a2f110c68b45558aaa04b269dc04f01a9348e1f08d22848f091c12284b69a73083c0dc4d37833a06e269ac445087934ce1e183ea9a6313d41ae4d2f88961432663c0df198d153e07181510a9e) (ReplayFast.packedGroup 6 0xb5c13e865115bb01b45fd465180de0c7a325cddf07d9117e1f88adc876701bc5cb42d785ae056c18f83b3077e0c7c0ad803b17720b5c22f815b063e0ecc55a803b006e0a0c3258c63016e0f8a325c2d702b6381418f82830076192c0368c0a8c970b5c22f815b063e0ecc55a83f1055e1434589820b04220f8c008800304b6192c31281fb068e18c2325c64b068e1084328464b8c96063433646518d2606343284b1380762b7e0368bf6876700ec0378adf16260ecc6274b138076312c1428c4c95bf09ec13e8c530766314254cc3b318310c7e0ad82d7063e123c56f83bf0a46146c54c80370076016402b8ae996c608760f2821c95bf00dc56f8b7f006e01d45934ae788ee340256fc48f006e016402b8279077e148c28d8a9903ca08745b24a998c3e17fe2ff8aca891f00ec01b8b5716b609e45ac431f85ae056c18f803b006e0ecc2478b5716122d6c05b83971bd2187c1a386128d0b1134286448f82b600dc2478b2700e62d3a247c48f007600dc3428a97964200dc01d807316951a1601b8275163e01cc5a4448f87e20abc15882d702b60c7c01b848f0d0a2a5c6618227168d2a5e01b8a8a94fb08240bf4685806e36da327c059006e003c0b181590c9e2b9c0b28ae88ccf131c322cabf19bd123e1f882af05ae056c18f82a5091e330c0a182b105ba1912327c16702d62cb2322c05b00b200dc0088003001e096c10881591a5a345c316863f15d62cbc317c169167918b602c8057043600dc317862d08b22da231fc05900ae086c01b863f0d1e19140a68b3e8c7f00dc0c6863f0c9e053422c8b42891f016402b821b15a90fc600880030976096a18fc03b006e2e145ae8b7b1b422c4c13c827517022dcc0a183bb0a0a141c291851f0c9a19d45a882b1031a05fc313415b85ae00dc1f8815b075e2ca401b807316a1056e1f8803702b62e0403a8b2882b7117c16b83f1091e00dc1d8815b04e60c7c05683ef80ea2c6a1f1c3f3170d07260e48ad4863f00dc18f83f300ea2c7a192c00d000612f4052431f80ee00dc5458a891c3214320adc2d708be0fc401b8b59006e13d40568a9715320ec400680031c3202941ac850d03660e1c192831f096e0fbc01c80371672016c02c8011001e114c222844b05460f8c0ad846f16fa0fe45a08b8301ce2d32247c3f1091e117a31ac5ff09c9123e01b803b16ae02b402c8057001a000c5b180a503b207ac10e43f185ae117c1f8827705022ad401d848f075e0ed46378adf015a3864309850d04a618d2247c03b00da304a1f8c2d708be0fc41d783b100da123a31ac44f0c35123e55a803b0022000c247858304b602b42084583980609ec600448f981609ec60643f1956a00ec008800300da0fc4608848f0822096a247c0ad180d0fc61da83f08823113c5c343f1983609ec60b42d788be0b5c2d0868714fa104419a83f10d06130c27285ed0ad6168c247827706ba0cd4333830b092e06b404f8634891f1684208845f1c5e0b5c2d0868707e21a0c2088335098613942f58cab14fa00e401b8b3507f614421f8c411066a0b5c2d08687007600e40088003091e0d4c12d84db07e2103c22a8d00891f117c53e8411091e016c01b858316aa09cc5da8b588d03016c5da458388221684717845e891f00440018e1504f6016c01d841905be2ecc721441194fa0b5c2d0868700b600e401b8667068e1a1459d848f16e209cc1298b7f08221a02247c2d70b421a1c3338347049e13ac2f685eb0b4632ac185848f0a29104616f85830822327c341468585ae16843438667068e29f413d8bc90022000c12d805b0072107c16f8685185e13ac2f984150a6a1a0c1fd8478979309dc13d805b0072324c6168c15192a0b7a53ec2d70b421a1c22f805b007600dc53e8667068e2f245bc8c910502094c64b8bb10d012f262d0803b006e0d740568e3b16ad29f616b845f14fa1684343805b00b200ec00880030cce096c1a38bc9083e10543428c4d08ee11c464d4bc9807600dc717807116ad29f616b845f0022000c12d805b0b4229f45d8c41f05bd2aae2f6856b19bd29f6343803b18d638bc5558c9688bf117c01d8037160229f40388bce96670ddc30b4a7d806e00ec22f8b0117a629f41d78bd101620a0c5e48b330c2a0ce43094b33870e30a253ec2d708be0b4c02d85a10d0e0b7c20f84190d021a0c53e8aab868e199a53ec5a10d0e130c27285f30b260a1c129866688bf2ccc13b8bb1179a2aac01b8a7d08bd32561fd84190d052f3613d8b8897632ccc13b827d04f632545d88b89006e0ebc5e680b11c6637aa71fc2b101b138ce00880031c2b105412d4c95992a2ec60368bb0992b0e1c5c483af179a30a61588e2b01a12efe03a8af8966700dc3454ae195f20ac4075c06715c103a607580e90b3d2bee2728a9f8b3e17aa1cbc3130c290b5e01b839d072e0b5c345caf90b9300dc0398afa85af17241ce85a1072e00ec01b82d716ae38bc5bc45c9873a391a16bc5a11c660e5c34582d7153e16841ae8037001a17245994a9f85ae16841cb803706ba2d6a16bc2d7072e016c01c8037177e2d6459a82df0b062a7c5af4bbf815a1a2c1cb803702862cca345c5a10d1638bc5dec0fb007200dc0a44b87801a000c67780a48d17016c1cb868b05be160c2d08e33007200dc5c38b3b153f0fec20c8e148b2b13ac14685950be9))) (q (ReplayFast.packedGroup 6 0x9cc5a6400f85ce032c187815b007600dc0078537164200dc58f8037163200dc2e48b05062e2be41da845f08220df4312850d0286033c32783e28c4b00dc1598db68b9309cc01b8b248a6f003c1738e1a801f0b9c065830f007600dc0078a8f151a2bf45ab8b5504e62d640338aed019e03aa007c2e7061e056c01d80370822003c580803b006e14dc0338af08a6f00dc01d8a9306fa016402b80cf01d60ef4291821b16c503ae1da8d26801f056c1be82e70a6e14141de8037001e0acc075400f861e02b406582e702b6003c27a8359001a0df429b8505077a015c15982a701aa34f406345ad806e36dc0338aea8a6f056c06582e7061e104422f800f0a1a0ed401b807509fb01cc5a644f3806e3884581445f86fa016c02b803b006e004400684ad094613ec53f8d1b195a0ccc18b84fd0ce1104601b800d000612f453d80ad01490fce2418470874b019c571400f806e003c1f98af6801f050c18b837d001e033c2e4400f8822142c02c8037001e2d245978aeb04220e940ac862e882300dc32783e315fe0fce0568e1887c7142c10883a58c4e13c41fb862504a618a21b3c0ad1a610b9e173803b00de2b7a192c5f309d50b9e13b80cb1c7a0c3c065827705ce02b457942e7861e0b9c69882dd06cd0b9e0ad830f019609dc13d83e3062e016c17382df1796032c13b827b02b60c3c1f1831706fa18542788ab5064a0e92173c615066a0e741a5861f0c2613ac2f685a306160b9c17280a907df0e142d68544864b0c9419a84f507e614dc30f43e3956a0cd41be805b17c62ab45f68bad09ea02b430f83e305be13ac1da85ed0b460fbc1f9c0ad066a003400180a506b2184c0d984f109b60c2c17084b687df104421243e3815a00e45ed82dd09062fbc1fd86810c390e9627a84250286365a1b3c27b04ee032c0368c0c8197032c187815b06fa00ec1d280ad09ea0d641b384ad09460cca1b3c0cb061e0e94056800d000602940db83f302b60df427a8359061a38bc70c83e308be148c28f836709e60fba315c039006e2ce403a8b1689e70df402d8059006e003c6bf8d6f02c2032423781770c5a18fc5a6806b15d50d9e036815b06ce0c3c1d280cb015a0df427a8e2f06b20c3422f848f84f601bc5fc43a5874a00dc2478ae11605123e1d28065091e0ac45c4448f80de2e321d2c36704f600dc5df436780760e941b38bcf007600dc0388b0086cf00ec01b8a930196093c187833502b60df402d805900ae003400183f3015a0f8c0528e1906ce13cc291851f036e0d642478d3d1afe35bc1b582ab043611bc199817f097e136c26f800f00b2058431584eb0d2619243488d8f0c6118ae2f685f30af6168c2e1862b0c76124c1e4830b0cd518ee1fe865108ba1a3a315c62b0c861a2431d8663829a328a247c0cb061e02b40ad837d007600dc54983e309e60d641b3851f049e0cd4247867b0cfa199426084e70bda17cc2d185c306160b84249833309b619e4328c45b07f914de29b84ea89e300ec25884a50665123e18780cb007600dc54980ad07c613cc24783770cdd123e18780cb007600dc549801100060d9c05683e30a3e096c26084e706ee17ac3368cab082a19a41f8c45b1b690fbe5998612874b00ec01b8a9301960c3c1f783b5074a02b41f143ef81960c3c01b803b15260d9c1d2c03700762e2c5804367815a38bc27983e2819700ec1d282b101962e9401b803b00ca2d5a065c0cb006e177c5de8b3081970fbc1d2801100060a9412d82af006e2a3c1f8830f02b60df424783b508be1434130831701962f9c5ea837106ce105433c448f80b62ec222fc2a5055e0fc41da850d07c6032c1a683710cc60ddc33843ef874a0ac40328b8e874b00dc1d28e4116b10e961d2803704f60fba1d2c037007638e45ab4397898a13a2187c15b006e0e5c22f830f169e01dc5bf430f874a0df46d0803704f20c3c1dc8b290ce50e9601d803706fa36845bb8b79161a0e9418883b90ce5117e247837d1b4200ec22f8bbb050a2fc4188861503f619dc1dc83490ce5117e13e827b18310e5e1cb868704fa117c0378bde88bf056c343839709e2194418b827d04ee117c55a837d1b422cec183867515160eca343c39700761a1c0378bdc8d0f056c1cb84f10ca22ad41be8da100761a1c6248c4d159a2cec15783110a1a122454586748d0f01bc1cb465186fa3684328806f15b9194670f8b35067a0d040fd868689e30e5c01d815b09e22c4c63644f18076056c1be8da1006e09f4328439782b60df46d0803b006e0e5c0ad837d1b4213c43268ae9061e2cd2574c03b006e2c22326c037169e00dc0398b2689e3056c1be803b006e2cec2788b4f16f22c4418b8da1006e2a6c54e83070cea2cb40c8864c89e313c40ad4aa38a3e0eea278c37d1b4200ec01b84f1161a0c441dd805900ae00ec01b852315d21852278c37d1b420c3c1dd84f10cee0d1c3314a8b85a6016c02c8057006e0fc41578143056205fc3138b3d0a1a339c5518a8a967b13c429186770c9a32946d28aca9677141c1dd4b3580b60b7c33984750692387433b4b2d8a460eea594c3a716492c265868b2106220e9c339439796ae2c245ad80b7072d19465f283110ca12c4e1be8da1006e09f45f483170ca302dc30a448f8076123c328827d04f631ca328cc6d063f0a1463542d780da303a0adc15b063e) (q (ReplayFast.packedGroup 6 0x35fa338c45d1b6919be2e9860a8caf000432b466d832a343a15fc2bf05bd19ae26a840e8cd3344c0d6819510f1199627585ed0ad6344c0d6819510f5194e0ef81ca8ca308242cd464f8b9a163c6fc464d80021982151c015002e058403082a28c93060c321c0db043518fe05d8d4c8c77005c00580a48c670dd44b046318972146c286462f899a144a316c2dd0a3e122a008c3c909860042315c2d3077918a667086008c4f2b2c66c86008c4b344c6788aca8c3f14ec302461d88b6340230dc5cb0c33176423c46178992116c2884615942a116c507461388b211744ed460d88b2117452e45f588b2117450845df86fe0e044f245cf867e0d244d245c985ea12da2dac60909cd16b61bb8a368b4312e46ba459d8a3e0ef224dc49b0a19166e25c8d808b2b09841fe406b88b201aa113c22713bd164665583f08b071164680455580660af22a8caab195115162e386070a25150e12c812307ed14ee2f78aca89fb000431944f386860d144eb44f184a636b2247c4c11969121e0008652866f0d0c1a28337137511b654a846b9a2a144a208c45d10d10fce22d821887df061423743e386860d1441543ad899a33f21d2c4c90ca108ce262823286d7083c6c2434f888635720bec20d02f90c7628d8de883b7027c0ed41f983f20d3a18cc43319a506060c08cb6861f1064135430185a2061403142d7859a0c8c6a24171820605c2149c37d0bfd0996003801704b508e623f8da509d508ce19d82e30639089e22d845913b1087626f81d0836b0f7400d406b898201aa0adc521091503ae20482ce8117022c1b580c681d311141ef829b086d032e108851f0d0902c6235806108d9016e22d85130c0a15d42db81c5092a0ffa00fc4c3078637fc2734011953e139a007c50701b1000600080cb006e003c13b8b0500e62c1a007c0370002032c0078b05161601d458782b10749003e13d800f00da2f5c15880651721003e0368bd88003003c0658277000201b4187400f80b602c42798d3100b602c4279800f09ea187a007c05b0162138c1ac805b0002003c03c80cb0c2600441398377061a0e7401b8617070e2dcc1f78410802302c419a805b000213ac2f985930bda15ac2f5800f0c2601e40658039006e0a34119801f0602094c30d84bb089e13040748a8716720b9c1d7801081d332ac074852d0a86104428a401189e203ac1fb400180b602c419a84f3049e000427a861f0b2a01b400880031c2a02c427984f50002093c02d83350196187c6f5861d098613942f98593051a0d742478613054a34f459940eb81f613cc0da860c80d714ec288400180ea01ac065805b016213cc007803704f62b941558039162e13d41ac830d0001016e16b80eb043a0b4c315800f01960b5c075815b00f200dc02d8b23000208e42ef8261162a0074070855480b703ac16b80750439000603c805b00b200dc59182390bbe2c5400e80e1000216442ce8db904ca0a4c59583f9084e11ca10ec21d009600dc0338db71631087601b821d0562089c572421d806e13f4592415b81d60a9416b803702b62c9403b8b1882b703ac15582a505ae00dc033807515e903ae16b80b109e6056c10e80ea844f01cc575421d843a0aa42d6421d843a00dc5418319044e016402b821a86330a9c008805b1a360b9c70b40eb85ae03ac10ec037163a00dc0398b4681d713cc02c805701d6089c10e40eb89e60c6405882d702b603ac1d6848705750eb618c83b5075a143401b85ad0c4a2c621d6c509057503ae01b83ad01d60ece541807315110eb602d803705be0eb40398a89060d0eb601b8a83060d0c6602c805715862b52173c3b50a19056e01b82d70196056c03983e285af032c13b82d700da0b9c158830f80de2fd2173c06d00ca01bc5c942d7819609ec037806d17f102c6007808f1c0202c4065830f04f609f416b82e7193a0efc065827b04fa2a6216bc30f019609dc13e82d701960c3c13e82b100da01945cc42e786fa0c5c6d086148163032c27980b105ce0df418b8da10a8a1852173c0b1001e023c01b85a105cd02c618780cb0766016c0588e2505bd02c618780cb04f609dc13e84f30076324c058833106fa2edc30c8039185e0044001825b03ea079420a85cf0d0502c6065830f04f609f413b8c930022000c0588261062e0c6427285f50b6a096c1d684150d0502c6007808f006e02c430a430f8196193413a8279006e0fcc5b7800f061e154400880030b35154601b808f05cd0c3e3268037001e023c1a3830e87e7003c32683f3019515160fd867687e70c4c13a8079011e00ec01b80b10c2a0cc41be8583070e154458f80a90a8a16441f94551856238ac2a845838c3216841a4861e8aa3023c06843f384ea016c02c8039006e2cdc2a8861d07f60fcc5ba4551806e0fe4132823900ce2db41548aee8a6f129c25a81d489e700dc2798b1b006e01cc5a244f380da0194065827709e62e541588bfe89e701b401d858288bf15440824411862e02a2065c03b08222fdc03780ca882301b40654367811e0362187c0b10c250b9e058861e819700dc01d8a96801f0c3c173800f019600dc1b3868a8197016c00780cb05be0b9c01b8a8f151a2bf45a2806915da033c18340cb85ce032c01d803708222d5c5aa827316b1104606582e709e6003c1b3830e87c700ec01b8b1f164a09cc590415b9692) (ReplayFast.packedGroup 6 0xde43ec4b9d98622e7460e4c9580923252610c4fb1841339e0a58202984301646104cd38f120de43c742c385860e625fdc0c317f530861788dfc974305340ff416b987a2e840b58c20996f036c0634ac781aa03645638ad4992b08f400d4c6f98de240c1a3891298df0d1464a40a980f202a2625c3450db1311e637875a96232c441a48cac8adb15b40d54bd989962f62088c20f022111ce0c48472969b13346b34a9385320ada4fdcb4d188e09dc62549ef93de2a4c4fd4cb381820dba5adce4516b532b64498899068a228a64fc14d0c5104460888a1f193d329e26e8059096d327e04d81ba8d0f1a1c4b54c9d8b6610b257fc23b143d1c7657f871c992b0d2447e4c25988630940b28c3898df20140a6886e98a7137c2e44c4f887a11940ac4c498136006a617c7a1068a1e6a50fc19f0342006a02cc1a3143d015e01c805900ad0d0e3d487d906861ee250fc1a50035279e37d83450e010e061c08a1e8bbf177c4f34c2d8a2a34541014c2987260e6406080d285eb137c17a81a5096d0ba6174838319d9306e1be861e9833013c15c4c17813e06fa60ac4b503992c66235820296272c64459498f9626256c4b58343131d2c4e5898347068a2542609c34711fd27c635b83830d69279e4f3838313e130460608372981f07fc68a8516981b243c1c18910810b021404384b6976f13045db46298c52341a605c197032a21da603cdd31595300604180d480af015c10d81ca97f70be41b7485d90760de442e4bf986fa2df230fc61f1c6d2f765ee871a940328043014bf789822fd6181895e97e31a741a3869a97df1c5c1a387068e1b0d1c3864bed97d20d1c19d879c97d31eac1a0879a97cf252c1a0895c854f0a9c2864be585c2178a5efc3390d692f7638583390e492f6e32581aa97af052c5eb4bd9899228d25ebc28f08612f563f1810310d52f4e09881d097a308ec1364bcf878a10aa5e6c1eb1ab12efe0c68bbe97970ddc3e64bc986ee21420dccb9503712efe22c8da719d5213e1bb884e8b2b115c2ca4bbd8fce040c43846198b7618625ddc3770f192ee60c68af6976f132c26688be93df0b9417489ee976b0b6c0314bb3867e27a2460c8c111512ec626d84b7036b0f6c0da4bad87ba006a393c3770e4d2e9630f8af88c6b130431a4325864a0fa24fac37913e92e661c085fe972f0cfc1a287aa972b042408c801a972707d46ac4b9188960af25c7c45d14252e3652c837914190c962df83248c9f193c5bd48c186ee2302543c4c7150d2e2e2728cb31b992e266f385d6947b11643454a03947a0ddc5014b87831a383a3e2c7c506ee1eba5c2c13b03a12e0e02680d8970311642a2459986f22822148c52b0b320a423d6c37506f21eb25becce519c6092a2a2c54516f70f142164b1b86f22c6a4f9c37913e5289e1bc8a2696eb06545b9c1031ae52db60c68ca516a32d441114b5d86f220da308c3790c2128062dd8df893e70dd44f9402b81a6035401580a48b9f13142e749f793ee28025a8c5350b152d160f8836a968707b41b54b4185e612da59fc45915e52cf6147824f056d2cee22c862e967313244da4b37831a11ea59ac5b10bad2cce22c84cd0a212cc622c818d15e52bc65788da519f52cbe05d80d2965707d405c4b2988b211e2593c25707ed2c8e1a283470e012c866a584e695330ddc1bc88c094ff29fc54c4b1f898e130c4564b1d879211742164b1b86ea269a02dc4cd00b52c66469834311452c5e22c8218962b065426381c496272c4c4b043e387c620ac42e834310750f8e58a83e30692206a58ac821068e20c2589c34912952c46454834711312c3e1bc837712f52c2e39a870b06861c6a4d8c043009201546e4482f96162124308c375105d173e1e4845714f50cf60008610866f26c419b85cf0679289e1ba89f8940b26c419b8aff0e3526c650289b1144d28164f38a05068226a24d8c33b068e26c24dec9a906ee26f2586c3770d652c2e4248830944f273c19c8a2696130654008433d93de0cf44d74b078e5e0ddc38d4b0587ae042c1fb4b038cae0de42434b018792115c2164aff867e0d2437e471d8e020d0438e4afd898e13144414afb831a088a57cc4591c6d2bde707851295eb0e0c71b4af39b4e2b2a578c45b08f12bbe22c842b091a144a576caed13ef0de41ba89f695db28ec5004aeb8be237c46524ae984c20e92572c1030d2313043484ae3831a2a7a348c69115950f7626e83dd096d2b861c1837f144d2b7e65984e495bb136c25b4ac395860ea41cf8acd844a36346724ac39952368c2f583a31956339255ac45d0cf2340c6da48a7914e0dd44544aad889a056a299c53309cd2aae22a848a953f040c2fe495f9b5637e2319c63312bd2a664fd837514092a5e4f9837513f92a4e1718a1e94770ddc1bc8a3a95170b742ce4a8988ba13242884a87832a2bea541ccd5194d29fe1bc8377147d21261bb8379109129ee130834109d217cc2e183fc93cb040c1e189db9bc2092a4ecc1030786130c65a4693879211742ca46918bda15ac0d5849519691a3e6ef81b0891f0f14247468b9c1e18ba344c4dd03a11a1e1bc898e8d0b0de45314683820619b63368ca88d030d1c65445c182060f0c0ca85c107d519f6081824b832a06aa124c249049519ee19d8345144119e61e4845d085519de07d8cb48ceb000431c46738176)))) (q (q (ReplayFast.packedGroup 6 0x1284259832f04ce329c01f8027029135f61c58cb29ad7111471a4adf95be0fb26afc01902b2057c0c280e89a4307c460b4ce3889635a2614c4f91af92de61258ce30c5d118e232846296a3083450f81bc968b081c6b54a37811e183a510c14b03fd02d610880d2804f00bc01380b488f72d4423d431188a60c4250dc20d0226390245ac5050a1608aa454c0dd018d1c464f3828116f1177e1ec83d3084914e627c8e3b0bb913561e18e1c897f02ec1b9828f15690f1e69081aa862312f46cb42c988ae11e2117c45107ed03fe22a8dfe814f08bc05382c901fe105451b40ff814e0c4456585ed0af603fc2538415118224c2188c4db09aa0cda164cacb0bd632ac1c18cf8845f029c26d84151441029e25f80a71bb904b60e3831119c9029e07f84db097e15ec45482c90bbe0664096833b05c614e431a85e3014e0e0c1e283c702bb328c54a8151045e02f2096c0ff0bbe066426d88a9059215ec253837714362a5405d836f025a0df40ae45df89b622a416485df0e220ddc4934727849e0a3c69f471181fe136c254891f06760b8c7408933078a2a1c5a288008bbf136c45482c90e4e12fc74089331c86240a164c7af04220b242ef85fe859315ec2b584a712261c4445a88311a2637ac04780bb06de0dcc1648c28916b12a45a248a98ad603fc33e88a9116a20c2512c663122522d62548b450e2122a607f856b0cfa15ec26d88a9107a0cec42480ff094e230440048a991520cec2bd80ff094a12a425388b511822d1436f48c1952a02ec6af8634916b0ddc4938ca3029605346808a3b08aa3672454c0ff0af6136c1bb8a1b1d022894331891e81ff137420a88cb1cfe2b2c2f684db116a12fc45482e311823a04467895f04a209543b385cb0b76233c1e28dcd10ee178c07f8377029a066c1488d489cff137420a88cb097e22a473f88cf1c86226273fc44709ba39fc4604e81888a39fe26d84a71ac6356c0608e47073139f614e8d349833114c60c416d88ae0f240b64d558416355273dc0b108e20b2c21e4e79867e0d144ae4d9b87a60fda6b0c44702fd324e2228d4282c336ec0b04b7187b23672591c5d11b352c2e0b28558880f35846f54403880e100a4f3c9e716e209ec64949e784e609dc5bf43279616279c59183490e210c861938321096d16be2d786ac9cef0bc46ad4e7589be0cb2739c23d04b5372e3f887670206232a335c3d90cd52ce62658b3899b3002400c825a993b32a466c8ca28ac3010c0238dca82db05b40a68c9d0ac134b6696843a9363113c4d84e718a42359221fc05500a60124023843e9cdf08241154e6d8226305a735cadf1bf139a6108822c9af30af415c824f051e35e21c4c29507120db2733c0470092345a732c2cb0bf1398e1478bce8253362c1ff80fb02520522730c40f0849397e2638abf957e092a72ec49503552a8655083e69cb7040c7114e17805a0362693c3c31c2d142624e85091a4d35462638d5094b328342798a589cab0d1c72a4e59939213cc4d54e578af62a5272ac34913f9394e36081030e7939460cb814d0409393e2238e4d87b210e2590c3c908ae2c82725c1f7045536ae6d58ca286470c8c6644e49841e34da629cc530035391e16882c91a852c96037807300ee2c92722c4fb0a19390e6fd834715bd38ee1688e3a810f020c043836e9c83076469b4e3d85ba0ada230c4611a8530562538c1484df0b0413745798af2328a71dc18908dd38e66dd8158999f36ec6674e37851e0db2719c019002e069c2e84e2f8422111c3184e2b8a360efa163c025014909c6163824304e137fe2218dfe9c4b008c0a44d1f889a347a2a0c5410a560bac0544b9384162e4a6dfca1f003602640dd4d319b7e14522d0c4fb0b411a8e25a84a9065916be35183450d39151e25e8d30870b0e1405e85470b5d388627c84450b35387e22c86191b99387623c8df107cd386e0a586009c3308541144e1787ce16462c885b89c2b170c30342a185420db255cc3f11572362a707c1e1045136b61e285bf0b8e36b41f4461b84121484116442b8c3610aa700c0331929335e4c3843586f2258a0aec4cd19ae339207bc15d02b203dc21b43ef886a0fba6ffc3d3087133de2628cf69bfb02ec6f54df5952a15ec2c3822487f731841fd8c569bd7065c1004de981762a526f3c57b03fd378607d8d8a9b9316442f54db9896612940e84db7832e167a0e2c199038936b65bd80fb1b57052c0bb4d3f809e34fa60bc20f182d2f361038bcc9b4b148c1de454388a6150a6d0c4451be9361e28d8d8683d3136428d81e91b1d3666105822c9b0708346c14d97841a14326c7c35109ed32f62298cbc9aa335442734d85805a00c40684d8180ba017c2374d75887206042074ba7988201a45d34b1b8086012415d49bd963626f2629c05918a50f5e1eb810b0262068c07c4d67896612940e74d5d87ae042c6a5c13101f12f662608bd89627082c06c438f86da0dcc1c780dd00c52c465888b1283a7036406a808303a5351601880a495c3030c04b80d687032b841c08a3e96830bcc126412589be2d02088c1250221011610780d901aa026c0224d31833a3662693c465087105b60a6816c97cf2f9c19d83471299346e1c38d7e9a1f0df428a4d0382ca088a67ec34d19f70e1c1dd4cf182ca1802618c45506fa145a2e4c4db0b910116022801a983b) (q (ReplayFast.packedGroup 6 0xf526dfc0011b7d32560008c9498430004610404580020112088c0010221287e0008a1e976b00045da4059800201625cac0011729367e0008d9e998f000466340638002018a00dc00100353aae20d87049d530a6c56e4ce199c219f2753ccc9081d3a961698ca49d4703ec6e64ea186f2273274fc14b02f53a7671d82e113be0f147064e9b85fa383274ccca30446052c0c6817b0f413a5e263819715761714299808f0176063405a87a29d0f03ec53e4e7186f2240a710c20b0a3137262b785bf1b1536ae1a88e2a93932e4c19344f389e627226bac3d91ae935961058e209a8f02240694d2388a61942581c2d31605340e07d8d2099ef159c2df8ca107d2052c1e084389893065c4af830915752c0e1478d468f3f131c27385ed0bee15ec2c68ca30446052c0c6817b0f3d19d61bb89008cd73a1c66646618bb22cda150c00105ee0a8400d465f8002348a0dcc001037103fe0a580fe8cbb07d4114465b888e143232cc001014631222cac3c90b29195e29183be867b11146b240018cae00040fa833c8caf2c0c57880008cab0df4596464d889639c231cc14d0c9d115e22b8b368c47050c02b40039a06328a000c33d0006079400044fd842205da01bc4c30cad00060018001006e07ec33040378006193401b80010c72107c00086591cbe2b9407d80570c4500de0008639098e00dc27e81950caa19645728abb146e188a32bc457106d195600086390cbe131c20a84e71b92196a326c1f109f9190627384878bda15ac094ca3719bd02962288daa80af084401dc04f08a605fa01cc0ad0c1d00de0f88002801b027c057400380060cf404f803a800700ec04780390c9a000401b800d000613f424380a5016e0cd41bc8657069a195467b8640807700dc057833c8073015c21184210cea00dc26680010cbe196401c862f083604a432d4039807600e422a845b08b2196c335865c9d2b0f0c13083e71b120e92730cd6b0962356a71cc13b1cc12e5e21b843d030a38e23ddcb970f760cec3d74e8d8a160af25cdca55029a24c251cc165173527fe51c837713fd36be4e283771359314e6d789ae84372f9c4bc833912d50146028821a824b04946294e7589f612dc17bc2f905ee006a647cc8f1d0514e629c8ad4885b139c2f685cb106e05942164b2189862c82736c4c3106d392e4f188290c4e242a71ec01d0a9d38be22383e102aa10e26f7c20d1bdd38a63068a609c2b0cec38c408d85f20232180c0470601017e02f82de9b830d1c1a287a09b4f1f7c3f38ab90fc536460ec8d908cdf19bc1f84d4b82aa0f846a54d8d82aa03e267dc29d192514fe22a8d6a815314fc0544ce9898e066455d4c99871a39d2304c2250c122b2a648c7fd068e1fea647c4691a8531ae08381150035313e029821a8fd31fe454a87e897bb15ec102447798b630f423b8c6096ef065c6b94b6f83ce37025b5ca5f1512298a5aec0fb15490ffe26483fe958f08247254a7b83e239b24f3c44b1c790fbe27c8e2e85970b2c1f7446188821182437c1a503a121b62208c4e90cf131453d48618a022b1a42cc50719f51c363868bdc87bb068c1ee484f805e33a2421c3bf0a0a0ada388c0db1b3d0a1614289e704fa09e413a8b6e850b1c44142828304fe2dda142cc8f050a2daa388c7111921209e7148c6a8ca7033415c447f88fe2d7442c447f8ca621bc28d847f06fa213c436882710860d2c20d83bf10ce0b4c66548278ca621bc20d88270ca621bc23f837d109e21b443382611c2a10844304b2f8996088c6c6851495e3148c74448379b4e139a237c2d108dd20560478b2e8ca70a4c23fc653109e11fc28d886f0a4620544368e8d1595194e427886d08fe146c4378523102a2b2c2fb858d0ca611dc11146538a360864437462b826e194a23fc83715e22184315884f10da0eec19a8c9910de33ac2f9853508fe164c4138e9384a601bc1464af1909e21b464c886f0c560eec19a8af1082a219a748c1d302fd32661dd834b10863a44427886d0996175c6558c990a253a46427886d0c5611e464cc45b19313a3e22d84c917113a362f98535032211fa745c1f51d13082c1184c998836219a64bc4bb1931213e545842310de325c41b833b10860e1c4274c97884621bc67585ed0b76107c20c8861104e219c1e183e704a620da388c711192d3a1e12d802d05713a167428a7508ba29da742c45908b629ca659c44f0532095c15d43ff879211741ff438f871e0a7c0318391872232ca70ac3c30c2e38541d2461988b218646fc4e83887a10dc0c284709acb148c6b24b89971211e226ac45b09a91c3674183410e193a0e37d833b0df92b76018825a87a30f4456e4d37832e06ba347c68f1b1507760ee8d369cff116c5794d9b8886366a706c1990bc504a61e186030c0a16ec2db8128873f17fc1cf83a31c19397608185bb0ad639741f44de5878212346f284389c7739f42588d628ba733ac31a85f70746174a6e9cdd319d537566ea85cc9c6b14846cc4a859a462a1249bc91d06f224da532ca1906f229925edc19717b52bfe01d8afe8c7700c431d825a82cf012c0b38b9c9c3b091c1344ddd8146026c0da4d29805a34a26e7ca011665365e22c8b7a994f04c410e4b01829a2c025d6c1e5026a084c0e54547885a373c0ff422f833a151c5d6403f87aa0484117402789b604dc0e884b5095e) (ReplayFast.packedGroup 6 0xb061608e1c8b8b171442a402783ca009a380c37910711bf652e83791421195641c837910b517ee2fd8d06811b030c04645e786f2281a2e2c37910651426697899289e72aac31743a985ba0dfe02b8c191c6200cc73942f385e62ec2195c1f515e105760fa815c817304b419582fb017204b44eb837f15e22f34415820b0a420ea474c80bb01a60b741df80ad0e150ea627d890d179a20ac45181990c36032c24f8d7d043e060c68f850901f635cc4f0437f825a314a17dc12d05f60cae4e78379135d0bee096832b1056256c10b88a313ae02e417d89c709f60b741bf8ad318b6032c75780770bf90dfe16e882b0a3e228c0fe83bd1c0a0df40568b7d0c1e3aba195c4bd017204b410782fb0b8a271a096c3a9017204b44e480b9025a0ea41bf8b9306550eb617888c086570eb41be8ceb0bd632ac279832b137913ce3808d0b0df90cae178832b1a810ea609680b906fe22641d3c3350ca90dfe09680b917261b12096c5e7098e085c05c889712aa13cc096898f12a20eb42748b9906fa0dfc2f6894d129e15ec6f48d7e825b04b44d48b991d7e26941d383a9159919ce04f8958874f0df41d3837f1bea19cc4d3412d9d7e0d14193812d104235b42b5857b0cfa341c65187a101f6052c27ec44d09f904b675f809f025925660f880b2825b07c409644f39356254c2798ebe92ab02e42f388738a3e21cc44c49038ad619f244cc6750759225e05c88fd112a39c2195c35d06620cac1338d7a912b147c341c68310e70cd4701481f842234ea2f3c0b910fe179c362851f1126225c40f8cfd1129207e19d86838c6a19d61be8a8a8bcf32b42e988988b8b13ec6714561829a151229dc0bb01690d860a68d9683db148c6cc40b98172278c48688a3099a275c4d782fb03da271a17dc377135d05762918230817314ec05c82fb1356224c4d6881b159617143488ae50c4a08642ff85ed06c2040403d84590af6057217dc53b017215842f3867503321a0c19d84c1060a0c0c17d8aa1078a2aec1f1881d0f3735bc23f4683898233ac31a85ed0bd60df42bd8573152a328c05d814b06de0b8470683c3078a1e6c341855916291e6e71d847e8ceb02e429d85e70332130433a8377060a2aec40f45e7817214ec45087eb112e179c18286248bcf160c30e8d0108aa31ba2b0c0b90a76226c41186250b8a3a5c04780bb0bcd14ee05c890510e61fec266819515ca2aec51b87748173158405c89d713c6228c48689af099a07b629d858103d914ee305851307e234bc22a89dd19f627820f6c4cd152a328c05d814b06f2273c68d8e3b137627841718d2f078a3834301412d860a2f0205cc56112aa0cd40968b2d064e027c0f68b45028a02e2096c955138215841af84c10a76224c4a581991aa22b2c2ff83a90bda17ac2bd8cab0ae62a54096879b038d14ee2b089550676272c1a289c112b214ec54a80bb16e2240c5654b71841e2dc404f80d28a7714ec2be4b718e1a35bc5fb8bee93970cd41078b110d8a2dc444a4959866a083c4d584f3067617fc38189b306fa0ee404f8d831a7925564e0856112aa25644e588a1098233ac2f686350af60df454a8ca30176052c74e836e939733ac2f685eb0af632ac4e58893152a339405d837d06de12d45a186fa939733ac2f58cab0bda15ec10784bd06f23b0454a8ca319ca160c05d814b06fa35fc1b784b516860d6432a8e3b13953b0627d88990a462c5c2f0889e92b3275430e85831a0227444e9845519f525564e0856112aa22844ac8ebf99d63af66d185f70b1a3aee039822292ab33ac2c18d010c3a17b42f585f708aa15ec2b9858d098225546378ca3044607140c6855898df227c67d889c9383083c2b088fd121631bc4e04eb788b236b2596c33515e22cb40f683870e1937be3018d2e9b070aa406c495592aa33ec4ab4c6f866a0cec63786d711fe2dc604f83871a7a03644e1c2a9077127062c18d010c3a242422a8cfb120d158662985610cea0cd46c181ed0caa0c9a33ac8970cea131c27285ed0af62a544e089a706c20eb24e0c199098e13942f6857b03fe052c2f58cab043211541bb89c507e634bc4e08b71138519d633a88fc9b070cd457883270f3f027c05946558caa17fa3cdc07f0709158675b879f1d7a158410b8c5315963aec2fb809f0b1a2f04182879a8ac30cd46f78d83096a12a40cf8453065e10942b082670cb13af60f8890118a63aee56585f70b1a1e6c1bb86fe9203044c02b479f9202314c27585f7112e16343cf49018226314c27585f70b1a015c44b879f8f360ddc4e2894f0f3e24023cdc9ad12962bec3cd489791260ddc44b446988ce11a40314eb79d6e3ae6690809f03e23ac275bc2170e1a0d6462e8147188601bc5b34ea79d4e350a75acdbb02bd16ce2dc85b316f53ace0cb8b729d3324347578aa4939b040c5ed49038bee16342f6857b120627344a88e9911313abe757882a8a9708442a54e97920a275c4ea895311363a5c4114eb1828a02ba757c1030f51036e06d80d29d5b18ec06c430181f6015a000c001060139d60008e7485ef000417b412580020492427c001109d31ae0008c6a871f00041c7471180021c42542c00115092d460008b50807f000401f41b5800206d25d8c001176137760008ddc804f0004013422f800208ba231c00108c52c8e0008b229c03000470043d58002))) (q (ReplayFast.packedGroup 6 0x220e271835903fa2aaa2aec401195217cc29a8883011a157420f8883111e023465485ed0af631bc34e8663122a245c48783c510cf1174433488f9202220e44185830e31220e20f8713195217b42e5857b098e1bb434e866315ca1ff243fc8bd1172115c3b146ed97160f1451d8e6a8abb1c5438c845716421a740a5855c8b2b1d0458486be88032bf427285ed0b761004440887f1bf6222420a887f11062bf427285f30b86222c2ca841f111d100657e84e50bda16ec2008415025a1bb46fd86f088031bbc57e84e50bd6169c2f985c30dda1bcc375823385c6070e1e4801104c210040e1823297af25944b4859512951576089855c935712f44d54a9995321392490c3c519e91ef63de866312411f6e5eb87da99eb28ec6fc48c1849e2302667c45b166d32be550869a993b1dd422b890a924b1d3422b882890d31f04331892482ef17ac6558e0310d104e60bb817f02723892617c12908fd2fbe35f85950d692e4610b8a9091af236446a88d70b2a22da563c4fb0bc10cf627c833c95830b745c845418a3a2b1a040c0810a8108be25e822e871f0bc41c743499582333a1a1c349068500fe0be803e8b2b133c2ca4111822233c25ebc00312712e0657286a895cf13ac54cc5ed0b9616ec1e28a819bf2295e6e68a3b849e03ec46049f791ae2b943b6412d89c604b24c5c5eb1956381c39d48c18a962f5c69f46658cca11fa3b7c58310c50d266178dc106921eba399c6ed068e1baa390c98b06f2259a046c9010119057626d84b302ba287a046c4150832023201ac04d0069023675c808c8e3b2a04399408d89260234260871d1afe13942f6857b0ede1ccc1bc8de70e411dbe2608d7f09ca17b42fb858d0af61ccc3ee88c1111e1dbc461c18b044523064608ebf133d230627285f70b1a17ac3cf819914ae23e23cfc3c512be0bf42cf471d811a130427385ed0af6138c39983770f3e1f7438e82f10172390c47188c112891e7e181874512be1cea399cde911611c863eb8a6111a2198c49a471d949a231c4968aa10f991b261a3871880a3014c028408d811a124e0ce84dd03b232ba0aec267081d023627180b9011a124c364820702ba07c427183530f3d1b2626089f719e913c67518d208927023438e84e30172379c26086c909ca17dc2c6858315321b242c184c109ca17dc2c685ed0b4615ec2dd8b811476094c278837707ce03ec5f784930616023c10781bd096a230447b8afb0f011b261a086db0d921a7c38f87210332053422c83c50a8d1c76046871d0b061c5c1bc8732811b138c05c808d11862b9c64e84c119eb37742c188af19ea235a6eec4c11702160c51d8cf59a0613c264ecae713ef0d1c4fb4ae7840e05724fbc4c1162e259c3da85b58b6a2bea461c08d09b6138c05c88c31bce33ac2f685f70b76163457386cd13ee2a6654c876c93ef37ec4fb876095cf33ac2fb858d0be6164c2f6857b1702160c51d837704a62fbc68d8cfd0176097454a828715ce23da5f7cebf13012e0667585eb1956130475f850891870d1c5f888c317de1b1c36c814d098e2e02046ceb901192e5604f8eb11a41023610784e306ba0c9c26d80b915a23274178808d033e33d413386591706287a046c4fb041e2b4425e84b707b637740de808d172939e608c8031037d327648988a70f5a131c27285ed0b7615ec64e8aed1bf639c633186d8993b32747384e7384ce33d2738c93106ea24a2293c09f0a4d2a6657d888c94773afc4b349f796622202489c7ad122628ec0a68896922727dc0a6891192220dd448948a79532229a573cae7044538de0c687d49c3b116459b4e158982257a6dfc1f1143e36fa52eca5d10c5232e46583791155381e59d87388a4f07d405743cf898e0de442a8a550cda1544274801d05fe02442f68a870af60f3c1e685270a9a04144988b9b0c01380e59d847e9beb23441bc88b09b7f36fc00a81b89bd3360c50a4cfd870e33f26f3c1eb15e1368e0618d1a8823104423f4d838f6e198c48d4d7f9c2a1c8a365c6cb068a1b1a6aac7f1068a1fb241ec345067620f25e0c20902b92826455833b116d253e4fa885e8f8b1f1445547b18f62245233dc67b129d1ec64558a090cc61ec2261c4c31781112622484bb1aa935a608186289a5333c408c81091971233e4678379115d33f6178833299eb12d41974cf1841e34e40df80a3143d32e61078659143e06ea656c78911d6198c4b34c6f89c6107c0964bc1898a131c45c4bb3822e015a5d8c8ad06f223323eeca6d11b21f74550893a9733046c690439981ba0e625bec7911326198c4794b719bce180a334c08f0cd12d162608512965b360410f4b1586fa0b4c1dc42b1856221844fe49e986820d1c4f44aab842e3172550c14d193929760ca84c7146e33d252bcebb1b45294e505837914ad230e1a387128f8b0ddc46147ad8f5a1f12217c14d1ca2381c21749fd8a4632e24fac45d1a01273e17b836c9397046c72049c983be2bc24e0c11d0216006a4dec37d1c6d26ae1078d6885eb12ec27c83d305e908560f08215039526a673c896f067625824d3cceb0bee16342f6857b1ba633c411149a586ea27d2398c731068a1c4a42bc85706f220d24aac98906f225922f3c5e714a50e46178839081ef03dc21d494f976627f2493c2b71a520ae244cc9b3067626aa44bc37706f2249a3d0c3470d61) (q (ReplayFast.packedGroup 6 0x2a843cf874e829f1ff41bc88008043131c5c58e6b0042139c2f685cb078a15ec2b58cdf02022a1c433814f05d60bb42f441c380fe10d45cc84350a12131c5f384e50bda15ec0e1841f0c1e22aa0e1c4c709ca17ac2d385f30b8617b42b5808f19be202c40381c3082a204a284c95d098e107c5f384e50be6170c20a8bd6886b10d4263852d0aa22f9c27285ed0bd616ec65589250a11154629684c717ce13942f685eb0b7632ac2a88509825a37ec28489948aa301fc296855117ce183c2e78419098e13942f585a70be6170c0968e43038626422a8c08f013e131c27385ed0ad6154466f85cf10220b8c1e284010bc51546263856b0b96337c408880b06761bb2296c07f098e1544296820f01a602ec3078be709ca23ac44185ed03322f72296c07f17ce131c2a8860f09ca17b42b5852c8aa3131c047809f0c8a202221ac9a9086a15444b0896f098e13944a885eb0b4e17cc2e181c3082a26222a8c43500fe0de44d484c709ca17b42a8857b0dea2e6440446f58c1e220c30088ea8d532e6403f4435886a131c4d484e50bda25844b7898705c60f1470688f0886b131c4d4807f0dea1aa421a46f599ae1b3e26384e50bda172c2b586ed06f214b22a8c08f013e1544362c37910111aa627285ed0b7613c203fc07f0d9e01fc26386f50ce3139c2fb858d044601cc6a8445788fe023c322407f80fe115c36383470d89190622e821888af115c263807f09ce17b42bd8641068e2fc433186d68c8339c434e45cf90161e2c5ba89708a7b131c27385ed0ad6337c72f81950129115e480807f08ae1e843594095803a139c2f683c512be04042f1807d046a14f404a43458d660d1435c455d89ce17b42e583c512be28ec65a4457898e1902200c1950b9d0eb63de8780870b099c186c35d065d045e7188c95183101fe03f86cf00fe045c046830d19d617ac65585830ce2237a186c117124a045c046807f070a0c340bb84eb0be614d436383790ece234422b88cc870b107c03f830d022e023427585ed0d9a172c36383790ece233443b814d08ba2dea186c901022f01fc08b830d0d860e142c187f4870b13ac2f985350da20e144d38694870b38743ae430d883e01fc08b84eb0bda16ec2ae823285df13ac2f685bb119608cc6e6813986f2372a08bc4e303fa0844177811708a2105409c42ef80fe2b9c3664177910e0de4440407f90fe0bbc1d684c709ca17dc2c685eb195605dc20086a9011a1c5c45c807f15f60fc43f0407f873a131c27285eb0ae632ac2f6857b061a25140cc8a9519ca071c03f837707091c5e26384e50bee163438b874506f238dc11146a988021aa2460c91906f224ca200c901080122e650a83f1141d1006177840090ff0bbc37a43ad883e05dc177887f1172023446083ad124b083c25e88d799c6235610b8ad4875b1ce426384e50bee16342f6857b0b76235426384e50bda15ec1bc8aed075a24ca46ac7b5141e24640018d8a918322e404682ef1332259c20f84c709ca17b42dd899307862fac74d88f6917321fc354c4c705de13942fb858d0bda15ec2b5847f032a06ac37a86a900061b9243fc9010422131c17784e50bda15ac271847f049603ec20c887e85df3afc1774411882218ba455c5830f2f1e5c33188f891271e244b48965160223aa177c2ef0b061bda447c41512c90bbe20f82ee910723ac0a687888b9f06643fc42ef8b9e131c17784e50bda15ec75f8b7c8e83147c22582dd09e50bbe17784c709ca17b42dd8dfb0259173e48085cf195217ac65582111106138c0fe84190e81220e7038a5c90cf32a42f584c710cd21fe0fe82d890cf06543cf42ef85de02344338ca90bda15ec4fa87b30cc6245a434c57b1959219e177808d0b9e27d4503455f918237e2177c17705de1c4c26384e50bda172c2bd856b0b760c346fc8dcd029e1d3c33187fc829f19f40a7452d92c61e2433e880885df131c27285ed0ad6173c433414f80420f1466f8101150e08d403e852f0a5a157c177836306ca352454a814e90cf04a4419474185b203ec72f894e8b9f131c54c42d9889a04e20bbc2d90e820234261817709ca17ac655873f083e173a3decafb12891d060bb82d9011a1c5c383873f0e72094c00f45cf87e21d1216cc1770d9e05dc2e78741098e13942f986f50a6a107c38387450d520b64652474182ee173c23f8b810e71173e0bb86cf02ee100627585ed0ad630ba0bbc40102ee220c04684c309ca17cc29a85cf111e107c3a084c309ca17cc29a887f0f7a237c5df876a8f7b0f2443345cf9106023426184e50bd6169c2f985c30bda16ec0bb84e306b2173c09686c71bf622dc46a82e319da0df455188ca8b9f130c09688d71c86173a3a0c89d0ebe115c45045cf9126229445685cf116115760968dfb0d9908ce3f688ab15ca1d820bbc401195217b42bd855d046605dc04688b90f7a1d042c188688e8332a42f585a70be6170c0e185830e81070e17184c703851ef665485f30a6a32bc64e89068b2b138c212417788021ef420a82330aba22e44928595195205dc65485f30b862fba2cacca90bda15ac66f82ff0b061652492cca90be614d42f6856b0e0a0f244928a8705fe337a45ccbb30f7b08cc2ae8ca9098e04b4721898a8467107c4478883011a157465485eb0b4e17cc2e185ed0af6131c6378e430e6e08cc3de488f9202) (ReplayFast.packedGroup 6 0xde439a41c583122cb20becb4904e62d2a0a8c4591711048e413812318ca2d6209cc13916b209e45ab413984fa0c7a094c14d0f71048e709827316a904860308a78820329841bc8a14812b1de41bb877680ff16ec2e58df9167a2f3a01fc4c108b210b2010c679137a2a22008c05702f638c460c80ed1c022fec151400380fe00845cc80030022008420f88e30982223401f85b50ed900fe0088003115e183c44f808f068e1992010c0110006008403f803f115e025445d89250676238c30e808d11b900fe008800308fe2b2c4fb85ed0c1e15ac0478d1310f5008600188cf0023004420a80030042086422c845d11bd008620f801180fe004401f8021012b0d3433940218006004401f84bd041e008445b87c51412131427d84e519c617ac46c8cab1a5d0086010803f8022000c01f87f3012a2b2c2f6857b0f8a346c6fe8878812b00fc00187f3111222dc26284e70bda15ac50480950ed2269c43c40958cd2183a01fc003007e08cc09682531c2900fe260855c804301fc01083c51a0632d2008c03f00fe2e6400184e31622000c01f807f012a13ac2f6857b0ad604041bc87f110ee302c68982ff082a004446641018ec21fb443a80a1832e2e8204ac8a7083e084402789b11966015c091810f15c2006a01fc095000602844658bf7078a01fc690803f0ced028603f8003012a232c1e28d030649025600180950142232c6aa823302721a42050c09500060bba04ac003012a232c6aa803b84221a4407d803a812b13ac2f685cb0b76232c1e28cf50649020607d8690807f023458f4021811a130a001c07f01022e64040803f004211fc04a83e50006131c27385f70b1a107c1d640958042020420a841f13320fcc4cf4003898e139c2f6856b049617dc2c6857b00060252040c081098e139c2f6857b004201fc04f820f01a602ec54a8939098e139c2f6857b010201fc04f820f01a602ec54a85bb004202346908de1127d02663ea83790f69020604c803f004211fc72f84c709ce17dc2c685ed0af61f6c26384e70bda15ec2f58573032a2aec72f801d15ca04043c08ca3038a071c0a885590ab60f0c0408db6813300844c980a1004201fc263809912ce027c10788f701b2034c05d8377130215444ba833b09ca395c2f640a180421c8204cc021007e1e54572847e812b131c27385ed0af6397c0ca8abb003a153c651403f8042131c03f8a7b08ae183a010c07f01422e64010812100fe0d3401f8099098e025427385eb195617b42bd856b025221642a88d1b01b202ec0478a9519be2cec4014129898e139c2f58cab02522cec1bb84c709ce17dc2c688c30f9904a626384e70bd632ac59d84c709ce17dc2c688c30f6d048626384e70bd632ac04c803f1676131c27385ed0af6360c1bc89350cc61f5a050c4c709ce17ac6558b3b007e026405084c7025a390c1a387dc8143026401f84c709ce17ac6558b3b0e3900fe050821100fe00fc26384e70bda15ac094804f0042028425d84530422026409084fb05e2371c659817d1b46183c20884db109e05fa0bec21109f6325c27185248243131c27385ed0ad604a42f58cab086a2cec5e440a1813201fc53d84c709ce17b42b581290aba17ac6558b3b10c5026620f8121041e01fc04f80210b5a026426384e70bda15ec05082eb06f205f2175c4c709ce17ac2f685bb1b9a03ec0de81930f3d048603f8021013216b426384e70bda15ec0508379024205f649886630fa104862638bf505d5028603f80210b5a025404c84c709ce17b42bd8ac30a590266010807f098e139c2f6856b0b5a04a42ae8a7b0b89025604c86a90129026604a802100fe027c04c834d12b1026603f8095098e139c2f685bb09e2335a01fc17d0242028404c803f04ae36fa090c12108a606f420084b3164d1006090817d037a2d442598542812b18cc2e1802100fe02541a684c709ce14f426384e70bda15ec3cb40958b8618cc2008095098e139c2f685cb0c8a0de43c7898d11e2105458089888c8b131c27385ed0b9610544494095898e025427385eb0f3e335a319c04f0422035405d80d9011e131c27385ed0af6100455d87e8812b20240ca84c709ce17b42b5880912c6258455d824b012a1b3a2f4c3c514ae257a2e1c41f0b85173e58786328b87170c01084c700fe16b427384010bda17ac66b879f10d1170e20f802100fe131c2d684e70bda335c2e584e3131e1bb22d6c34d1c0915461a68d3d070e270a29ec5eb195617cc29a845916662c5423c452d944a1eba010c07f004214b419a8672879f2a5c4f985ac8043131c27385eb195614b401083cf067d14262848347068220b2284c81d0676206a1e7c3350a120cec7028b3b1089070e47e8341121d008626381c309ce17b42b58cdf0a5a008409483050a7a0f3c5f4453d93da0d044d6452d9d7e070a208c4c709ce17ac6558e0308210f3e26385b486071d3c1bc87528043107c01083cf060620fc19d88328607131c4af83030a1320b41a0881a886b2cec41c433f907a20b419f8830879f14f4176c9e91131008601083cf05da131c27385eb19561d043b743cf8042131c27385ed0b961bb40968e430e9e2a843fe4021898e139c2f6856b00420f3c09485830fb90f3e43982ed85d6171417584c709ce17b42bd856b02520f3c3d842eb8042131c27385ed0b9617ac376814f0332))))) (q (q (q (ReplayFast.packedGroup 6 0x385c16741bb800a07cc00681f1064e0d7454e8525042e0bec6778b6700ca2eac15982b5080904666bd826b00321562002c20f0009010e08c80430aa1046663b8b6104fa31ea059c2ef0035027e386857280870a0c13a8b62804b24f40a687de802f0afc15d4005801a005c25e88d7000a005c012809f06a202ca012c00d042e00940214005800a0464058800d0006085c2da4119802e13e408c84450c61046611d8005023206ec27084f9097a17441248632823304640ddcde31a51046611d8d39023206ec04d801309f2046c186423b800a12cc21f8d29001608ec00284b3087e34a4005801704820fbc1674241800a12cc21f8d2905460014212423b82260b3a021cb5300da2ff2002cb9508360014006821706b21c3462e4005800a06ec04d8d390232042420a8017063a00340a2823b0026010a11dc21715220c32002c0170482001411d800d002e0c7420a82fb096a085c26d80130016099c2ad853d01d2000c199837d075e1b4c3a387490e7a0fd46e7423b882a136c00b8409000a33f411d4241813e0d34059423b8016004c18e81a1095e12d426d832f06660ec41c68cef018e370c15a82ad0bc100160cf8d29000a010e0218044802f1aa400b8241001a085c25e84230832107c17d80e900060b64127823d047608fc5c68ad5060e0e0413d83db040e2fac2dc8cab14fe0de41b6837d16d50e060a28c1700510b6600b844b00320b64006824101d2057c001841f08460bec20c8217097a2e341c083db04a62b6c1838a9314fd0f6e5c78a16870331f461d8253025109ee6418c8904f62da216cc419022629ec16c435787860ff46c483e8802f09040748017001a085c630824d811a0de4714860d0a5904a650b8129123902362fa8614802f1054006824101d2000c10b841b05f6005c1ab823b04ce34fc19b83531abe2e342148c7b04a6285a00bc00d048203a4001841b082a0bec2928217097a093411e823f15aa33bc65e82af1abe299400b833706a610a464382d514c5005e20d800b002e004c278808d0276305a126c41b07b6002c0098019086a2d0412682f7070110d620d800b002e004c14c8435070208cc0a084f08483003410b824106ae2b545688d29047618cc33b844b19de121415b4677801a000c12282170162099c20d86768d532b4469446778cee0e02240c11b1b350d5e02482431a510906006821715aa0904225848119dd090635483570482106c0584241884218cc73c825b0032090448086648c67111458d8d3f07bf34a41b5c3df05df357c1774357801a085c3548ad5097a14942e18cef016236041ab82b506d6027c06c436b8d522b4469480d5002e08fc063808d0ced0d5e1ab836b013e12d42598ddb049a34a21abcad11a520f6c5a083570c651aa63548423009234a4006829b00060a6453f46a9809234a414d8299002e02c46c086cf0836003410b85250d5233ba367c0c7055a370a354c4af1522051469c467786da0e661b982d1073115661ef85588ce7051414243939cb2395452c438186a60cdc1c98381191519a60018e850c5e2382332c4451a6a0c7c21b46459b36110c64a8b968c67281462e45e1849a06d421245c98a3613da214cc85187210a464645c389f217822dace8518c115ce6438b6704f632022aecd950779156e2548e728a7b05040ae4405880a2d9a167ca1f1abe14f2135c26b059e35ec03080f68ab3110443684368aa32d9c13b8c808a7b12cc1778a1e8a5b116c52d442d8b1e12541f4432587be0bba0acc15906490e161bc871a837f0e4c0df41cd82760732177c29b1a69081e1bc8a5e83d729141bb8a0c837f0e0463a41759716362c39f416197961eda012cdb3008200940df400d83d6003208fc17502fe111c0b0400d801a047c0a28c16823f3764694800b008200360f58af1001a12bc5a182ef02230d74216410d99e2043408f8cb8801b37640f5800d0222081c08d82a2811b136c1c2400d8c9a081c0f5800d0376028c04d8dd9011a0bbc186c4bd084a0bcc694400d83d6003425484b51bb207ac0468d2905de0c341338424881b10340a4452781be087a237c46f09e3136c0da840e885b0c9c54e4405990e0a0463d4321880a0c82208c329077108ce11983f5882209dc1408c7e846731e45b0827b18ed08c62e482f3003507be140827b1889071e5f886ac811b0bbc0f58af1011a0d4c0e3809f014601020e3c1eb011a081c118800f0166008a046c08d038e149c1aa81ef15e1071e046852706b10236177842d179a07ac578808d07ea095c4d88cf0811b13c40f58af1140a081c2168e79179a10941198dd91a52347411f8241047a071c089808d0803090400b80191abe1002175c8c906ee22ca0e3caf109e20bac222808d811a071a175ca9d1a7212a405c8af109e212f4114805705d62e5c29e808d0a5a1d2416a87348a7b2d3c628827b189914b60378b7e885b10b40f5844f040e046c6b844f1813e2caa216cbcd03d610942168505046613c415b8cc9050a02e2278c42503d608cc291833705d63172261c8b308af0de4469443580be005c14c82a9018e0352216c1eb040e08c2208cb6304e62d92119c1370465089e30982268803325469a43ad8a4230a2192ce7b08710c7e0c2815885df081c0f7851d04610bae09082de8547113c12b8d70811b138c04684248467067434441c78e36) (q (ReplayFast.packedGroup 6 0xb0662586de857f344c40a8dea856b37941f442b398ba051c20242ad88fe2b9404c427d8a42082413e42a39a02072431a4233833e35ac2c0845504650a862638670853301cc29941738c5e072467240c5818a0ddc2f58cab09e61fb2062c5eb195613cc3f7402d9ba20b7428f8445053a09f466682b9005a05cc2458e3b150a03142314283850613cc3af428385320d04141429989e61d8a141c4f30eca1dac174876280ff115403f427d853a2b1c24f849d04f70db41b98d6b01ba118a135c2dd155a119430d8527151509260cb879e848f2b2c2f985350f06116459f807708f1090e410825310610906563849f093a35ac6ad8455183508fe56585ed0af6086465184550296367211ec83907e620d2119c60b0c5d08c622a8e4e845f20245728788843b052c313420d87862ba2077c00501dd07ce6f682a083df115410c41dd9bbe17c20edc4e307c62b941a141d985da2fb457285088387070c19d8c12839b32544e741b980c215da0cec19d08fd0686118801b096a099c199419d962e20e20becbc9107105d650889ed04c226b20b6c5231c8904ee17b822e82230f5473a410987b23a9a064c5b31b99014602888bf099e2382028c4d109a628d2002c05109260012028c05103e6083c002819d09b22e140ee40a393f607bc0be409b976a0ae2028c00503b206841078111001a001450d81d91b22272c72080a3013603ec084805102da112c09d8ad11a5229fc17b829906e60db460880c905860ae209dc44b041e39040ce81d9135604ec679416d9d0a05b44a487e714e229dc5ec856082db05b43cc8997133a23ec4d08d8b029a35dc6cb416d9d0a05b40ba8ab914e62f642a241759d0a05b40ba8da71572053453941758f0a05d46f88b3682db24f453587df14de06340b641a1843a39220bac9431b1624f209fc25907ed04c61308356823704c409a8158804b009453741119202044408d82328223083420c813f041a00140ba811109be112c0ce800d0a3e0b7469c89ab091633fc0e64111800a05d426f820d0896067409f84e3097a076c6c8820f013634e456881b9022233bc24481a08223051408841a18aae249a0bac20d09c605d419a8e05066d05d610684e31d720d647028eb9034200140ce813f1b22083c69c80a315a204240ce8d3901f6130427285eb195617b42e581750bce0f3c17b8021047905d626084e50bda16ec0ba423d9456342c52a421d82760872028c051016508760ce821c8477118c21c40b38cbe02ca028c0511ace10fa106c005033a04fc1068594834304fc0d04233800a067409f8d38841b04dc34441f188d236720e3c2d11d0506f61698ccc83670b4c03f41a1841e2b441ef419f952a0294651413f83b2001208cc3791261044e49a8379123500d6478837911d500c64d289fe8027289c50140058026107c0028031001a085c009844b1a2226aa018c00d000a07cc018800303e21cd4006800503e607c40188003070900c60188113009e00d2018c00503e607c41938030814b052c05d8e3a8063004c20c844109f20464107800d000a07cc17d8217002607c425e835d028e0c1c2b94013800a07cc0068013023600c4001813f14ee239c4a484151d0a18bc301857b0cc6083c05287e6827f0034009811b000a07cc018813f03e2015c00181a1033e0fc4305858d0446063435641a18006268444881c708b21334235419f800619a45c387e2827f10540094031800a07cc0f880310e92003400284c109ce17dc2c6803103e21bdc07ccebb0c1100c6006800503e600c4009811b028e07c437c821700ae1ab40c68b6d00e22d1a018c03100261054260811b09ce17dc2c685eb195617b42bd8afb00ae03e407f821881f30fc43bf8ca30ed500c6009811b090212f4018820f037a12d4254819f0342015c1e984f904b21912018c00d000a004c20a84c10236139c2f58cab0bda15ec09f848107a606cc018809b041a03e40a583f111ea328c445420d9cce095c00d41c986fa115473041c78006268444887990cc623ea0ddcb870c5d057636e80f186ee1b6204fc7d706f21eda009c00503e610940028147002500d61068d608027240401a81bb041e00140f881f3001a050c09f8013037a0bec10b820f01e238fc25984a9096a083c6ed8b8315fe103c6c0809f06b233f46a3409f865e027a078c20f1bb608ea009c4bd0366028c04d8add002608fc11e81c905e6100420183590e1a000c10b8d5f085230943f24035920200d2034c3d90266363201ac1bb01e200340348003000a07c40f98143027e0bec01a82d3048100d610781bd05f6085c6ed8233081200d450f815d04860d6442140f1800a0034034800303e606ec0f880f105a6090405c40f1836612f410b82fb152208cc205824701e20d6413482cd077103c613580f080d301a40028143041e06f46ed8035059d01a613d8005036600340f982fb09f2083c0dd81f1097a085c03483590086102c1604069842e01a4124804280d313e41ec84db096e085c169840906420ca41dd85051a8601a4356874916da1be2034c0690d921ccc5b681c684f700140d981bb001a07cc0f884bd05f609ec1ac828508123324649427b842e08cc27c83d909b612dc135c321082109261da85c280d3310c0348bab05520aac20242418e8e1d2439e86190e7a094c38d41bb800a051c0dd423b841e) (ReplayFast.packedGroup 6 0x1342aa4007800e00541f2802b025a1ccc1a382a10d8d00ae01580150006378c01e804f04220014003833507ca029c30780d5011e025c09683470682010c6b78e0b01ba1a8c1988d1d1a7e0a6c6bd8c6b00d2006a021c509114a33a40e1403d8056001c19a803d0a0e0a4c1dd403d80560054002800707ca00f4001833509c610942ef84c103b2139c6b782930bda010c2bd8c931b3a0aa40a580d50176080c04a8ae51921010e2048330807b00ac003833505260ee201cc1550a95001e01c8007009e188c5d34039800e013c108800500560054001844509f2138c1f2860f01aa020c01c81fd1a8a38c46d08cb715a60b9a01cc04f0422111427c8039047e00f41738aa700ca2a32003c01509c6001402181fd000e2aaa01ec44505720af475480d8800f005400284e3000600ac02183591ade0584003801509c6000c015804307ca04b40568359000a130427485f30a6a164c6b7816109b607f422282d308f211546ba825d05160a1c01e8253081a03ec34886b2800f0054001836b0056138c1ac8d6f088a0f9405782bd014618ec12d850701a2001c45483bc815f0054001836b09c60f9409681fd009a008c12d812301d60a12056c3e50849028e75682bc808700ac00a800307ca010c14e8de306d6027416d824107b2324c00f838b08d1027614e84450cd5010e1f2812d002a000c12084eb0be614d42c9800502c2028c169823908f2115402184db088a35d412e806f0515010e0518015000600141f2812d0482058427585f30a6a0b4c23c845501d2324c152809d197e085c62e81470085028e04e83e5025a0054001802b04820f6422283bf0772141c72380a701460e3405680e91b3a096c6cf82b2815b1114055cdf308d1028e015809d077e141c0538241002a000c22283b91c8e00140b084eb0be614d41cd80dd01a6025c1b58269002a000c222802b1be60fe41f2812d06d602cc12d8133108619cc06382ac813b0054001802b04820f94096800502c213ac2f985350b2617b42bd83d9069a028c169847908aa324c6ce82a90296027401e80ab051a034412980bb015d02760c0814b000a058411c84eb0bda17cc2c9857b07ca027405680d101763a4c057c203181a17fa04ec005015e052404e80ed024d028e015834d07ca04b400a8003048213ac2f9853507f211141588507077a0dac7238269073603740518d8504b5028e00a8003088a028c15b42b187f20ac4053801507ca000c1b5825a856300ac1a683e5025a00540018445056e3324051c0a3028e05140a082ad802a13040018427050a11541658479106e0ab46118c2b161630d2156c21704e6315a142c015042e11da051cb25014509061f2859482c30584572817c838f071c21b402b800a00aa0edc29b003500ae0ed80150056138c001824103fa13e41ae8ad70a4a32f2015c23d03b600ac14241db855a076c120c211002a138c00182b10582149412042b189c60ac2160c4e7114e121c41741db83b60ab2158c4c716210ab600a800309f2138c29282ad009e32f41588039154e019411f8a8c85632b5c554814700ca2a6a156c23d050b00541518002847f02ac307423d8f5a2b94417410d888a2c6c69f829b02190056002801483e72fec0f9422d809e148c43083108367013c2228a7d0416074a0a8c4591a5e05440d98602833b11140308297033a03da0fac20b01b2371404b8cb6833b111414b82c5056d060e15782b0818f051c142812c802b00540278dc5018e34140bd40c7802a013c229820b14fa08a40fa81d2810f112c2908cd0802b00540c180c7055a2c5c04386548243128c24d40c7883214842258183002a082c2718b931ab2076c1ae822d024211cc0ad813d028e0c1c54d806d1579029e04e8b82810f2b9404f402b89c616bc5728344802b37640c1819d088a0054090802b0962127425283d9069217e421d829d010d00ae0c48121014e007e222829d1ad6022c2348e82802b36646ec80150cba060c0ce83d9010e12c414e8d631822030c063804d0cbd005600f818304161974053829d1ad639f43328001002a0374015401f8cba007a044cae5067d007e0c1819d0112007c04580a7859e053c11f88a681170a740608370811312c41ec8d5b010f0b3c11e401f9b32031c2818dd90306067427c820b059a007c069802b002a021c042866503060674053401f803e0b0411f86ca803f02ec22284eb0bda15ec0448297056e34d421b824f029611a40458ae51a9a007c3bf408b803e215a044c44509f2018c647829d0116022425b80a785a208f430880a685a30a74167cae50f5908f6424823c859b11141548d350cca10dc0ab82c508d211c2063c00f1b8a020c6a28da1018d06760c1819c848f1dec1bc8776833b082c1d684e31726076c1ae8ad7159e051c0378a9a8307087c0ce409b809e371406e84531bb20da40bd81ed0306026a10fc04f08a6082c5e081d314f906761d382cd0416087c0ce84eb0bda15ac2bd8e5d057e091c3c0419d843e0f9416684c108fe0674721812c843f087c27585ed1cba15ec2b58523088a3344167818903d90b3e29184451976082c6ad82bf0129087e26084e50be614d414982ce8313037c10f818303123672167c523088a32ec66882cd041636946ad82d305b605f423c845503da367421b87111a310b3654582dd089637640ad8cc703d9))) (q (ReplayFast.packedGroup 6 0x36c098c58f1bf6277206dca730b9a3a145e740a182ae068c291820b0fc61a340a28a6b03c615bc2b48567158a0284098844516263344025817103da052c06d823b087a39946ce40a18fc629cc050894283c7051453581bf0cfa23820e1c4bb03c506fe0df85230347068c52f41bf8e86078474441a386f2284a0bcc1df1b7905660a5820901f605e20abc00510d5051610584bb089e05b46d84131867a087c19e886b0416148c27c8d5714d62f5404789431a6e15bc2df8a1313ba094c1f6408989760fdc27f84b680eb170c23f4059800a11fa00dc6c5101d00663dd80890cf500265d98e67000a016409882f50386077c733800500b204c417a84df0012006400d40598842110c1e98e671392077c02c841f082a046c0ac8215034635740ab80630886068c6ae815700ea051422a833706a608640df4145888602ba03ac157028a055c134833706a631cc03a8c0482b3107c20a844307a62eb40ac405988860f4c0ef841f175a02b420a81588037006c02c8bd285270d143988ae50b5d099e28d8d8e84670a4c11989e30432115414c89df1bfe00141334299882a184a149c23313c600141494233935a3a8421089d512160a6445084cd03320ab408487091b0e26b41be82e306ee34c44e283c1078a08cc4ef42ad8972146c1a58daf054f13ec69e838710b20a9c1db429983d21c22149c4c109ce17b44ea882915ca1e9c14980fb146e2eba149c4e30a96099e0a58e4a8213042414942358976099a084c299046a26cc21089b9137604241f989b4853308d420f89b2846b04244da8b3911fe0ab403e8299137101f60cb83c307e219bc7478603075616ec2b5857b0bc60f9c6898deb00fa0bf411a83650a620dea14cc10916720ab414c842313750a6614c8608855b23fc0cb8109167226d44a682ad1376139c6038ae50bda03ec3ce857b07e626e45108d1e855b23fc0cb8109136a147421189b908b6388c08181f70f3a39bc6fb8d228553040c6e48d0685433974330410988360422149c005103904260848455043226ea084c41b1376001440e81090f3a105457289b282130a4c2238415083626ec149812d09ba04dc0844293883626ec14982a1082a26ca150c48f136d0a4e20d89bb136e001440e84151366040c3ce84c1159617b42f9895f0b9614d41278453083226e422c84791d6e2c0c5e742718fe20de43f640d984e20362026c2b9056e013412d422d845a087a087c63d1166043c473844b0a420de446982dd151638d4663848a821f043c02882ea821f0a4c3b840519166115c14e810f11ce1184470844509f235bc28f802d13ce22fc0288cef0ee2093c3fb88b310fa0b8c20f88db05420f0c6db85b8851b12545108de4821f21f400287f7051a0df408784c2851b0a3400287f7032e303c28b814b0c0615ec6f580bb1c760a4c40f87708527239426188b308b2058c1bb88c9000a1fdc149810e80ff0b7428f844b00fe122a150c1031a650a4e3b882930c0621f42bd80a0853f148c6ab429386fa0e1c5db8510821f21f4146810f0c060a4c28988e51ade2eda087c19717f618f42bd85cb1bd607fc05d814b06de0dc471d849f094e12c425a828f11ca2f3c21788db0ee2150c2a5810f02210a4e43e85130a2e2edc1be8e08851b115422c845b11ca33ec470428b898e03ec55f42858d321abc57286f0850713642e4427198020b1a134c2c508e104c60ef8af103be04c4210835b140a09a4136c023174d09a60988421140a077c1ad8b5a84cf082c69241a59ca61ab2098c9c90262077c1ad8a0504160974212813704ce008c34481a5058e0362133c1df16b5097610581df1ab109665e38bc304e62f12098c1df15e204c2095c37d025507361cc81cc848b084474842299c3208a410980628483137c437423f85c2031c4f7423d8682187211ccd9304e209b4122836c840716ac30b41fd84e209bc5e882b683f32dc428941e389f2110c4fe406b99d617b42e5857b00d5076622a81a1049901ae035845906fa10ba0e1c36b0036270412c8d9a83430f4c6b541618b9e06343d64145853e03da09dc25704b2016209cc685142d04ce30c87270855028e0518b3682630d540f1412b97b21452074c1a301d1032608180c8824f040c09840ed899e37ec6c4869281d711645008512814f082c05340b38166006c0d0826708dd01a609b8689094212bc6dc84df10de18ac05681f900d2015a074c1071a9503766ad8d6b1cfa358c06e800081a738b42cb812a818f11146ad829d038d03160178126815f0a5c07b40ad8346329a051c45519ed025e27d813a812b13e432d4027826e0d340e58cb11932313c0134069884a045463581a104ce331c71c4065828a015a01ec1a317a5001e01e8211000e005400184f900ae085c032830702862b4a032c03d000e0054001805701f60f947188c19049e0a5c14d830f0286051409684c102722b7a01ec0150006001c01e8acb0bda16ec032829d09f2120c6b584b1078212741b98307019a354c6d04065800a001c01e82dd047900f600a84e3000a00f40fe821718b601dc61e403d800e106401e80071c0a0cd400a80050006147c26084e50bd6169c65585ed0b5a11141f2836b013a031472e8282808715ac2bd82be807b00540018005088a0f941b5804304b6013401e4043802a000c666823c807b0ae414e823c8057) (q (ReplayFast.packedGroup 6 0x15ec331400980120544002805f041613ec2cd844f1c42359404b8009002e11fc32a814d08b203741bc883316f6106c2e58857099237ba06ec14d10aa20c432782531041025e159800980be13ec10580970976002406e89368013017c27d80970892043c532817f0272091c004805082ff005c0a681970191043e02f84fb0976082c06ec51d1a49025e04b8b8d0232065c02f80170232359404f814d09f6388452980c988b207fc2a38581091a182c697409f8b32295204bc20b00be13ec04b859b002e24dc04f8eb30271027e04f809700be082c27d859b01ba03242ef8d6a81bb177c73e40c988aa017c10584fb0b360a7400b8163126e065c0238181030a0c6418f838f01ea0324608808b094e037c0ea819f021d032600b81030156055c11f84c91561027e105805f09f6025c2cd8017126e14840438cbb1d66037409c409994b60de45074097802e040c04b8445126e2ddc09c40978a0a07dc744406990ea0de443b405f800a20bc00b805f14fe01a4018841515ca0f3a034c005105e017c53f801713b20f3c20f83f30025017e002882f002e058c6b2841b15da244c2118421049a03241e74017800a005c02f8a7f0132027c5d983cf009e114c4178e870d21017e02f81890132027c034850303be013c229820b1a1208aa034c099013e114c1058e450a4201a414a8c191a7e33140bf40698132027c229804f031201a40f081d7048901a66eb822880bf062404c84fb013e013c2298bb304160a7402f8da11832375c13e811f058a069c1568e7d1d06015c0aa8033012e0bdc0e681df00d206ca0d3c50302f1062604f809904ca07240d3849f0a0612746ad81891cd1069e14e8c190416375c08f82c504fa013c6d0805f09f6114c1568e7d1d0605547408057164600340d342ad896612941f084331646152a08fc04f1b42017c14e84fb08a635ac717843b096212cc24e84a502a62c8c08f42658132027c5d9801714fe00541e741c9802e02641328015027224dc04f82ad002e026400a81c909850ab61e2857d0afe163c2e38a8084cb027c5d982651195046608c89148393082c0e48a9484cb005c04f8bb3171a0014307808f0cce1712123c1a108aa067a04fc09f000a0c0a04fc099002e027c56585ed0af615ac123820b057d04f620d84230a8202c409e40d781ae052c31f4099802e0ab404c800504c90ab604c82ad056200ec159c005029d0ac604c817b84222b2c2f6857b02f634ea156cbb3055a24c40a2800510a905ee05d8ce702f50ab65d98379122a00140a288328533001441942658422217406d8936840b344c2b48ac503c7065c108854b029608140e4c0bb1a750546002885c8133005c04f8cd302a202643044151802e17fc04fcc1d0f7102660e480050606054404f82650132091c28783a30f5e1f6420f8c4919b907263d68247000a0c0c0a8809f04ca026414b81c903c50a5e0cb84c908ba0f246da86030af6178c6f582e1097d099622587ad048e107c14e8cdd08c2078c26483c304ca11546b58e61087612c41be814b1ac602ec61642658992091c0cb8db50c0615ac2f182191a260bfc3dc41518f5a091c0028303032e05440f1829701320a741ec8c931cfa11540a5821904ca303a14bc005060605440f18459039307245a2851704cb0e8c3ec41c9800a0c0c3d682470c0618142bd85cb1bd6180405d814b03920bc4132821f899613043e141c98392087a132c247000a0c0c0cb82e10b7a0f1410fc41519b905463d68247032e13241f886030af637ac30080bb029638ec04c83c917ca12fa061c0430c05005e00b821f0836108c0f1809f000a0c0c12384c907e2180c2bd80431bd6180428580bb0296108471d8cdd02a2026202fc0c305f2358a00bc21f0846013c22984b904ca0a5c02f82c3002e05fe02784531766084427d82a506da129c25a8da902fd0a5e5d9837e84cb2ecc27d84b905e2063c26b817b00ae36ec08a82df1c62099408b423b88b2015c0bd80fb0296365c2a28a830b99087e3d68207028a07b210ac3c50a8a12442a34207912e24420f6c005105d078e3e983790f6507263d68e3b06e6398c04c419f899a144c301857b033d06fe3d683cf0b9e20bc54f88a6835f0ce471341a3852e16941a7417189f2105420f80b1027a2b520acc65f018d055e0988942828b183c0478d130ad22b1474f86008263055c04d899d035205140ac8d070c5215bc2b4814b0b7e32ac0bd81310fc6142c0a6818d14e629d46f2841f07d229aa0acc1450352026c4ce83010fc62f540c68a6b083e29d20a2c09b133a088c2fd85870af618046f580bb029603ec2a587e3029a0512098c09b133a21ac06d81310446010c2c341318136267443587e3031a29d40988629154a327c0a580bb028b29cc71d8db082632f5420f8a6a81b734ec02b80bb16b9028620f83a88137250c50980a10136114425d820906ee292c0b682068137028404d8a4b000a0dd410f8a5e8137055c04d80a1041206fc47084cd0262160406d8815152904c630585130392145206dc09b037e23840cc80a10ae216040d781591945026e5358a73078a284c06d828f026229d453981bf11c2066405084cd1a5e180c1bb83790bc6292c52f82e101360db2098cb930e85036e5098a6b14e6028410480db14ea148409885cd1a92052c5578d1e81b7284c535847514e6) (ReplayFast.packedGroup 6 0xd840818dd4821f082404a410d800a021a04fc45b041a2cd423c4087813e043435f810f0d6a1ac408c86bb0d66094c74a80868233043c35980090d622f7c28d86b5021a1afc20986bd08b609840998239023213d464d8131016104ce35a810d0d7e1adc4f8820305d1046635886b5021a08e408c813187a6025a08cc6bd04c2043435f845b016231c2089c51b0011043e04f84b90d6600241bb834b0a360a9c35b409f813e1b02086c09f08461b02080c4590c71027e03486b9161a027c35b40ef802a03964e4800881bf2c5c23f40d78d662de436340cd800a20aa04fc2190bfe0df422a8e61151611fc22c809e819312ec1e8401388b2114c009405180a22322063c3170d3d031641c8bc9013f20e404f83470465027e04f844f09f612ec41c837910b627f440b80b389d6029e2fb858d01f1027e41c8863014e211419d82e3098a0e5c2f685eb0b76172c0be835f016611fc04f83c51b9a17a412a82510b3e1d640728803029a066c1488430816705f4053884510720cec15140a790c61c0442d823310720d1c27585ed0b7637ec3cd817c813f257c23f4099829a0852043c41b0d7901a61ce8008809b35bc00440399a7e0a6c08681b70072196201ac211009e035c2a5403184c60f2c1fe401b8792117400d402b88b2132c57b401b829a06642a3401797e601cc6134013878a013c6bc82d30265002600b801f0012108c00286548013006c0e080090026000c0a84017803e006c0e080090026000c00b804d0201005e018802b003e005c009801b0382002400186630afa335433e803514a501362118138806b108c5c64031883e007c00d81c10012004c001842114c900ae00f8013003607040048003022624dc015841d023100ae00d80170026081c00f8113089607040048003126e1684107814f032a2dcc460401f803e0acc0048013003e006c0e08003126e108400d8195002e004c00f88c116e6046200fc01702c6004c00d801f031a15e404c8912803f006c0cc80170026037404340138036004c0158013003e002408c841f082a00d2009c01f040e0f3c0f6801b099a00242e780170026052c6ff845516f2059457b4013803600242e780170af2063420f8012803f002400d81c1002e058c1f2801f0b9e00140c581be803f006c00f802b853a11140cf84551cc210ec1be814b19ca3454651401f8036005c0b980050c06240c0a7401b8036043c00b80310036007c6fa818d114e002402684c30006001c14e88cb069e105422a8e6d00550136026841b0055013600d801700d2065c72d8421119500c600d800902ed00ae00d8bb0803f006c20f88cb000e108c261401b801200c4002802b0036044c32a801f0dfa0a5c0268100803f001432a80170226007c0808c9f02061054529401f800a195400b811307b2105473e8a53029635a200dc02b1bae005c0b1801b053a027c09b83d91cfa199407a8cfb08ce0f6426e84450156007c06f81d4813f00ac00d8009009b00d414e801702c60dac222804d198a0b7c1628e60812f0a742228d6b018e071c741849f06e20b1432985c2806b0a7422284bb07a610840e38e830a4a0dc40d180cd0b85006e00b802b000a002404f8035010e006c04b80a708361a1c4c7806a814f00244aa40978012005c0b1802b013e00d4002801b032e021c22c814d09f60fe426483c916022c8405880970b9a12e426c81e70b7a30dc1708eb4813f00ac04cc017031a001411185870b1616142e5853519560fc404f809908fe053469784910191027e460845915de34bc23e8517051e132c1be83a11a82247a04cc2230b0e15ec00b85fb0c02040c0a6809f082a0262015c013005629fc004801702c60584002882f0b9e10841e781030bf6081a015c009002e058c0b08005105e2bcc572845b0055021e0048720806300c400b80090846107c0028419010e029c66b8119171a17141c989a6814f005c053893702620aa442e40a7802e2b9423f83e30545021e00b8427012e130404380a715ca090c4af40a7802e04645cd862710a9021e0048087073e335a04bc93702620a5c42e4087802e2b941f185d3003500c6211801714fe00144178ae50061017e20a81568063107c1e7402b879e1054018401b8012006a00cc4d108b62bda004c0870832061404b8009002e058c271800503be00ac00c8353180a01cc620402b812e021c09b81df030a017c6eb84fb0416005c0b1839105e2063c12080a70a060f7401580c5170606d2053c1df1d1100ae043809700be375c0c782f1072204dc0ef8005030a1374004801702c6138c27d83dd014e0a4c1ae806305be09b41098149116a00ac07740a783be04dc12084dd014e2eb405940c583be090400280c502920b1c5d68062812f021c20a805f010e05fc67d84550012005404b417f801200540bf8185012f025c465417f801205fc2908015010e10540c04185882a021a0c0ca5308b2027a0bfc009002a021c02f801709c613ec1058d570232232c04b845519f6027c3318ac50bd60e4c675408780be375c0bf8521010e112c65d8181053a09ea0c0c05f02fe1484105844b1c8a002427d864d0892005c0b184e317260a4c1ae84eb15ae17b40ef857b002a04644658663013d05fe0bf8595001105fe004805f03b20862087c00504e103760a680c8812f017c00b811900122d140cf8603013e)))) (q (q (ReplayFast.packedGroup 6 0x147425c8127021e28c2093c069084628cc2108013145101a60ab81271452005403489c91445049e0ab8005108206d43df8069024e288a0dac9eb02120d1c22789eb097600241bb8a1d09f627f449189a712e506960028809014225ac56585ed0ad602bc02b80fb1a0e23aa050c0a108362592057c0a112ca106c0d289630f1225ac57280ae834b223c050c0a112d2116c10c81a512d5069e01a8624834b06942108962834b252c050819912d1068e050896903460fcc4b241a3883625ac20a800712c5028600480a1083e068c211896a834700141178962804f0794013419f816209a416282a5191d066e72681568313040c4ed418788421ca20b8c41b109905a642887cd15ca290a0b3c3c71941056e5ce816702d2307a031c4cd08d900b6004802d00c61d1c002808700ae1ab40b8815b0e7905c60c486f90416148c25d844f1c8a2c1a016c1890df200b40028209030d00b6002802d0d5a1cf40318747010e056e759807e805b056c2b48ac5005a2ecc0028087032e018c3a38ba10d59056e07d80050336021a093c20902e20a7a031c1890df2111409386210e3600241bb85230e5e32ec668829d071235f46478062824f00240cf81890df20b7420f873d0882001404384191392056c00f81570da609ac2648455032a1ab40938ab10e4a35bc38d82e50e5d067e20f81890df200140d289c904d5066e683807e831306245834035811e00d20c4c02d000a021c0c486ad03361d2420f81a5154a18a464f80bb029638ec3a3419b8d5a0014043818d044617ec2c281a519560fc402f4189800a05140434187809e074a0bec1d1030e073a057c0051011018603080ae80ab112c6864053808e012402980551a59058e0b9882a82bb01240ed415197b601fa0a4c1dd0cf903b60fb80ec821b001442040f184a63a52076caf10011027e002817e813b373423f4097800a20d203fc00900fe1084016407f800a021c04b86e502ba1b6400f802d0dc203c4081807f06961b6c076841b0dc501fe016851b09720a9c04e86db0dce03b403f409d813e16ec2ec84591c3e2cdc16986570da9025e04e86e1083e00b428d815d07a6104c04b409d800a021c078801f013a094c36c40f1805a108c03e86e6813b0f940028087005a058c2f8836b0b76176436c83770dba359404e86d505a60b7465286e6812b084404a409f9b9a0014081808680ff105c371402d829217ac655802d0dce1ba4260807f1a5e1b9203fc01f0dd2027c36d834101e20a8c36e402d883e0024370802d0dca052403f85ec805b110437081490bd632ac04f86db0dd2043434b802d0dba2bd422a862c821b2b94086414995961ba204fc09f0dca052437086e9083e1b9c36c801f068e160a04fc0090db235bc04f4149800a1ba40438ae500761a5a04fc3770db901f60a884530846027c03e813d827a194203ec17d08a6106c0fe801f042e079c03e409f884605440c4854102fa114c00f841b03fa01f603e81450dc501f6264809f0db601f4377409f8292185c22d82611d2a027c1c18c71049e094c16980b1199a1c3a0ccc14907e106260a8851b0972344465e417d8a36114c26b834b063a08443188b6f19b6051c5c84151803e108c355841b0d4e164434e825317d6106c353401f803e08cc0be818902a21a6c0cc86eb001a021c572870a82a30664375800d010e007c11981890e162b2c36b85ed180e15ec07d8150833304643858189803e063a08cc0a71595007e08681890e16007c05c8acb0bda15ec572869b0dae1894047853b1bd5007e08c8707088612ec0c4870b09f21bec00f83770dfe35bc5d989fd0dae1c3434d89a70dd5062621084b90312147408c8707021e1a6c36b800d010e065c05c8e5b1d55062e21080b883131bac0c4869b031a001404386d70d361bac2fd810302e5062610881190e0e111c27c8631001104660c48421000a021c05c818b046608ec08c418f884608ca08cc69b000a021c05c818b0466046436b418b8846062608681890466107c38580b915962b942f9869b0422113420c8dad08ba1c120c4cb170e1506162d883fc8063133c01841818886068a09ec4f9027902b60f280ac82ff03144384111897604420bec41f017105ce0b980b882ef256c0c687a882e710840048173083e2ecc0be8415083e08cc0bb821908aa089c10e8dfe82fb070c20a8227043105de4748775031a39fc20a890682e7107c4d78233121a065c25d844f17661ea41bb89c709f627f44ad818d01ba088c4f0858707a639f42bd8a2082c3082c2cd40b9920a02e40b941519c36347a05cc1510172254c0b089d70982301c313853301f6052c0b284fd0f4502e60b080b904ba05420b0c42302a305dc44d815113ae058400441518982139c2f6815112a6003441189050416010a0bbc00902ee0df40e0812d13ae361c381417782a2254c105800d104633943018043120905460048151120905ce002882282c307a43814151846605443d1818d044611ec2c4845b0bde2744565841b13ad0546119816302a2275c00282191046116460386271c7a18920a8c3ef13a6001420d882313a2065c26483f107922ad430285bd052e0d8c4df414f939202e20a4c3c308b6180c30286070b7616dc29a8beb074a09cc23c413989a2116c5dc413389ce17b42f985630a6a03fe65080ff166d04c61b0847e8233) (q (ReplayFast.packedGroup 6 0x28c0178acb006617ac65585f30a6a2ca457c82d306fa004201acd071a2603ec01a4033805e028c0808155008600cc58b87ca806700bc0198ae512fa2cc4520404382b6028c080802f159617b42b581551a0e24ac59f802f159617b42b581551a0e06a40808779031a010a0adc02f0202028c0198acb0bd632ac2f685cb0982056c20a81611a5e1f2a0b0c18d02ca260458e897e82b700bc73f8b3f082a291a0aac101005e00cc0518005101a11fc5988750829f02744254101820200144284101805e028c0d48169149a10543208a48814700bc0028101014605a400280a310a200bc56585ed125a15ac0cb81ab024303ec09e40a3806600bc090814f15ca05543c68acb0bda15ec05181a711dd055608c802e829f053c0028155005d053e0198005101a00bc56585f70b1a2bec3a8412182020014425803312fa109c01789290227044c31340a381f61114090802f0202001456585f30bee16340a780a30d222bec3e340a38a6a212c0518750829f0014080802f029e05560bd87fe829f00bc6038691125104860178101000a00cc4be8691101904060198101130600cc017841512fe007c0d283470c3904060178bb3000a040442887cd003e27e41a389a7125904060178bb3082a2b2c2f585f71956163457d83f10f91010e019880d1a0e23ba019c033020224a4002884b005e082c0218d6c820303bc017405f800a06cc02781f51c1d00ce019805f005e2ecc1f280050416107c42887cd149a048404dcacb0bda15ec31288151ca1017e0178045162e1caa022c32b001100ce0e18008805f00bc5288033083e2912019c92f005e2944004851f00661f3c00288530206341c2b48a8b00aa00e66558c30806724bc0a28160805f00bc52280331766113c52784590f9e11d44978039082a37dc56a403980da116400489fd130a03742488bb8806701b427c802f148a2ecc3e7844f001227f44c2818d08f6116c02f402f925e00bc2e58033149e0d8400987ce806700bc2bd856b0b7600cc3e780051cba214a019c03302c203ec0f140338cfe00cc4298a371a6d00ce1f6824f0072183a017c5d9006601140098d3f00ae38c452782d308f21154717860f005e0574041881e808b01b449786030bb21f3c00288530206065c0228b731a0e293c2b784f9088a16fc09f83e908f22cdc24689850a220e844fe8a3e808b214c3e7814b1ad224ba019c92f049e00cc3e789cd02c100ce04d8013149e05542ec814f18320a6c027824f125e015c07d803317b60114429409b849e026c07d892f000a2f6c429409b849e24bc30185d90a961f3c0808a4f088a04fc04d862f166e0aac464898503be056a04dc6030bb204fc69a862f08f22cdc1ec88c9130a026c4e48617074228fa0b0c00510a5053e12782d3054a2ca423c84d5149e11546498156827f115422d819a827b28dc102413184a62732096c253003d0486494841f125904761bb81a4822713043128c070a6600740b2854e80db01b40a38ac900e62ada084c27f003d01be13c801e80db0ecc037806d1565039613b801e819b252422c89468173117405c40c394ce116453440b988b629b2052c1530ba9007e002813f0172007c00480cd014902e605c80c30012029426c889d003e361c5fc80a50012146c05c8109024208443d28103031503360fd8266818702e409f88248173030c05c8109014a00143a68423046604f407288068187033405c81130eea03943c38109014a058428080c28227116c23a83f90212029425c81130422025428680b10bb9044e08980a481cb116c337807308f502e605c812d046605cc0818ab881730014096823308b602e426487eb1772039440340b98262047405c8005014a279407688068263029409c818e8213114c08e80b90212053c00288070ff61d340bc8233031a088c2c384450b9604c20a7c177029d05e628584ff0a3202920bbc453021205dc3c3844512ae2dcc0cb88e882ef13fc052850b02ee1464119417788a605dc052841b0f4a05dc229850b0eea030e06183f082ef0a84081818d0bf61164222890882c7116c150414f889e02e209fc41b014904b621180a4823b1084052410981da0292066c18f014b002405280cd025a27240528109159617dc2c68233000a047440387fb15f605ec3a6411d814a033405c8ae5023a00ec05c4109814a0424004411d814a04643c34109803e2b2c2f58cab0b5a2a2c084837d098a1452066c3e502e6107c1198005014a2b2c2f58cab07e2105441240a5819a24340d480a5023a256c11981450f5205dc2fd810302c50476004811d0386053a08ec00d1056243429180a513c2047409f81790f5104fe0cb80dd046504764f0800d1056243405282330416228c26680431bdd029662980cd023a1ea420f80b90206243464f8629154a02944f0411d921a00140a2882a8093047409f4047808e012469a41b7977606920dac45f0a5d014602888e482b72e740ad8a39173d01a60da8a29176601a20dac005108206d40ab869101f6015c03441b593d601a41bc8a2306ee287410884fb08a618c2093c58d021b088c039822480d304340878a290f7e040c0348973024e28cc0c685fb1245049e211810f14521efc0ab800515ca2102087c7bf0842055c0da810c80d301a408784211451043e0028841021e1efc0348d6514623acc491410f80d2) (ReplayFast.packedGroup 6 0x17b42b5800d08860f4c0248e6709f2017468381ab032601ec026807e80f700343d5813313d901c600688b1001e02043b0405580ba0704145800e807f147c02a400d801a00fc5658007014e258a006c0091392003201fc00d0012272402e8009007e024c0488acb0bda15ac00384e300f6079400f81190f2223cc68380fd00e200d42d68027084901c62608007068e2b2c2f985930bd607041718db7015a264409b8017025e154c294823704be0a240388286815b2b2c2f585a7000e08f40d78675132901ee56585f70b1a001407c8284807f2b2c2f6856b00ba344c2d181ad0362125424b80ad06ee0c2c008824f00f6002400384e30efa00fc49d851f05ba16741df838706b100fe56585f30a6a001c01f89391392333475288f280f72b2c2f685a3015a0ddc00884fb00ba15ac0d684970616093c24a81b11a2617cc29a8009000e07943be807b12760cac01f88f3127206f4652407b85ba02145608e051516279c00f80cf0646096202ec009000a01ec06280df000a01ec062805d176602f43a781c3015e063473f8415012d02f6017800900ba001403d80c5017a0df45d2847f07a614fc02e800900f6306c05ec005018a022c23f8583015b0d1c00f408b97f637b45d9844307a6070c02481f302162c1420a800f0276056408d81a10116129c2f281d480bb001c14c800500f6031402e83f310be0ddc05e801080bb001406f80c4808f0f64023805d02a607c2022cdc71b460f54022409d9cee0042040c0fb0265001e003808100ae02b2003c005159617b42dd8007013a03ec2e5847f015a0f142af405f864a31aa003c0ad09f2017c2718007013e029604a8008800f02b400380e9159617b42dd8475015a13e403a845309c6014c2928301009e084422983ed049e0294718805705762ed408a815d017e035202fc005000e2b2c2f685bb015a013c02b80fb013a0fb41278da100bd02d61b68010815b03bc00280b5015a01ec5658ae50bee03142c68afa816b0014056811d002202d456585ed0b9601ec06287f907e60d84409847f017b07bc67d40b595ca02b608c81b7023200143a58773159617b42b58d130bd606940568305054502b63b9874b0f2a0694260824880f72254004404d815a0222019c339003d00960f5800510ca24f40a287df000a21940cb802514de037414b8a710832055a012c04d145e24f42658033132e0014432819700f61454301860b0af616341008025044901ee0028865032e132c1af837d016a15ac2bd81ad035607fc100807b003a038c05d80bd06de0dc42a482e10a56178c1e6829d14dd02d601989970137161c0864033971a00cc3ef820b044213ec05a852311b600144328195010a026c5388a6f01ba24f205ac9c9132d009649e856b1a26023c05d80b501a2012c0128a710012346c517807315160df459740258fbe158c6a7814b1c760092059c21103a5028e352807d0d5500d60518977084600d2051c035003e02844b8841b033201a2050c421006b007c002880b12f200d44b8841f176625dc3c581a504360ddc00888ed00d60a8c4ba403592f202842f6857b0ad600144058ae5006a1e2a050c01f12f2086c6754035806a23b2036c06d13f9026e0368ac6812b01b4065408980da0492042c06d19c501de0368e3280eb01b465e404580da3082021c06d010900ee0368cc2806f2b2c2f98535059201dc01b40158cda22c2007c00f001a0054004806d0006082c22789fd02da12b425184ab095e0044044818306ee369432b8ad50a720b5c0e2808d01e6103a007c03b002200345d9801506ee2b2c2f98535001e22c43b080090386068c66784151159003e006803b00220ddc56585eb195617b42bd856b000a00246cd862f19ca11541be8dff069e052c15282ab077a328c007808f19be1ff201dc00d07a607bc6b54015883e0036003800d003e00140018015034a0d1c31a8d0106fa11541bb8e610021005600a87f310660d1c75e8680802b000c21380b3068e044c48a400d801a00cc022806d002a082c35280090a46170c39c809b0dc100ce1168008805f0ddc008400d801201b4006802f002a218c291820b162e01d2017c5210d060022008c0110842028c019802f00da007c051803312fa004405082530076010c44284cd05aa25ec28d88ef01d6260427c8095088a1e346778131101900ee0518033007600be01789828077028c019897d002200ec20d897e807700440518033007503c6091801e8087010c051c0ed0021010e008801f0066010c4bf84231306028c4b680a1084203c44be403b80760282051c01f006600440f3842313060c744bd82d5008625fc050803b084225f201dc01f04a61352019c0050076028c019884a8147001401d801102e200ec008842301462142080c45908fd00ee0088101007600246c3837d029f2b340398e108203004401d810103d20022080c03b001200446d58d870846106c169837d118e332c46240db832a15b2051c199003d010e20d8010807700ec350801100fe010c08185fb031a108c3964043830e004201dc21101b601fa019c421002100be2118011805e2b2c00885eb1956002433a8cf8802300cc5d98011006600bc0518acb0bda172c2dd800508fe053c490884a802300cc01780a3159617b42e585bb0982004452685e91485004601780330146004401d8a408023))) (q (q (ReplayFast.packedGroup 6 0x38c0b74021888a031403580210179006e03580c5017a006c2228021882a03cc001401b888a03a422d82a100060f4c0c08e8306ee03fa009c0bd04222ecc0278003002603a41b383010d1d004e5d98003009a000400c80570012006c00980148037041c08a8137009e114c10884f9008e207c30780b30106190c0f2811702ba305401d837701690006016809f005a008402e801b002a065c222800103fe08040a580bb06ee03fc6958010800301740a2801b002a065c0d4857d19aa341c1bb80df00020264001401b832e06a40a28089193e2e840a680df0afe000c2e38b1d0049006601c802d00aa006c01081a5012201140c88a3d0af200643458015029608c4074404580b2022a00dc02d00aa00e404280950092011404484cd06ee000400a801b014203e2000c1a9007e111400880bb00022a9406f8002802303fc2228011020212c40e34049805a00e40428055012a018c02480dd06ee0142031c08500e2030c0498081099a037400a844506ee00fc07f80e908b62794031800301760f4c0e38010812b01540a2803880ab00b4026805d018a0154038c377032228f400c868b002a03a422a811080b32b8c0c68059000500e60028038807f111407f83d9192610f422a814b03f100e6016817f017e02bc05c837700f6044c0dd802e805b0024002802d015e00e40458145009900e60168005015e107c00180ab02062f6c026402d800a00b41bb8a8b06fa03f406582e3099600cc28a86050b520c6c0858070805b00b401c8568805b033c01f841f0006065c6898d07020600b40938377014a025430580c9091a343c54540c985fe16b410f8498807f02ac064806b083e000c08181ab092a0fac2dc8039951600e401f40cf800a02fc06281a50156002420f800306ee029404a89cd010102ae00280ab009a02bc0a2808b083e000c081844b1a0e18a42b78569029603542df8cab0569032604a8377014902ae20f80ec813b0f4c27c80ff013a345c33281c701ea02aa060c0ff1d0502ae06780c881331324012400187a602ec07f80c11a6a0d3c0a58455000202ac58c809d17b101b6057817f005e01b405f818d06ee044c23d406d805e0034222809900da0022076c12d0005039663480e518e1003e076800e813300bc27c800d801a0262089c17f08aa003422d80e9022303fc649401181fe004200fc281003d043e13a801e8217098400f401186e20042080c373002103fe14e80108183030400840fd870e0042067c2f10021029627d801080c31114030407b819e05fc05284fb00f5033e03d80fd017a111c06784551766000c027829d1b42306412782d308f217642eb85bb0af632ac14683e6819f033c07ec0151766004c00140cf842201ec067811e80f701ec00840e3829634d204cc0bd002a038c0bf809901d22c7426485cb1bdd03e601280028133105404c800281e7040c15084551c9a052c6508167085a1592056c5bd0c0a34ba050cce10cc502160cb819500a901ee1bb80ae80e3106407440598032009620a80e8802b016403d80250022002403884fb002a028420f80850006083c23f81031a0e2a942b480bb151632ac68d84190255005600a80ad031a088c2c28cab07e203a4002847f0bf6040c053c4150005016602c814500e100961bb80a68007000c01240ef800604fa066c003019901460018050805b000c01640eb80061ab2074c00302ad038e0018c4681bf000c5de40d5800604a2068c0031d09033e00186368197000c42340c5800623ea061c003134502fe0018818817b000c40240b980061fda057c003107502b600189a0814f000c50b40a1800629da049c0031121024600188b28117000c3dc408980061f9a040c0030f3101ee00187e480e3000c4a3406b80061e1202ec00312910156001887c809b000c48e404980061dc2022c00311cd00de00187c2805f000c3ad40218006286200ac009001f000c2918e8b00590036080817e800f02e40614003959617b42b5805d000e06c4047860f0005001e18080038012001c017800f06fa000c006841f0115003e006800307a614fc30f4003800e003400a800f00050056003800d001e2b2c2f58cab0982001c006841f06ee004400a803700421e0c697878080432b2c2f58cab0bda172c0228647128a113c20a894100422c7425384b1096a0be40a5804907ae0442022cacb0be614d4667818d167e105449f4037959617ac65584c111ee34bc47c4015800e0ddc0088acb0bda17dc2c685eb0ad61304006841f00ba341c68980f901f60bfc18284151b6e007c22783c100920fdc12b80450142013400a8795006e1e4a026c99b0792267a00ac06b047a2662007c52306ee004427d8234800f003400381a50386003420a800d083e003a003c00d083e001c0068415001f023410c4007801a107c02e8007084e13e422183d31cce01240268ceb0be617ac29a85a7001e007c00a80fb082a366c03d813b0112199414e801100aa044c48b845b05d22cdc3d5405594220ba44f6401599d617cc29a85ed0ac601746e9891b001a03fc3bb400f801a0174260800f01f619b400a81330ec10136006841f00aa007c006844307a6012473384f909820d040388acb0be614d402680fb082a366c09d807b01121eac0878ccf13d901ee0068415159617cc29a805d07ae052c31389170eee333c48d404d9596) (ReplayFast.packedGroup 6 0xfc407086030c0a15ac2ba85b719be2d3400e8079020a06d42a680310151000e023801b011e183c39d80470d56040c001401b99be15ac04d4017800e005c22d800b001a1b4200bc017000a00660058086802f13240ca801f0786004400b802100322d340a7810d06fa161c2f182e1062a0cb400d402188b6002c0068046803f116c006801500161cea00dc45b001a002c39140198aea16240864001828e000200bc0510001004e0a18000802300e4000400b805e0002003c01b0001000e06d80730bf90006006800b0012003c0008141002e072c00180270012004402a8023002a003c01680250051000601b80330002093c0968007033a009c005800f000611c409a81ca800f093c0048015001e0164058800716be007c072826f004100060058037006600440048055009a00f400a8041003200041bb803f0056116c01a801302be30dc03f814d0e7100d601b800b009a00f400780b1000603fc6b38664805700240088055001e005401b8001007e1cda000c01100aa000200cc041006e0054007800500321d5c6938754803301040048059001e00640198015000a00d4034804506ee06340158bb908fe1154009403580b2001422d80351772010a01acbeb078616e42dd85b10bb20ff459b810b006901060048037002a004402a8005010e004402a80010022015439d803f82060542013c03306ee004e01b8061088a003c07f802701ee12cc00940378012014c0328a8f00e900ce0048015001e0164002804b006620cc41c8097105a116c00c83c302160e941ab85b701f6176c59b80570e9d00ce019800900a6003c02f80b1011a2b6403a40338012012c00a800f0022015438a87190e26058c34e4003800617e2016cba300ce2ffa014cc0900ce2ea2009c00b009a05f2005c00900a6003c008806b0016005403a800500aa0034027824f010e000403f807704b6361405d8deb0afa16042c7860b0be21cec1f887368017003c02c80110016014c137855c801701ac0298075002201540058015001a03c416980130e7601245b686a48027004402a80050016021c0078015001a03c41d782d30052004c34a86c7007604b457540298022015438c812d0051004e00880550016003c07882d3002600fc5b686a680270044005800f002a003407883af05a6004402a8005010e00a44f2801280530164008805517c6318c633831700d21c7c26a87228017002c00bc01100aa00a2005c02d002201540118059000a005c1d780d9008236cc108800b197e0164008805517c205ac62f80c718ad005e00880550046001474680d88023018c016805d0042003c006801100b200cc1ca801680670044006805d00420164660807a802f3314198401180ba0084007826f002200cc00b802918a9005e02e80210066003401b8cc500da12940a0800f04de004400a801718aa0a941578cd9038e31640cf806502be30f463083fb01ce30ca01bc083001100ce04080370065020e02983ba806f317402e8021001e09bc62b8011002a00dc1898be0806f01a426a871e80670024006800f006e01640348a11006600b462e403780a600dc251805d0042003c02c826f002a00340028083010a042c0ba8a2d108a04b40a480750f81021602c805d0042003c137802d18ad020e45e88b1021600cc636405d85a60174004406380c60022040c02f016d01f6029800880f7004462a400181460002001c003037101c603e800080db099c000406b80062352031c2830001017e1f7800080bb38ac0004059863a000202ac3510001014e28d800080a313bc000404f89da0002026c4d9000100d600180348097000c0d2404980061bc2023c0030ded011600188128087000c408403f80061bca01dc0030d8500e627a8000806f13dc000402f83f60002016c003042d009e22280c0804b001c096808c804330fc0398c028037079c00040198992132c034401588420002009c12d0d39004662b810f18b9003e20d8000801b108c0004003801e0022000c009001e00b4002801500da00540068445002600b40cb80030002022c1bb80ff013a345c1a780370296115426581f88003003400183d3002a00b422280130002006400d81a506ee105407f811b0022071c68b86490a6e02d200dc18d15f611ec2c380ef0af6386a001c01500060084081808b005a004c0cb800d00020ddc00d80e90022349c05d8309080d006e00a808b06ee002400680130036087c01f40218006004c0cb800d1a0e388c2b4856b01d22b142c383d900420ddc07f8e1b1a69008600a8001034a2bec0454015801a00b4222805309f20014009801900f62ecc0cb8003027a03ec6838e230ad203a456284dd07b2207c30780bb008635340a5805e801b00140098015001a01ec5d98197000604846b9400d802a0014009802d0042003401280131d66029a012c197002a053407480d10792151a010c015000a004c000808b005e065c01080e9079213241f886030ad6178c17f8d1280430004009808b000a00bc0cb802100360022010c415006e000c17184cb078a02b200dc019004e03aa009c005009a03140168001003202f4009806b0036033401084150542000a010c015018a070407483c9199e17642ed83770b9616dc58e8679074a034c1ff401b80d602f4062801b00960084074845b0542000c1e9818d199e17641bb856301fe)) (q (ReplayFast.packedGroup 3 0x4b400c80090c96092a004c019020603ec005805700021a9a001c07d00e900060008013001a0054003800b00321c64368873b025a170402b86aa80030054003800b0032005c000803b0d9a0a8403880088003000400b801500160064001804916f204e400d4003825a349a000c017002200040018a9d00fa0054003800b0032035c389810300ea1a72001c00d0032000c00e8015000e002c2648017003e01243668bb900362de200fc017099204b41e18beb09aa16e4037818480070054003800b0032000c368401d8026003400a8007003a282c45883c30312015c3db401d802a002c3898d2702123a3a00dc01700b6) (ReplayFast.packedGroup 1 0x28015001e0004001800b0e29000e003800b00021cdc0058019000204b40048377014a000c01f876a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23972 : (runProg 6 (evenMask 217) (s23972,get4 s23972 0) p23972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h88 h93 h100 h102 h106 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s23972 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5333 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5770 u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2637 u52 52),(R (R Z7446 u28 28) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3881⟩,⟨⟨(R u1 Z402 1),(R Z5433 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨(R u116 Z2909 116),(R Z7778 u31 31),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4650⟩,⟨⟨Z873,(R (R Z5524 u93 93) u100 100),Z873,Z873⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,(R u126 Z3199 126),(R (R Z4842 u12 12) u100 100)⟩,⟨⟨(R u71 Z1167 71),Z5628,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 Z2407 63),Z6875,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3596,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5356 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7522 u28 28) u31 31),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4044 u12 12)⟩,⟨⟨Z480,(R Z5451 u100 100),Z480,Z480⟩,⟨Z1914,(R Z6044 u80 80),Z1914,Z1914⟩,(R u121 Z2953 121),(R Z4776 u12 12)⟩,⟨⟨Z908,(R Z5553 u93 93),Z908,Z908⟩,⟨Z2217,(R Z6786 u80 80),Z2217,Z2217⟩,(R u126 Z3305 126),(R Z4872 u12 12)⟩,⟨⟨(R u121 Z1271 121),Z5648,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2456 46),(R (R Z6992 u28 28) u31 31),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3703,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5385,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u65 Z1695 65),Z5824,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2800 126),(R (R Z7693 u28 28) u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u78 Z629 78),Z5481,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u71 Z2010 71),(R Z6348 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4797 u12 12)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5578 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2250,Z6824,Z2250,Z2250⟩,Z3425,(R Z4895 u12 12)⟩,⟨⟨Z1341,(R Z5682 u100 100),Z1341,Z1341⟩,⟨Z2507,(R (R Z7128 u28 28) u31 31),Z2507,Z2507⟩,Z3783,Z5282⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5404,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1773,Z5847,Z1773,Z1773⟩,⟨Z2852,(R (R Z7740 u28 28) u31 31),Z2852,Z2852⟩,(R Z4506 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5501,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,(R Z3069 u127 127),(R (R Z4820 u12 12) u93 93)⟩,⟨⟨(R Z1075 u93 93),(R Z5610 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 Z2299 46),(R Z6848 u31 31),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3527,(R Z5212 u106 106)⟩,⟨⟨Z1426,(R Z5703 u100 100),Z1426,Z1426⟩,⟨(R u121 Z2551 121),(R (R (R Z7248 u28 28) u31 31) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3833,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5342 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1541 126),(R Z5775 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2645 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3885⟩,⟨⟨(R u65 Z430 65),Z5437,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1842 u52 52),(R Z5986 u88 88),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2921 116),(R Z7790 u31 31),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4694⟩,⟨⟨(R u84 Z892 84),(R (R Z5528 u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u46 Z2154 46),(R (R Z6754 u28 28) u75 75),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3204 126),(R (R Z4846 u12 12) u100 100)⟩,⟨⟨(R u71 Z1175 71),Z5633,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2429,Z6888,Z2429,Z2429⟩,Z3616,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5360 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5802,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2735,(R Z7584 u88 88),Z2735,Z2735⟩,Z4230⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5466 u106 106),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u102 Z1954 102),Z6086,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2957 121),(R Z4780 u12 12)⟩,⟨⟨Z917,(R Z5560 u93 93),Z917,Z917⟩,⟨Z2226,(R Z6790 u80 80),Z2226,Z2226⟩,Z3319,(R Z4877 u12 12)⟩,⟨⟨Z1288,(R (R Z5665 u100 100) u106 106),Z1288,Z1288⟩,⟨(R u46 Z2467 46),(R Z7000 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3719,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5390,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1703 65),Z5829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z7708 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4414 u93 93)⟩,⟨⟨(R u78 Z683 78),Z5486,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u71 Z2018 71),(R (R Z6494 u28 28) u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4804 u12 12)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R Z5584 u93 93),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2259,(R Z6831 u88 88),Z2259,Z2259⟩,Z3445,(R Z4901 u12 12)⟩,⟨⟨Z1372,(R Z5687 u100 100),Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z7145,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801,Z5287⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5409,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R Z1813 u100 100),Z5854,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2864,(R Z7747 u28 28),Z2864,Z2864⟩,(R Z4570 u106 106)⟩,⟨⟨(R u1 Z825 1),(R (R Z5509 u93 93) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4824 u12 12) u93 93)⟩,⟨⟨Z1082,(R Z5614 u106 106),Z1082,Z1082⟩,⟨Z2336,(R Z6855 u31 31),Z2336,Z2336⟩,Z3563,Z5216⟩,⟨⟨Z1430,(R Z5755 u106 106),Z1430,Z1430⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7253 u28 28) u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3854,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5780 u106 106),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u116 Z2693 116),(R Z7465 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4002 u12 12) u100 100)⟩,⟨⟨Z450,Z5441,Z450,Z450⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R Z5996 u31 31),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z2941 57),Z7799,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4714⟩,⟨⟨Z899,(R (R Z5543 u93 93) u106 106),Z899,Z899⟩,⟨Z2196,(R Z6760 u75 75),Z2196,Z2196⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4861 u12 12) u106 106)⟩,⟨⟨(R u8 Z1202 8),Z5638,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2440,(R (R Z6902 u75 75) u80 80),Z2440,Z2440⟩,Z3651,Z5241⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5375 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5807,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7633 u28 28) u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4246⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5470 u106 106),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R u102 Z1963 102),(R Z6296 u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2961 121),(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R u84 Z945 84),(R Z5566 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2240 u75 75),(R Z6796 u28 28),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3327,(R Z4883 u12 12)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5673 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2486,(R Z7079 u80 80),Z2486,Z2486⟩,Z3756,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5394,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1720,Z5835,Z1720,Z1720⟩,⟨(R u126 Z2816 126),(R Z7723 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4462⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5491,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u71 Z2023 71),(R Z6532 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57),(R Z4810 u12 12)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5591 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2287,(R Z6836 u88 88),Z2287,Z2287⟩,Z3495,Z5200⟩,⟨⟨(R Z1391 u75 75),(R Z5693 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2535 121),Z7154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823,Z5292⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5415,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨(R Z2876 u127 127),(R Z7753 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4590⟩,⟨⟨(R u65 Z847 65),(R Z5514 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2121 121),Z6724,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u116 Z3115 116),(R Z4832 u12 12)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5619,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2345 u110 110),Z6859,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3570,Z5220⟩,⟨⟨(R u84 Z1434 84),(R Z5761 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2589 116),(R Z7273 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3861,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5350,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5786 u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7479 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4022 u12 12)⟩,⟨⟨Z469,(R Z5447 u100 100),Z469,Z469⟩,⟨(R u102 Z1902 102),Z6012,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7827,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4771 u12 12)⟩,⟨⟨(R u84 Z904 84),(R (R Z5547 u93 93) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2209,(R (R Z6782 u80 80) u88 88),Z2209,Z2209⟩,(R u126 Z3301 126),(R (R Z4865 u12 12) u106 106)⟩,⟨⟨(R u57 Z1248 57),Z5643,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2452 u127 127),(R Z6942 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3665,Z5245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5379 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2767,(R Z7656 u31 31),Z2767,Z2767⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z598 u80 80),Z5476,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6328 u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4792 u12 12)⟩,⟨⟨Z969,(R Z5573 u93 93),Z969,Z969⟩,⟨Z2244,Z6813,Z2244,Z2244⟩,Z3339,(R Z4890 u12 12)⟩,⟨⟨Z1336,(R Z5677 u100 100),Z1336,Z1336⟩,⟨(R (R Z2502 u80 80) u110 110),Z7106,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3775,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5399,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u102 Z1757 102),Z5841,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2827 63),(R (R Z7735 u28 28) u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4490 u100 100)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5496,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u8 Z2049 8),(R Z6568 u28 28),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u121 Z3048 121),(R (R (R Z4816 u12 12) u93 93) u106 106)⟩,⟨⟨(R Z1070 u93 93),(R Z5595 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6843 u28 28),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3519,Z5205⟩,⟨⟨(R u84 Z1422 84),(R Z5698 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2544 121),(R (R Z7197 u75 75) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3827,Z5296⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5425 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1823,Z5956,Z1823,Z1823⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7771 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4630⟩,⟨⟨Z859,(R Z5518 u93 93),Z859,Z859⟩,⟨(R u121 Z2128 121),(R Z6733 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4836 u12 12)⟩,⟨⟨(R Z1125 u88 88),Z5623,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6865,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3589,(R Z5227 u93 93)⟩,⟨⟨Z1439,(R Z5765 u106 106),Z1439,Z1439⟩,⟨Z2613,(R (R Z7439 u80 80) u88 88),Z2613,Z2613⟩,Z3866,(R Z5327 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5337 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5771 u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u116 Z2640 116),(R (R Z7448 u28 28) u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3882⟩,⟨⟨(R u65 Z418 65),Z5434,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1833,(R Z5970 u80 80),Z1833,Z1833⟩,⟨(R u116 Z2910 116),(R Z7781 u31 31),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4654⟩,⟨⟨Z882,(R (R Z5525 u93 93) u100 100),Z882,Z882⟩,⟨(R u46 Z2147 46),Z6743,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u126 Z3200 126),(R (R Z4843 u12 12) u100 100)⟩,⟨⟨(R u71 Z1169 71),Z5629,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u63 Z2413 63),Z6877,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5357 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5797,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7523 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u78 Z483 78),(R Z5452 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1923,Z6048,Z1923,Z1923⟩,(R u121 Z2954 121),(R Z4777 u12 12)⟩,⟨⟨Z909,(R Z5554 u93 93),Z909,Z909⟩,⟨Z2220,(R Z6787 u80 80),Z2220,Z2220⟩,(R u126 Z3306 126),(R Z4873 u12 12)⟩,⟨⟨(R u121 Z1276 121),Z5650,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2458 46),(R Z6993 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3708,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5386,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1698 65),Z5825,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R (R Z7701 u31 31) u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u78 Z632 78),Z5482,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u71 Z2012 71),Z6356,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57),(R Z4800 u12 12)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5579 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2253,Z6828,Z2253,Z2253⟩,Z3427,(R Z4896 u12 12)⟩,⟨⟨Z1355,(R Z5683 u100 100),Z1355,Z1355⟩,⟨(R u57 Z2509 57),(R Z7129 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784,Z5283⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5405,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1779,Z5848,Z1779,Z1779⟩,⟨Z2854,(R Z7741 u28 28),Z2854,Z2854⟩,(R Z4554 u106 106)⟩,⟨⟨(R u1 Z817 1),Z5503,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2086 57),(R Z6714 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3071,(R (R Z4821 u12 12) u93 93)⟩,⟨⟨Z1076,(R Z5611 u106 106),Z1076,Z1076⟩,⟨(R u46 Z2300 46),(R Z6849 u31 31),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3528,Z5213⟩,⟨⟨Z1427,(R Z5705 u100 100),Z1427,Z1427⟩,⟨Z2556,(R (R Z7249 u28 28) u75 75),Z2556,Z2556⟩,Z3835,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5776 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u116 Z2647 116),(R Z7461 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3886⟩,⟨⟨(R u65 Z431 65),Z5438,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1843 u52 52),(R Z5988 u88 88),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2928 u88 88),(R Z7791 u31 31),(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4702⟩,⟨⟨(R u84 Z894 84),(R (R Z5529 u93 93) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2160 u58 58),(R Z6756 u75 75),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3208 126),(R (R Z4847 u12 12) u100 100)⟩,⟨⟨(R u8 Z1196 8),Z5634,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2431,Z6889,Z2431,Z2431⟩,Z3617,Z5238⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5361 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1654 u88 88),Z5803,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4234⟩,⟨⟨Z587,(R Z5467 u106 106),Z587,Z587⟩,⟨(R u102 Z1957 102),Z6138,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2958 121),(R Z4781 u12 12)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5562 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z2237 u75 75),(R Z6792 u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3321,(R Z4879 u12 12)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5666 u100 100) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R Z7005 u31 31),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3722,(R Z5268 u106 106)⟩⟩,⟨⟨⟨Z247,Z5391,Z247,Z247⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7713 u88 88),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4430 u106 106)⟩,⟨⟨(R u78 Z684 78),Z5488,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u71 Z2019 71),(R (R Z6496 u28 28) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4806 u12 12)⟩,⟨⟨Z1023,(R (R Z5588 u100 100) u106 106),Z1023,Z1023⟩,⟨Z2274,(R Z6832 u88 88),Z2274,Z2274⟩,Z3446,Z5195⟩,⟨⟨(R Z1388 u75 75),(R Z5689 u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u57 Z2521 57),Z7147,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3803,Z5288⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5410,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2872 u127 127),(R Z7749 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4574 u106 106)⟩,⟨⟨(R u1 Z827 1),(R (R Z5511 u93 93) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2097 57),(R Z6720 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4826 u12 12) u100 100)⟩,⟨⟨Z1088,(R Z5615 u106 106),Z1088,Z1088⟩,⟨Z2339,Z6856,Z2339,Z2339⟩,Z3564,Z5217⟩,⟨⟨(R u84 Z1431 84),(R Z5756 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7254 u28 28) u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3858,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5347,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1584,(R Z5781 u106 106),Z1584,Z1584⟩,⟨(R u116 Z2694 116),(R Z7469 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4010 u12 12) u106 106)⟩,⟨⟨Z460,(R (R Z5444 u100 100) u106 106),Z460,Z460⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),Z6004,(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z2945 57),Z7808,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4722⟩,⟨⟨(R u84 Z901 84),(R (R Z5544 u93 93) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2198,(R Z6761 u75 75),Z2198,Z2198⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4862 u12 12) u106 106)⟩,⟨⟨Z1235,Z5639,Z1235,Z1235⟩,⟨(R Z2448 u127 127),(R (R Z6935 u80 80) u88 88),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3656,Z5242⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5376 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1663 1),Z5808,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,(R (R Z7643 u28 28) u31 31),Z2758,Z2758⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z5471 u106 106),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R u102 Z1966 102),(R (R Z6306 u80 80) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2962 121),(R (R Z4789 u12 12) u106 106)⟩,⟨⟨(R u84 Z947 84),(R Z5568 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2241 u75 75),Z6802,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3333,(R Z4885 u12 12)⟩,⟨⟨Z1317,(R Z5674 u100 100),Z1317,Z1317⟩,⟨Z2488,Z7095,Z2488,Z2488⟩,Z3757,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5395,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1726,Z5838,Z1726,Z1726⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7727 u88 88),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5492,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z2030,(R (R Z6534 u28 28) u31 31),Z2030,Z2030⟩,(R u57 Z3034 57),(R Z4811 u12 12)⟩,⟨⟨Z1053,(R Z5592 u100 100),Z1053,Z1053⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z6839 u28 28) u31 31),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3500,Z5201⟩,⟨⟨(R Z1392 u75 75),(R Z5694 u100 100),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2538 121),Z7155,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3824,Z5293⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5419 u93 93) u100 100),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨(R Z2877 u127 127),(R Z7759 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4594⟩,⟨⟨(R u65 Z849 65),(R Z5515 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3116,(R Z4833 u12 12)⟩,⟨⟨Z1110,Z5620,Z1110,Z1110⟩,⟨(R Z2346 u110 110),Z6860,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3572,(R Z5222 u93 93)⟩,⟨⟨(R u84 Z1435 84),(R Z5762 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2598 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3862,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5353 u100 100) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5789,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7480 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4026 u12 12)⟩,⟨⟨(R u78 Z472 78),(R Z5448 u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u102 Z1903 102),Z6014,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),Z7829,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4772 u12 12) u100 100)⟩,⟨⟨(R u84 Z905 84),(R (R Z5548 u93 93) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2210,(R (R Z6783 u28 28) u80 80),Z2210,Z2210⟩,(R u126 Z3302 126),(R (R Z4866 u12 12) u106 106)⟩,⟨⟨(R u57 Z1254 57),Z5644,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2453 u127 127),(R Z6949 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3668,(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5380 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1689 65),Z5819,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2769,(R Z7659 u31 31),Z2769,Z2769⟩,Z4350⟩,⟨⟨Z599,Z5477,Z599,Z599⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6332 u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4793 u12 12)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5574 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,Z3341,(R Z4891 u12 12)⟩,⟨⟨Z1337,(R Z5678 u100 100),Z1337,Z1337⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7120 u88 88),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3776,Z5278⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5400,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5843,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z2830 63),(R (R Z7736 u28 28) u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z745 71),Z5497,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z2058 102),(R Z6572 u31 31),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z3058 121),(R (R Z4817 u12 12) u93 93)⟩,⟨⟨Z1072,(R Z5596 u100 100),Z1072,Z1072⟩,⟨(R Z2293 u100 100),(R Z6844 u28 28),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3521,Z5206⟩,⟨⟨Z1423,(R Z5699 u100 100),Z1423,Z1423⟩,⟨(R u121 Z2547 121),(R Z7219 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3828,Z5299⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5427 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7772 u31 31),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4638⟩,⟨⟨Z864,(R Z5519 u93 93),Z864,Z864⟩,⟨(R u46 Z2137 46),(R Z6737 u88 88),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4839 u12 12) u100 100) u106 106)⟩,⟨⟨(R Z1126 u88 88),Z5625,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z6866,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3591,(R Z5228 u93 93)⟩,⟨⟨(R u84 Z1440 84),(R Z5766 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2632,(R (R Z7440 u80 80) u88 88),Z2632,Z2632⟩,Z3868,(R (R Z5328 u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5338 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5772 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2642 116),(R (R Z7449 u28 28) u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3883⟩,⟨⟨(R u65 Z421 65),Z5435,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1836,(R Z5972 u80 80),Z1836,Z1836⟩,⟨Z2912,(R Z7783 u31 31),Z2912,Z2912⟩,Z4662⟩,⟨⟨(R Z887 u20 20),(R (R Z5526 u93 93) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u46 Z2149 46),(R (R Z6749 u75 75) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3201 126),(R (R Z4844 u12 12) u100 100)⟩,⟨⟨(R u71 Z1171 71),Z5630,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6878,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3614,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5358 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5798,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7535 u31 31),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4214 u106 106)⟩,⟨⟨(R Z490 u106 106),(R Z5464 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u102 Z1951 102),Z6056,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2955 121),(R Z4778 u12 12)⟩,⟨⟨Z910,(R Z5556 u93 93),Z910,Z910⟩,⟨Z2221,(R Z6788 u80 80),Z2221,Z2221⟩,(R Z3315 u127 127),(R Z4874 u12 12)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5663 u100 100) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2459,(R Z6994 u28 28),Z2459,Z2459⟩,Z3713,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5387,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7705 u88 88),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4410 u93 93)⟩,⟨⟨Z638,Z5483,Z638,Z638⟩,⟨(R u71 Z2013 71),(R Z6360 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57),(R (R Z4801 u12 12) u100 100)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5581 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2254,(R (R Z6829 u28 28) u88 88),Z2254,Z2254⟩,Z3430,(R Z4898 u12 12)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R Z5684 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),(R Z7130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787,Z5285⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5406,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5850,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2855,(R Z7743 u28 28),Z2855,Z2855⟩,(R Z4558 u106 106)⟩,⟨⟨(R u1 Z819 1),Z5504,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u57 Z2089 57),(R Z6716 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4822 u12 12) u93 93)⟩,⟨⟨Z1077,(R Z5612 u106 106),Z1077,Z1077⟩,⟨(R u46 Z2302 46),(R Z6851 u31 31),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3530,Z5214⟩,⟨⟨(R u84 Z1428 84),(R Z5753 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,(R (R Z7250 u28 28) u75 75),Z2560,Z2560⟩,Z3837,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u126 Z1544 126),(R Z5777 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2649 116),(R Z7463 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z3986 u12 12)⟩,⟨⟨(R Z436 u75 75),Z5439,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1844 u52 52),(R Z5990 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2939 57),(R Z7793 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4704⟩,⟨⟨Z895,(R (R Z5530 u93 93) u100 100),Z895,Z895⟩,⟨Z2189,(R Z6757 u75 75),Z2189,Z2189⟩,(R u126 (R Z3210 u110 110) 126),(R (R Z4859 u12 12) u106 106)⟩,⟨⟨Z1197,Z5635,Z1197,Z1197⟩,⟨Z2434,(R Z6890 u88 88),Z2434,Z2434⟩,Z3619,Z5239⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5373 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5804,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7608,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4238⟩,⟨⟨Z588,(R Z5468 u106 106),Z588,Z588⟩,⟨(R u102 Z1960 102),(R Z6202 u75 75),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u121 Z2959 121),(R Z4782 u12 12)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5563 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z2238 u75 75),Z6794,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3323,(R Z4880 u12 12)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5669 u100 100) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2479 u64 64),(R Z7045 u75 75),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3742,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z5392,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1706,Z5832,Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z7714 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4434⟩,⟨⟨(R u78 Z686 78),Z5489,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u71 Z2021 71),(R Z6506 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4807 u12 12)⟩,⟨⟨Z1032,(R Z5589 u100 100),Z1032,Z1032⟩,⟨Z2275,(R Z6834 u88 88),Z2275,Z2275⟩,Z3488,(R Z5196 u100 100)⟩,⟨⟨Z1389,(R Z5690 u100 100),Z1389,Z1389⟩,⟨(R u57 Z2524 57),Z7148,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3805,Z5289⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5412,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2873 u127 127),(R Z7750 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4578 u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5512 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2099 57),(R Z6721 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u116 Z3105 116),(R (R Z4828 u12 12) u106 106)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5617,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2342 u110 110),Z6857,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3566,Z5218⟩,⟨⟨Z1432,(R Z5758 u106 106),Z1432,Z1432⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7267 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3859,(R Z5317 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1585,(R Z5783 u106 106),Z1585,Z1585⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7470 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4014 u12 12)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5445 u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u102 Z1899 102),Z6008,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),Z7814,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4769 u12 12)⟩,⟨⟨(R u84 Z902 84),(R (R Z5545 u93 93) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2202,(R Z6779 u80 80),Z2202,Z2202⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4863 u12 12) u106 106)⟩,⟨⟨(R u57 Z1239 57),Z5640,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2450 u127 127),(R (R Z6936 u28 28) u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3658,Z5243⟩⟩,⟨⟨⟨Z87,(R Z5377 u106 106),Z87,Z87⟩,⟨(R u1 Z1668 1),Z5809,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2761,(R Z7644 u28 28),Z2761,Z2761⟩,Z4286⟩,⟨⟨(R Z596 u75 75),Z5474,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u102 Z1969 102),(R (R Z6308 u80 80) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2963 121),(R Z4790 u12 12)⟩,⟨⟨(R u84 Z948 84),(R Z5569 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,Z3335,(R Z4887 u12 12)⟩,⟨⟨Z1325,(R Z5675 u100 100),Z1325,Z1325⟩,⟨Z2497,(R Z7096 u88 88),Z2497,Z2497⟩,Z3762,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5397,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1732,Z5839,Z1732,Z1732⟩,⟨Z2825,(R (R Z7733 u28 28) u31 31),Z2825,Z2825⟩,(R Z4478 u100 100)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5494,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z2047,(R (R Z6536 u28 28) u31 31),Z2047,Z2047⟩,(R u121 Z3046 121),(R (R Z4813 u12 12) u93 93)⟩,⟨⟨Z1056,(R Z5593 u100 100),Z1056,Z1056⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6840 u28 28),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3505,Z5202⟩,⟨⟨(R Z1393 u75 75),(R Z5695 u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2541 121),(R (R Z7178 u28 28) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3825,Z5294⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5421 u93 93) u106 106),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨Z2878,(R Z7763 u28 28),Z2878,Z2878⟩,Z4610⟩,⟨⟨(R u65 Z854 65),(R Z5516 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2125 121),Z6726,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z3117 116),(R Z4834 u12 12)⟩,⟨⟨(R Z1123 u88 88),Z5621,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6862,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3575,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u84 Z1437 84),(R Z5763 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2602 116),(R (R Z7436 u80 80) u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3863,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5354 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1604 u127 127),Z5791,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2703 116),(R Z7502 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4030 u12 12)⟩,⟨⟨(R u78 Z477 78),(R Z5449 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u102 Z1905 102),Z6016,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2951 121),Z7843,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4774 u12 12) u106 106)⟩,⟨⟨(R u84 Z906 84),(R (R Z5549 u93 93) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2213,(R (R Z6784 u31 31) u80 80),Z2213,Z2213⟩,(R u126 Z3303 126),(R Z4869 u12 12)⟩,⟨⟨(R u121 Z1265 121),Z5645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3670,(R Z5249 u100 100)⟩⟩,⟨⟨⟨Z141,Z5383,Z141,Z141⟩,⟨(R u65 Z1692 65),Z5820,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2770,(R (R (R Z7688 u28 28) u31 31) u88 88),Z2770,Z2770⟩,Z4364⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),Z5478,(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6334 u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4794 u12 12)⟩,⟨⟨(R u84 Z1004 84),(R Z5575 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2247,(R Z6818 u88 88),Z2247,Z2247⟩,Z3417,(R Z4892 u12 12)⟩,⟨⟨Z1339,(R Z5680 u100 100),Z1339,Z1339⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7121 u88 88),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3778,Z5279⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5401,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1765,Z5844,Z1765,Z1765⟩,⟨(R u63 Z2836 63),(R (R Z7737 u28 28) u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4498 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5499,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z2070 102),Z6614,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z3059 121),(R (R Z4818 u12 12) u93 93)⟩,⟨⟨(R Z1073 u93 93),(R Z5608 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6845 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3522,(R Z5208 u93 93)⟩,⟨⟨Z1424,(R Z5700 u100 100),Z1424,Z1424⟩,⟨(R u121 Z2548 121),(R (R Z7241 u75 75) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829,Z5300⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5429 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1827,Z5960,Z1827,Z1827⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7775 u31 31),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4642⟩,⟨⟨Z869,(R (R (R Z5522 u93 93) u100 100) u106 106),Z869,Z869⟩,⟨(R u46 Z2141 46),(R Z6738 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3195 126),(R (R Z4840 u12 12) u100 100)⟩,⟨⟨Z1127,Z5626,Z1127,Z1127⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,Z3593,(R Z5229 u93 93)⟩,⟨⟨Z1443,(R Z5768 u106 106),Z1443,Z1443⟩,⟨(R Z2634 u52 52),(R (R (R Z7444 u28 28) u31 31) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875,(R (R Z5330 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5340 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1539 126),(R Z5774 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2644 116),(R (R Z7450 u28 28) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3884⟩,⟨⟨(R u65 Z422 65),Z5436,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1839 u52 52),Z5980,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2916 116),(R Z7787 u31 31),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4666⟩,⟨⟨(R u84 Z891 84),(R (R Z5527 u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2151,(R (R Z6753 u75 75) u88 88),Z2151,Z2151⟩,(R u126 Z3203 126),(R (R Z4845 u12 12) u100 100)⟩,⟨⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2428,Z6880,Z2428,Z2428⟩,Z3615,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5359 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1633,Z5800,Z1633,Z1633⟩,⟨Z2719,(R (R Z7578 u28 28) u88 88),Z2719,Z2719⟩,Z4218⟩,⟨⟨Z509,(R Z5465 u106 106),Z509,Z509⟩,⟨(R u102 Z1953 102),(R Z6062 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u121 Z2956 121),(R Z4779 u12 12)⟩,⟨⟨Z915,(R Z5559 u93 93),Z915,Z915⟩,⟨Z2223,(R Z6789 u80 80),Z2223,Z2223⟩,Z3317,(R Z4876 u12 12)⟩,⟨⟨(R Z1282 u93 93),(R (R Z5664 u100 100) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2461,(R Z6997 u28 28),Z2461,Z2461⟩,Z3716,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5388,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1701 65),Z5828,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),(R Z7707 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4412 u93 93)⟩,⟨⟨(R Z651 u93 93),Z5485,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u71 Z2016 71),(R Z6456 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57),(R (R Z4803 u12 12) u106 106)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5582 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2256,(R (R Z6830 u31 31) u88 88),Z2256,Z2256⟩,Z3443,(R Z4899 u12 12)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R Z5685 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2516 57),(R Z7132 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789,Z5286⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5408,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1805,Z5853,Z1805,Z1805⟩,⟨Z2863,(R Z7745 u28 28),Z2863,Z2863⟩,(R Z4562 u106 106)⟩,⟨⟨(R u1 Z823 1),Z5506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2093 57),Z6717,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4823 u12 12) u93 93)⟩,⟨⟨Z1079,(R Z5613 u106 106),Z1079,Z1079⟩,⟨Z2310,(R Z6852 u31 31),Z2310,Z2310⟩,Z3531,Z5215⟩,⟨⟨(R u84 Z1429 84),(R Z5754 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7251 u28 28) u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3841,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5345,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5779 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2665,(R Z7464 u80 80),Z2665,Z2665⟩,(R (R Z3994 u12 12) u93 93)⟩,⟨⟨Z440,Z5440,Z440,Z440⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7798,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4710⟩,⟨⟨Z897,(R (R Z5542 u93 93) u106 106),Z897,Z897⟩,⟨Z2194,(R Z6759 u75 75),Z2194,Z2194⟩,(R u63 Z3228 63),(R (R Z4860 u12 12) u106 106)⟩,⟨⟨(R u8 Z1198 8),Z5636,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2438,(R Z6891 u28 28),Z2438,Z2438⟩,Z3620,Z5240⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5374 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5805,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7623,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4242⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5469 u106 106),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u102 Z1962 102),(R Z6236 u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2960 121),(R Z4786 u12 12)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5564 u93 93),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z2239 u75 75),(R Z6795 u88 88),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3325,(R Z4881 u12 12)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z5670 u100 100) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2485,(R Z7077 u80 80),Z2485,Z2485⟩,Z3752,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z5393,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7715 u88 88),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4454⟩,⟨⟨(R u78 Z695 78),Z5490,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u71 Z2022 71),(R Z6518 u88 88),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57),(R Z4809 u12 12)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5590 u100 100),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2278,(R Z6835 u88 88),Z2278,Z2278⟩,Z3491,(R Z5198 u106 106)⟩,⟨⟨(R Z1390 u75 75),(R Z5691 u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u57 Z2525 57),Z7153,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3806,Z5290⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5413,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1816 u100 100),Z5858,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2875 u127 127),(R Z7751 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4582 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5513 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2105,Z6723,Z2105,Z2105⟩,(R u116 Z3106 116),(R Z4829 u12 12)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5618,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2344 u110 110),Z6858,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3568,Z5219⟩,⟨⟨Z1433,(R Z5759 u106 106),Z1433,Z1433⟩,⟨(R u116 Z2587 116),(R Z7271 u75 75),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3860,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5349,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5784 u106 106),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2697 116),(R Z7471 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4018 u12 12)⟩,⟨⟨(R u78 Z467 78),(R Z5446 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u102 Z1900 102),Z6010,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),Z7823,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4770 u12 12) u93 93)⟩,⟨⟨(R u84 Z903 84),(R (R Z5546 u93 93) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2207,(R Z6780 u80 80),Z2207,Z2207⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4864 u12 12) u106 106)⟩,⟨⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2451 u127 127),(R Z6940 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663,Z5244⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5378 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z1669 1),Z5817,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2766,(R Z7651 u28 28),Z2766,Z2766⟩,Z4308⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z5475,(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6310 u28 28) u80 80),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2964 121),(R Z4791 u12 12)⟩,⟨⟨(R u84 Z952 84),(R Z5570 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2243,Z6810,Z2243,Z2243⟩,Z3337,(R Z4889 u12 12)⟩,⟨⟨Z1328,(R Z5676 u100 100),Z1328,Z1328⟩,⟨(R Z2501 u110 110),Z7101,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3763,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5398,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u102 Z1744 102),Z5840,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2826,(R (R Z7734 u28 28) u31 31),Z2826,Z2826⟩,(R Z4486 u100 100)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5495,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u8 Z2048 8),(R Z6554 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u121 Z3047 121),(R (R (R Z4814 u12 12) u93 93) u100 100)⟩,⟨⟨Z1062,(R Z5594 u100 100),Z1062,Z1062⟩,⟨(R Z2291 u106 106),(R Z6841 u28 28),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3506,Z5203⟩,⟨⟨Z1421,(R Z5696 u100 100),Z1421,Z1421⟩,⟨(R u121 Z2542 121),(R (R Z7194 u75 75) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3826,Z5295⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5424 u93 93),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨Z2888,(R Z7769 u31 31),Z2888,Z2888⟩,Z4614⟩,⟨⟨(R u65 Z856 65),(R Z5517 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z6731 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3120,(R Z4835 u12 12)⟩,⟨⟨(R Z1124 u88 88),Z5622,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6864,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3579,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨(R u84 Z1438 84),(R Z5764 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2611,(R (R Z7437 u80 80) u88 88),Z2611,Z2611⟩,Z3864,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5355 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5794,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7512 u28 28) u88 88),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R Z4042 u12 12)⟩,⟨⟨(R u78 Z478 78),(R Z5450 u100 100),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1911,Z6020,Z1911,Z1911⟩,⟨(R u121 Z2952 121),Z7845,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4775 u12 12)⟩,⟨⟨Z907,(R Z5552 u93 93),Z907,Z907⟩,⟨Z2216,(R Z6785 u80 80),Z2216,Z2216⟩,(R u126 Z3304 126),(R Z4870 u12 12)⟩,⟨⟨(R u121 Z1270 121),Z5647,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2455 46),(R (R Z6982 u28 28) u88 88),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3697,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5384,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2771,(R (R Z7692 u28 28) u88 88),Z2771,Z2771⟩,(R Z4370 u93 93)⟩,⟨⟨(R u78 Z626 78),Z5479,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u71 Z2007 71),(R Z6340 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018,(R Z4796 u12 12)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5577 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2248,(R Z6820 u31 31),Z2248,Z2248⟩,Z3422,(R Z4894 u12 12)⟩,⟨⟨Z1340,(R Z5681 u100 100),Z1340,Z1340⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7127 u88 88),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3780,Z5280⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5403,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1767,Z5845,Z1767,Z1767⟩,⟨(R (R Z2848 u23 23) u39 39),(R (R Z7738 u28 28) u31 31),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4502 u100 100)⟩,⟨⟨(R u71 Z751 71),Z5500,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6642,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u121 Z3060 121),(R (R Z4819 u12 12) u93 93)⟩,⟨⟨(R Z1074 u93 93),(R Z5609 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,Z3524,(R Z5210 u100 100)⟩,⟨⟨(R u84 Z1425 84),(R Z5702 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R (R Z7244 u75 75) u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830,Z5301⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5431 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1829,(R Z5964 u75 75),Z1829,Z1829⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7777 u31 31),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4644⟩,⟨⟨Z871,(R (R Z5523 u93 93) u100 100),Z871,Z871⟩,⟨(R u46 Z2143 46),Z6740,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3197 126),(R (R Z4841 u12 12) u100 100)⟩,⟨⟨(R Z1128 u88 88),Z5627,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u63 Z2404 63),Z6874,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3594,(R Z5230 u93 93)⟩,⟨⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5769 u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2635 u52 52),(R (R Z7445 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3880,(R Z5332 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23972 ok23972)
