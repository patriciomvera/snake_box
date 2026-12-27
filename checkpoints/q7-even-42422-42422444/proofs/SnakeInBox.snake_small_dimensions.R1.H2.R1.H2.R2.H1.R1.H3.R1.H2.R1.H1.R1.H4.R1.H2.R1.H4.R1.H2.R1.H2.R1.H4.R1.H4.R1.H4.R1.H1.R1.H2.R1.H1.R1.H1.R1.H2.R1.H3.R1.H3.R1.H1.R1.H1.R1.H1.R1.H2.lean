import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25343 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165768) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1035940071595622476) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101272277) (lf 8191291208715307974694) (lf 15101272277) (lf 15101272277)) (lf 3383707)) (node (node (lf 80999653353768227677749252) (lf 1035922479141044268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148162708) (lf 1130488178797658132) (lf 12148162708) (lf 12148162708)) (lf 15638257833) (lf 126452897726518)) (node (node (lf 954862087519248530) (lf 102261292744758) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1468220762757857346) (lf 1130522265537675312) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 7986798679) (lf 1035913683047514136)) (node (node (lf 2617548835) (lf 8486421110491804434490) (lf 2617548835) (lf 2617548835)) (node (lf 16040714443) (lf 7969903241739952013320) (lf 16040714443) (lf 16040714443)) (lf 3309867) (lf 7114358808))) (node (node (node (lf 1597575) (lf 1035945573314510934) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 1080981566769725526) (lf 11745452199) (lf 11745452199)) (lf 69825364451415) (lf 123154362794008)) (node (node (lf 1187979) (lf 963869282075590708) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629402) (lf 1130514567211335702) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 630829) (lf 112159246352456)) (node (node (lf 1677910025) (lf 7114129462) (lf 1677910025) (lf 1677910025)) (node (lf 48933703852041) (lf 1130522267282505802) (lf 48933703852041) (lf 48933703852041)) (lf 1720444884563640382) (lf 98959670804504)) (node (node (lf 99517413499043) (lf 1080966173606936634) (lf 99517413499043) (lf 99517413499043)) (node (lf 1080987069898670284) (lf 7674611223571009454092) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3178821) (lf 85769021095964))) (node (node (node (lf 9463472261) (lf 7896017206044386557996) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 8456585316) (lf 106114751783085) (lf 106114751783085)) (lf 15101321437) (lf 116559507939412)) (node (node (lf 5436219409) (lf 98963160629300) (lf 5436219409) (lf 5436219409)) (node (lf 105565935583406) (lf 1130534358689366042) (lf 105565935583406) (lf 105565935583406)) (lf 1080995317645164718) (lf 1080980467862077524)) (node (node (lf 85232590957989897410068490) (lf 116556688949302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 113263322349706) (lf 7674476113383164837896) (lf 113263322349706) (lf 113263322349706)) (lf 3293449) (lf 6711328792)) (node (node (lf 1035920284480454790) (lf 1080969472141819968) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1531270608053633044) (lf 7453232285785140805654) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391829) (lf 98967321608244))) (node (node (node (lf 1188989885118226436) (lf 8486340038001930223660) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8855234388183685070992) (lf 1130517864806744072) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449944167) (lf 94567060422700)) (node (node (lf 12013707411) (lf 1008905279289163828) (lf 12013707411) (lf 12013707411)) (node (lf 55531042021443) (lf 1130525563401519142) (lf 55531042021443) (lf 55531042021443)) (lf 974931) (lf 123154362826848)) (node (node (lf 990878240020267148) (lf 126450951569462) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990906280989720716) (lf 7969732104954111623176) (lf 990906280989720716) (lf 990906280989720716)) (lf 3277079) (lf 1035944469373550616)) (node (node (lf 1044931881915957384) (lf 8456454216) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9076798002144061571222) (lf 7674755344256643710998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490145) (lf 11275321398)))) (node (node (node (node (lf 286739) (lf 11275321416) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 112158642618444) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558297154224275482) (lf 7969876242132420296752) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 9060286475)) (node (node (lf 112711552868493) (lf 94565114347564) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309031) (lf 1130507970007253012) (lf 4228309031) (lf 4228309031)) (lf 7449960491) (lf 102263910334522)) (node (node (lf 47832447000599) (lf 102263037575222) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468229559387799618) (lf 1130514569895690302) (lf 1468229559387799618) (lf 1468229559387799618)) (lf 2023639) (lf 11274879000)) (node (node (lf 11476967587) (lf 963872583295090746) (lf 11476967587) (lf 11476967587)) (node (lf 53331750395977) (lf 8191327221019652587528) (lf 53331750395977) (lf 53331750395977)) (lf 3309873) (lf 8456585240))) (node (node (node (lf 1335443) (lf 1035951070872649824) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 126452293746778) (lf 16040452263) (lf 16040452263)) (lf 105785658223678075989245982) (lf 9060728856)) (node (node (lf 1433739) (lf 98963160481844) (lf 1433739) (lf 1433739)) (node (lf 1126004372998078618) (lf 1130534358420930582) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 69826572574823) (lf 123154362794056)) (node (node (lf 5972893717) (lf 1008918473160097846) (lf 5972893717) (lf 5972893717)) (node (lf 58829979639883) (lf 1130522267685158992) (lf 58829979639883) (lf 58829979639883)) (lf 3195139) (lf 1008905279020367896)) (node (node (lf 6641602578041397330052) (lf 8855355995265201438784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1080987069898653840) (lf 7453160227091591118868) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293511) (lf 1035913683316555804))) (node (node (node (lf 10000375941) (lf 864785690750533676) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 131949851967594) (lf 132504104607919) (lf 132504104607919)) (lf 123709890961617) (lf 126455112589414)) (node (node (lf 14026940557) (lf 8486457135990288580660) (lf 14026940557) (lf 14026940557)) (node (lf 4362592305) (lf 1130507971080994852) (lf 4362592305) (lf 4362592305)) (lf 62129856913489) (lf 1035945568885194763)) (node (node (lf 102264984453258) (lf 117656200593462) (lf 102264984453258) (lf 102264984453258)) (node (lf 44535388921869) (lf 7231790284410349322248) (lf 44535388921869) (lf 44535388921869)) (lf 3244301) (lf 102260621656088)) (node (node (lf 92919941079177) (lf 112156897542216) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307415701) (lf 8191120063133374562326) (lf 119311307415701) (lf 119311307415701)) (lf 3359063) (lf 102265856147510))) (node (node (node (lf 756683911430455428) (lf 864785693569187884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959873587) (lf 1130488178260787212) (lf 3959873587) (lf 3959873587)) (lf 131407277777123) (lf 94567329153068)) (node (node (lf 29139004497941) (lf 98963160858676) (lf 29139004497941) (lf 29139004497941)) (node (lf 55531042086981) (lf 1130507971483648042) (lf 55531042086981) (lf 55531042086981)) (lf 2023635) (lf 123154363039840)) (node (node (lf 4228112407) (lf 8456585270) (lf 4228112407) (lf 4228112407)) (node (lf 6376005711) (lf 7969741112153366380552) (lf 6376005711) (lf 6376005711)) (lf 3293467) (lf 117654455762968)) (node (node (lf 10994520700901422022666) (lf 1080990361923141704) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1777753) (lf 8781650060673777647638) (lf 1777753) (lf 1777753)) (lf 3285391) (lf 1035930180151722042)))) (node (node (node (node (lf 1106053) (lf 1008918477992099916) (lf 1106053) (lf 1106053)) (node (lf 96768634470564) (lf 1035945568885227606) (lf 96768634470564) (lf 96768634470564)) (node (lf 14832804045) (lf 8191327254005001420868) (lf 14832804045) (lf 14832804045)) (lf 98965106622488)) (node (node (lf 7527046280383705464964) (lf 8855473077860397006892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362526773) (lf 1130534358286712852) (lf 4362526773) (lf 4362526773)) (lf 876645) (lf 102263910547514)) (node (node (lf 10256777044239291965458) (lf 1008911876090232886) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4899512329) (lf 1130531062570352702) (lf 4899512329) (lf 4899512329)) (lf 2015448) (lf 126455112319000)) (node (node (lf 12013854883) (lf 1080966172667232314) (lf 12013854883) (lf 12013854883)) (node (lf 53331750363153) (lf 7231790286609372577804) (lf 53331750363153) (lf 53331750363153)) (lf 3227961) (lf 7527082315773431414812))) (node (node (node (lf 1089541) (lf 131952670539876) (lf 1089541) (lf 1089541)) (node (lf 62126769446957) (lf 1035951066443448416) (lf 62126769446957) (lf 62126769446957)) (lf 15034212558) (lf 954848891969896476)) (node (node (lf 1695919) (lf 864790089333997620) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 1130500273828397082) (lf 69823350956091) (lf 69823350956091)) (lf 69826438291535) (lf 131950455947336)) (node (node (lf 50029725442067) (lf 1080976068271767606) (lf 50029725442067) (lf 50029725442067)) (node (lf 99740291233317385855918090) (lf 1130531064315183192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3285391) (lf 1080962874132037656)) (node (node (lf 810742502202318980) (lf 8486457142587358347328) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107619411) (lf 7453367392674450538516) (lf 6107619411) (lf 6107619411)) (lf 3244363) (lf 1080949680932519964))) (node (node (node (lf 13221666949) (lf 94564711317548) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 1130488177992351752) (lf 106114751766673) (lf 106114751766673)) (lf 1013431976714764496) (lf 131952670728304)) (node (node (lf 1450129) (lf 963869283015376948) (lf 1450129) (lf 1450129)) (node (lf 565315) (lf 1130534359360454692) (lf 565315) (lf 565315)) (lf 132507192074449) (lf 123154631229530)) (node (node (lf 10537361557) (lf 131948912263222) (lf 10537361557) (lf 10537361557)) (node (lf 114912724082829) (lf 7010438362724686807048) (lf 114912724082829) (lf 114912724082829)) (lf 3244303) (lf 1035933474257109016)) (node (node (lf 128104447402121) (lf 116554944118856) (lf 128104447402121) (lf 128104447402121)) (node (lf 990909030104334484) (lf 8191210135125922136086) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391835) (lf 116559507521590))) (node (node (node (lf 352267) (lf 918828888695078956) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 1130500272888872972) (lf 12550840499) (lf 12550840499)) (lf 1071984270166999206) (lf 963869285632622644)) (node (node (lf 83417800140907063963435012) (lf 1035926878798266420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 116561924366530) (lf 1130522265135022122) (lf 116561924366530) (lf 116561924366530)) (lf 2056371) (lf 131950455947364)) (node (node (lf 15100780689) (lf 8855301948771138011194) (lf 15100780689) (lf 15100780689)) (node (lf 7449731147) (lf 7969849198544423469064) (lf 7449731147) (lf 7449731147)) (lf 3162407) (lf 123151745499160)) (node (node (lf 783720904639398026) (lf 963882476483821644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287348809) (lf 7969930278730879074340) (lf 53332287348809) (lf 53332287348809)) (lf 3424627) (lf 105564391292992)))) (node (node (node (node (lf 1597573) (lf 1008922876038611028) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 1035945568885309526) (lf 11879702699) (lf 11879702699)) (node (lf 1826911) (lf 8781650096957661364312) (lf 1826911) (lf 1826911)) (lf 116557292929048)) (node (node (lf 253969) (lf 1080958477025542188) (lf 253969) (lf 253969)) (node (lf 1405158271735988248) (lf 1130496975025029142) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 925773) (lf 105562176782400)) (node (node (lf 117657878806662) (lf 105561572507702) (lf 117657878806662) (lf 117657878806662)) (node (lf 7047159881) (lf 1130525565414785092) (lf 7047159881) (lf 7047159881)) (lf 2056413) (lf 94564711235608)) (node (node (lf 1351717) (lf 8855473085556978401338) (lf 1351717) (lf 1351717)) (node (lf 101553901350691461298454544) (lf 7453160222693544607756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277119) (lf 85768618295324))) (node (node (node (lf 4630585349) (lf 131952670539882) (lf 4630585349) (lf 4630585349)) (node (lf 1369155862660481040) (lf 126450951569508) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1585320401457315920) (lf 11275395126)) (node (node (lf 3288473613) (lf 864790091615698996) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935570974) (lf 1130517866014703642) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 132507192058063) (lf 112159514984524)) (node (node (lf 85231410240267290920763402) (lf 116554944118838) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 927853687049044106) (lf 1130534363923857512) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178761) (lf 112155286749208)) (node (node (lf 161635054829607) (lf 1035933474257322048) (lf 161635054829607) (lf 161635054829607)) (node (lf 14430134467) (lf 8781650059574266019860) (lf 14430134467) (lf 14430134467)) (lf 3211601) (lf 94569275146284))) (node (node (node (lf 1368199) (lf 94566456148012) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 1130500272620437512) (lf 132504104607913) (lf 132504104607913)) (lf 15504007331) (lf 918828891312324652)) (node (node (lf 1812111379) (lf 98962758123572) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 1130511269750145062) (lf 14161584323) (lf 14161584323)) (lf 132507124957392) (lf 9329000538)) (node (node (lf 10537312397) (lf 126450683117622) (lf 10537312397) (lf 10537312397)) (node (lf 990906280989769924) (lf 8191029983444245594120) (lf 990906280989769924) (lf 990906280989769924)) (lf 3195157) (lf 6711476248)) (node (node (lf 128104984289417) (lf 117656200593480) (lf 128104984289417) (lf 128104984289417)) (node (lf 103367511432038939215151126) (lf 7674728322658879438870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163) (lf 11275108406))) (node (node (node (lf 1400971) (lf 963864884968865836) (lf 1400971) (lf 1400971)) (node (lf 3557187621) (lf 1130525561656688652) (lf 3557187621) (lf 3557187621)) (lf 1908841) (lf 9328869430)) (node (node (lf 117110136348821) (lf 864793387331960886) (lf 117110136348821) (lf 117110136348821)) (node (lf 954875284410613892) (lf 1130507971886301232) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023543) (lf 126452293746699)) (node (node (lf 15033663632) (lf 1035930175722291258) (lf 15033663632) (lf 15033663632)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (lf 3309863) (lf 131948912263192)) (node (node (lf 1417261) (lf 1035940071327170636) (lf 1417261) (lf 1417261)) (node (lf 48933972287513) (lf 8560145025396877279270) (lf 48933972287513) (lf 48933972287513)) (lf 3187075) (lf 105564391424064))))) (node (node (node (node (node (lf 286725) (lf 11275026504) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 8855473095452583051340) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159866687700) (lf 8191327237512327004198) (lf 123159866687700) (lf 123159866687700)) (lf 3441023)) (node (node (lf 81000833945388945089052676) (lf 94565114265644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517749035156) (lf 1130494775867523092) (lf 99517749035156) (lf 99517749035156)) (lf 16175145129) (lf 131950455947318)) (node (node (lf 954862087049461892) (lf 1035930175722176566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1468229558850879554) (lf 1130525564072607792) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 7986798647) (lf 98967321215000)) (node (node (lf 2885984291) (lf 918836585679126586) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 7969930263337716285448) (lf 16040845519) (lf 16040845519)) (lf 3178801) (lf 131948912345112))) (node (node (node (lf 1204363) (lf 126455112319066) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1080987063388209242) (lf 12819226795) (lf 12819226795)) (lf 69825364451407) (lf 9060515864)) (node (node (lf 1187975) (lf 1008905279020384308) (lf 1187975) (lf 1187975)) (node (lf 1414164371814563866) (lf 1130517865746268182) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1957999) (lf 116557292929096)) (node (node (lf 48929945346057) (lf 954875276826345526) (lf 48929945346057) (lf 48929945346057)) (node (lf 1663051) (lf 1130525565817438282) (lf 1663051) (lf 1663051)) (lf 1720444884563509310) (lf 864790088797028376)) (node (node (lf 99517413531813) (lf 954868679756546112) (lf 99517413531813) (lf 99517413531813)) (node (lf 1008921229322190992) (lf 7674728317161321299980) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162439) (lf 8486457122796149047324))) (node (node (node (lf 10000343173) (lf 8486313016404165951532) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 1080990361923174502) (lf 132503030849709) (lf 132503030849709)) (lf 123710025179345) (lf 117659019567190)) (node (node (lf 9731940489) (lf 98964502806580) (lf 9731940489) (lf 9731940489)) (node (lf 12886466734) (lf 1130494776941264932) (lf 12886466734) (lf 12886466734)) (lf 131407076245678) (lf 117656804606038)) (node (node (lf 85772310036618) (lf 117653784674358) (lf 85772310036618) (lf 85772310036618)) (node (lf 1679437) (lf 5534689829625983565832) (lf 1679437) (lf 1679437)) (lf 3326217) (lf 126450682740760)) (node (node (lf 1035923583082487942) (lf 954875276826345544) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119311307530389) (lf 8191102048734865047574) (lf 119311307530389) (lf 119311307530389)) (lf 3424597) (lf 1035926881616838708))) (node (node (node (lf 1188989885655154697) (lf 837764095804915756) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8855301943827497287824) (lf 1130525561388253192) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 61029942616103) (lf 94567328858156)) (node (node (lf 14161191059) (lf 8486511179185817124916) (lf 14161191059) (lf 14161191059)) (node (lf 46734412161093) (lf 1130531060959739942) (lf 46734412161093) (lf 46734412161093)) (lf 1666396739890462770) (lf 1035951068658057312)) (node (node (lf 2080595991) (lf 1080990361923141686) (lf 2080595991) (lf 2080595991)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (lf 3293463) (lf 1080980466318344216)) (node (node (lf 1044931881915941000) (lf 123153758814280) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1108004270019068054) (lf 8191291199919214952470) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3514795) (lf 864793394311331898)))) (node (node (node (node (lf 548883) (lf 954875282463555660) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 8486466160781729382484) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305045) (lf 7969930296323065118788) (lf 15101305045) (lf 15101305045)) (lf 85770966892568)) (node (node (lf 112711552966797) (lf 1080958476085919788) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309015) (lf 1130514567077117972) (lf 4228309015) (lf 4228309015)) (lf 7181262891) (lf 1035930177937129530)) (node (node (lf 10256632915856673923090) (lf 918839882200645686) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 5436416069) (lf 1130517868430622782) (lf 5436416069) (lf 5436416069)) (lf 16577781975) (lf 117659019165720)) (node (node (lf 12013838499) (lf 1008908577555562554) (lf 12013838499) (lf 12013838499)) (node (lf 62127843418185) (lf 8560262102494514708488) (lf 62127843418185) (lf 62127843418185)) (lf 3326257) (lf 92369446158364))) (node (node (node (lf 1597587) (lf 123156577468512) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 131948912394330) (lf 16040583343) (lf 16040583343)) (lf 123710025162959) (lf 9329164312)) (node (node (lf 1695883) (lf 1080962874132054068) (lf 1695883) (lf 1695883)) (node (lf 1126002723126591642) (lf 1130493676758532122) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 69826572574799) (lf 123154631229512)) (node (node (lf 5972893705) (lf 112156897542198) (lf 5972893705) (lf 5972893705)) (node (lf 58829979607107) (lf 1130525566220091472) (lf 58829979607107) (lf 58829979607107)) (lf 3219847) (lf 98962757812248)) (node (node (lf 810742502202319010) (lf 7896161332227578953792) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5839167571) (lf 7674521155976508391444) (lf 5839167571) (lf 5839167571)) (lf 3342663) (lf 8855473069064303984668))) (node (node (node (lf 11074117765) (lf 94562832269356) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766697) (lf 1130480481410842632) (lf 106114751766697) (lf 106114751766697)) (lf 15101305049) (lf 126455112318987)) (node (node (lf 1187977) (lf 8855392017465150701620) (lf 1187977) (lf 1187977)) (node (lf 12953575601) (lf 1130514568150859812) (lf 12953575601) (lf 12953575601)) (lf 62129856913457) (lf 117657073172566)) (node (node (lf 1286173) (lf 6711623734) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 7674512142180183867400) (lf 42336231399437) (lf 42336231399437)) (lf 3293453) (lf 102261695397912)) (node (node (lf 128104447402149) (lf 1035940071326974024) (lf 128104447402149) (lf 128104447402149)) (node (lf 990910679573217476) (lf 7231979443291280621590) (lf 990910679573217476) (lf 990910679573217476)) (lf 3424599) (lf 105564391079990))) (node (node (node (lf 92368171745412) (lf 864785694911365164) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691405331) (lf 1130493675819008012) (lf 3691405331) (lf 3691405331)) (lf 131407277777063) (lf 98965106786356)) (node (node (lf 46731190542357) (lf 1080962874132430900) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 1130511270018580522) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603) (lf 123154631475296)) (node (node (lf 6375596055) (lf 131949851967542) (lf 6375596055) (lf 6375596055)) (node (lf 7449747535) (lf 8191102041038283653128) (lf 7449747535) (lf 7449747535)) (lf 3391773) (lf 1035945568885194776)) (node (node (lf 10994736873683535806474) (lf 131948912394312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53332287348821) (lf 6272640667264605274138) (lf 53332287348821) (lf 53332287348821)) (lf 3309935) (lf 102265856540730)))) (node (node (node (node (lf 1138821) (lf 112161461141580) (lf 1138821) (lf 1138821)) (node (lf 96768634470540) (lf 1080981565830021206) (lf 96768634470540) (lf 96768634470540)) (node (lf 14832803997) (lf 8560262135479863541828) (lf 14832803997) (lf 14832803997)) (lf 9060139032)) (node (node (lf 7527046286980976582794) (lf 1035922480751755308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421721) (lf 1130488178931875862) (lf 3691421721) (lf 3691421721)) (lf 876621) (lf 105562176553024)) (node (node (lf 10134634630) (lf 105559827677238) (lf 10134634630) (lf 10134634630)) (node (lf 5973352521) (lf 1130534361105285182) (lf 5973352521) (lf 5973352521)) (lf 16510681304) (lf 11275157528)) (node (node (lf 15235080355) (lf 102263037837370) (lf 15235080355) (lf 15235080355)) (node (lf 101553310987325458780586000) (lf 7453151215494289850380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277113) (lf 8486313007608072929308))) (node (node (node (lf 872488965) (lf 126455112351846) (lf 872488965) (lf 872488965)) (node (lf 62125695672337) (lf 8855473106447699329120) (lf 62125695672337) (lf 62125695672337)) (lf 123160269340878) (lf 85771235967004)) (node (node (lf 927837190414745734) (lf 7896071253637961613364) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 69823350956087) (lf 1130507970409906202) (lf 69823350956087) (lf 69823350956087)) (lf 13503584177088541573198) (lf 9060728904)) (node (node (lf 50031738724379) (lf 112158642372662) (lf 50031738724379) (lf 50031738724379)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3318163) (lf 98964502642712)) (node (node (lf 56628540137507) (lf 8855392024062220468288) (lf 56628540137507) (lf 56628540137507)) (node (lf 14430150867) (lf 7674728321559367811092) (lf 14430150867) (lf 14430150867)) (lf 3260747) (lf 94569274720300))) (node (node (node (lf 13221798021) (lf 1035922479140749356) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 1130493675550572552) (lf 132504104607917) (lf 132504104607917)) (lf 6913040483) (lf 94567328563244)) (node (node (lf 1712273) (lf 8486466143189543338036) (lf 1712273) (lf 1712273)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (lf 132507192074417) (lf 126452897726554)) (node (node (lf 10537361549) (lf 8456454198) (lf 10537361549) (lf 10537361549)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (lf 3260687) (lf 112155286896664)) (node (node (lf 97318121808009) (lf 116555346772040) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761367) (lf 8560145016600784257046) (lf 1761367) (lf 1761367)) (lf 3440987) (lf 117659019165750))) (node (node (node (lf 614411) (lf 8486421102795223040044) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 1130507969470382092) (lf 12148170915) (lf 12148170915)) (lf 1108013067185963174) (lf 105562444922934)) (node (node (lf 99516339626131) (lf 1080962874132480052) (lf 99516339626131) (lf 99516339626131)) (node (lf 954875284410613892) (lf 1130525563669954602) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859763) (lf 131950724382820)) (node (node (lf 15101075613) (lf 918836583665827898) (lf 15101075613) (lf 15101075613)) (node (lf 778319) (lf 7453367386077380771848) (lf 778319) (lf 778319)) (lf 3211559) (lf 6711623704)) (node (node (lf 837765199746654346) (lf 8265105227498765598796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48934106505241) (lf 7010528451209908797478) (lf 48934106505241) (lf 48934106505241)) (lf 3506547) (lf 1008911880922333248)))) (node (node (node (node (lf 1138823) (lf 116559507652692) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 1080981565830103126) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034775) (lf 8781695136252470034526) (lf 53332690034775) (lf 53332690034775)) (lf 117656804573208)) (node (node (lf 253963) (lf 837768490630168628) (lf 253963) (lf 253963)) (node (lf 171528109342772) (lf 1130500273559961622) (lf 171528109342772) (lf 171528109342772)) (lf 925741) (lf 1035933476472012864)) (node (node (lf 13745439023113) (lf 112155286896694) (lf 13745439023113) (lf 13745439023113)) (node (lf 5973286921) (lf 1130531062973005892) (lf 5973286921) (lf 5973286921)) (lf 2048220) (lf 1035922479140667416)) (node (node (lf 55528894341157) (lf 1035930177333149754) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353741) (lf 7674521151578461880332) (lf 132506252353741) (lf 132506252353741)) (lf 3309887) (lf 1080949679992520732))) (node (node (node (lf 1409392645) (lf 11275321450) (lf 1409392645) (lf 1409392645)) (node (lf 11216124835161333661712) (lf 1080990361923141732) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 193520556818520) (lf 102265856778298)) (node (node (lf 5435957261) (lf 8855301945472603127860) (lf 5435957261) (lf 5435957261)) (node (lf 11732696719620923932702) (lf 1130522264061280282) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 131957436235982) (lf 112159515197516)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 927853687049044106) (lf 6124949611188743929864) (lf 927853687049044106) (lf 927853687049044106)) (lf 3211529) (lf 117653515976728)) (node (node (lf 1324114369164140578) (lf 105560230543424) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14430134419) (lf 8191048005539336503318) (lf 14430134419) (lf 14430134419)) (lf 3244369) (lf 98967321231412))) (node (node (node (lf 1122313) (lf 7084387488397454164012) (lf 1122313) (lf 1122313)) (node (lf 132504104607889) (lf 1130507969201946632) (lf 132504104607889) (lf 132504104607889)) (lf 126459072495778) (lf 954857688331354156)) (node (node (lf 1812127763) (lf 1035926877187555380) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (lf 132507124957360) (lf 131950724382810)) (node (node (lf 14832345237) (lf 7114358838) (lf 14832345237) (lf 14832345237)) (node (lf 936861435992506508) (lf 8781325793804024987656) (lf 936861435992506508) (lf 936861435992506508)) (lf 3162391) (lf 126450682888216)) (node (node (lf 792726454291169416) (lf 123151745499208) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 122610110881943) (lf 7969876227838769135638) (lf 122610110881943) (lf 122610110881943)) (lf 3375457) (lf 126455112319030))) (node (node (node (lf 1663115) (lf 963864885371519020) (lf 1663115) (lf 1663115)) (node (lf 3557072917) (lf 1130531059214909452) (lf 3557072917) (lf 3557072917)) (lf 57731273498697) (lf 123154362794038)) (node (node (lf 117110136283269) (lf 918836583665713206) (lf 117110136283269) (lf 117110136283269)) (node (lf 116561924366468) (lf 1130511270421233712) (lf 116561924366468) (lf 116561924366468)) (lf 8523800679) (lf 131950724382826)) (node (node (lf 15033958556) (lf 102261695512634) (lf 15033958556) (lf 15033958556)) (node (lf 14966989007) (lf 8560172030501967134728) (lf 14966989007) (lf 14966989007)) (lf 3162411) (lf 8456454168)) (node (node (lf 26941055131685) (lf 112157300392012) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287234073) (lf 8781505954281794551846) (lf 53332287234073) (lf 53332287234073)) (lf 3219847) (lf 105564391587904))))) (node (node (node (node (node (lf 548869) (lf 11275108424) (lf 548869) (lf 548869)) (node (lf 3288703013) (lf 1035940072937799756) (lf 3288703013) (lf 3288703013)) (node (lf 52232909840411) (lf 8560289140584953397286) (lf 52232909840411) (lf 52232909840411)) (lf 3506559)) (node (node (lf 81000834017446539126980612) (lf 1008900881242652716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148048020) (lf 1130496974890811412) (lf 12148048020) (lf 12148048020)) (lf 131957033582760) (lf 102263641817146)) (node (node (lf 7822230220957683957892) (lf 102261695397942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1468229559387750466) (lf 1130534360165761072) (lf 1468229559387750466) (lf 1468229559387750466)) (lf 7986667575) (lf 11274731544)) (node (node (lf 2886000675) (lf 918836587021303866) (lf 2886000675) (lf 2886000675)) (node (lf 1071978771065200842) (lf 8191291192222633558024) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3211569) (lf 126452293746712))) (node (node (node (lf 1335435) (lf 11275157594) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 126450951569498) (lf 16040452267) (lf 16040452267)) (lf 69825364451359) (lf 126452897726488)) (node (node (lf 1433745) (lf 98962757828660) (lf 1433745) (lf 1433745)) (node (lf 1414162721943142426) (lf 1130525562327777302) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 62129856929895) (lf 117656804573256)) (node (node (lf 5972893719) (lf 963882476215304246) (lf 5972893719) (lf 5972893719)) (node (lf 50032947060803) (lf 1130531063375659082) (lf 50032947060803) (lf 50032947060803)) (lf 3162371) (lf 918833285130780696)) (node (node (lf 99517145063557) (lf 105559827742784) (lf 99517145063557) (lf 99517145063557)) (node (lf 1080978823360118928) (lf 5682272796012252938260) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211591) (lf 8486466129995403804700))) (node (node (node (lf 11074084997) (lf 810742498040643628) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783081) (lf 126452293779558) (lf 106114751783081) (lf 106114751783081)) (lf 15101321433) (lf 123156577706080)) (node (node (lf 1187981) (lf 918833287144243252) (lf 1187981) (lf 1187981)) (node (lf 12819316910) (lf 1130496975964553252) (lf 12819316910) (lf 12819316910)) (lf 1974385) (lf 1008923973335646294)) (node (node (lf 102265051635850) (lf 117654455762998) (lf 102265051635850) (lf 102265051635850)) (node (lf 44535388921925) (lf 6124985639985762959368) (lf 44535388921925) (lf 44535388921925)) (lf 3178765) (lf 7113981976)) (node (node (lf 1035923583015338118) (lf 963882476215304264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237829) (lf 8560036930209727168534) (lf 121510599237829) (lf 121510599237829)) (lf 3473749) (lf 98967321657396))) (node (node (node (lf 756683911430455428) (lf 837764097147093036) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691421747) (lf 1130534357481406472) (lf 3691421747) (lf 3691421747)) (lf 7047274535) (lf 1035922481624170540)) (node (node (lf 10403111059) (lf 1008905279691817012) (lf 10403111059) (lf 10403111059)) (node (lf 55530505183301) (lf 1130534359494672422) (lf 55530505183301) (lf 55530505183301)) (lf 2056439) (lf 123154631311456)) (node (node (lf 4228112411) (lf 126452293746742) (lf 4228112411) (lf 4228112411)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (lf 3195163) (lf 117653784674328)) (node (node (lf 1400875) (lf 7114358856) (lf 1400875) (lf 1400875)) (node (lf 1108007568621101206) (lf 8191327228716233981974) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3375461) (lf 102265856262202)))) (node (node (node (node (lf 548899) (lf 963882481718313036) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1008922871475208276) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305037) (lf 8191291225207982391364) (lf 15101305037) (lf 15101305037)) (lf 11275395096)) (node (node (lf 6346382602072256233604) (lf 94566456524844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691307031) (lf 1130517865612050452) (lf 3691307031) (lf 3691307031)) (lf 61030076604459) (lf 102263910383674)) (node (node (lf 10256777031044749778962) (lf 963875879145439286) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 5973286981) (lf 1130522266477199422) (lf 5973286981) (lf 5973286981)) (lf 16577798361) (lf 123156577386520)) (node (node (lf 15235063971) (lf 1035930175722438714) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192781) (lf 8560289124092278980616) (lf 62128917192781) (lf 62128917192781)) (lf 3473717) (lf 774704903854850076))) (node (node (node (lf 1597603) (lf 126455112319076) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 8456585306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123160269340878) (lf 774704907143184412)) (node (node (lf 1433735) (lf 98964502659124) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 1130494776270176282) (lf 1564735) (lf 1564735)) (lf 69826438324327) (lf 9060515912)) (node (node (lf 1269787) (lf 1035940071326974006) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 1130531063778312272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227907) (lf 1035926877187244056)) (node (node (lf 774711505958748292) (lf 8265096213702441074752) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107603027) (lf 7969669061156398088212) (lf 6107603027) (lf 6107603027)) (lf 3162443) (lf 1035913684658733084))) (node (node (node (lf 13221601413) (lf 918828887084285996) (lf 13221601413) (lf 13221601413)) (node (lf 97318390276241) (lf 1130484879457419272) (lf 97318390276241) (lf 97318390276241)) (lf 15101305041) (lf 11275395178)) (node (node (lf 11879456905) (lf 963869282344288308) (lf 11879456905) (lf 11879456905)) (node (lf 12953567408) (lf 1130517866685792292) (lf 12953567408) (lf 12953567408)) (lf 62129856716849) (lf 1080981567373705302)) (node (node (lf 15944730714125) (lf 126450683035702) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 7969660047360073564168) (lf 44535388872717) (lf 44535388872717)) (lf 3162383) (lf 105559156588568)) (node (node (lf 97318121824393) (lf 112157300195400) (lf 97318121824393) (lf 97318121824393)) (node (lf 990910679573217428) (lf 7453340372176197894166) (lf 990910679573217428) (lf 990910679573217428)) (lf 3490135) (lf 11274879030))) (node (node (node (lf 106507) (lf 94564711465004) (lf 106507) (lf 106507)) (node (lf 3959840803) (lf 1130494775330652172) (lf 3959840803) (lf 3959840803)) (lf 1108016365787996386) (lf 954862086109429812)) (node (node (lf 46732801155093) (lf 98964503035956) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289283) (lf 1130514568553513002) (lf 117111747289283) (lf 117111747289283)) (lf 2056419) (lf 126452897726564)) (node (node (lf 6375858207) (lf 864793389076840506) (lf 6375858207) (lf 6375858207)) (node (lf 647243) (lf 7231889363602151653384) (lf 647243) (lf 647243)) (lf 3440925) (lf 1080981565829988376)) (node (node (lf 10994736881380184383498) (lf 8456585288) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48934106603593) (lf 8191102050933888303130) (lf 48934106603593) (lf 48934106603593)) (lf 3482023) (lf 102265856704570)))) (node (node (node (node (lf 1204357) (lf 112161461190732) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 117656200626262) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832738461) (lf 8560289157077627813956) (lf 14832738461) (lf 14832738461)) (lf 102263641554968)) (node (node (lf 7527046286980775231620) (lf 1080958476085968940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362526745) (lf 1130493676490096662) (lf 4362526745) (lf 4362526745)) (lf 876589) (lf 963875882433953856)) (node (node (lf 117657878806662) (lf 105560230330422) (lf 117657878806662) (lf 117657878806662)) (node (lf 7047094345) (lf 1130517868833275972) (lf 7047094345) (lf 7047094345)) (lf 1900760) (lf 810742494416699416)) (node (node (lf 12013887651) (lf 1008908579568877626) (lf 12013887651) (lf 12013887651)) (node (lf 101553901283135817486237712) (lf 7674512144379207122956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3522875) (lf 810733701947621404))) (node (node (node (lf 1409359877) (lf 1080990365681320038) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381414416) (lf 1080987063388291168) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 14967029966) (lf 85771236130844)) (node (node (lf 1187857) (lf 864790091213045812) (lf 1187857) (lf 1187857)) (node (lf 69823216705591) (lf 1130511268944838682) (lf 69823216705591) (lf 69823216705591)) (lf 13503584177088541540430) (lf 112159514902604)) (node (node (lf 50031738740763) (lf 963886874261880886) (lf 50031738740763) (lf 50031738740763)) (node (lf 113813212455107) (lf 1130531064717836382) (lf 113813212455107) (lf 113813212455107)) (lf 3350935) (lf 102258474139672)) (node (node (lf 161631833481250) (lf 963875880085143616) (lf 161631833481250) (lf 161631833481250)) (node (lf 14295916739) (lf 7969876226739257507860) (lf 14295916739) (lf 14295916739)) (lf 3293515) (lf 94569275097132))) (node (node (node (lf 1122439) (lf 94565113970732) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 1130494775062216712) (lf 132503030833297) (lf 132503030833297)) (lf 7181492323) (lf 837764098019508268)) (node (node (lf 14027202705) (lf 963869283418030132) (lf 14027202705) (lf 14027202705)) (node (lf 614467) (lf 1130500274633703462) (lf 614467) (lf 614467)) (lf 132507191877809) (lf 126450683035659)) (node (node (lf 86322065875085) (lf 123152013983798) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724033677) (lf 7674521149379438624776) (lf 114912724033677) (lf 114912724033677)) (lf 3293455) (lf 6040387608)) (node (node (lf 128104984289445) (lf 117653784674376) (lf 128104984289445) (lf 128104984289445)) (node (lf 5973401623) (lf 8781505945485701529622) (lf 5973401623) (lf 5973401623)) (lf 3211615) (lf 11275026486))) (node (node (node (lf 1155211) (lf 918828889097732140) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 1130514566540247052) (lf 12148170899) (lf 12148170899)) (lf 1108016365787996326) (lf 9060286518)) (node (node (lf 117110136283283) (lf 98964503085108) (lf 117110136283283) (lf 117110136283283)) (node (lf 112163408068740) (lf 1130531061228175402) (lf 112163408068740) (lf 112163408068740)) (lf 1728691) (lf 9060728932)) (node (node (lf 15101075601) (lf 102260621770810) (lf 15101075601) (lf 15101075601)) (node (lf 909391) (lf 7674728314962298044424) (lf 909391) (lf 909391)) (lf 3227943) (lf 126450683035672)) (node (node (lf 837764100167843978) (lf 1008918473160212556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53332287332425) (lf 7453340380972290916390) (lf 53332287332425) (lf 53332287332425)) (lf 3252619) (lf 105564391374912)))) (node (node (node (node (lf 1204359) (lf 116559507701844) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 8855473100950141190230) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 117657073008664)) (node (node (lf 647199) (lf 98960878780468) (lf 647199) (lf 647199)) (node (lf 171528109326360) (lf 1130507970141470742) (lf 171528109326360) (lf 171528109326360)) (lf 827469) (lf 1080969472745799744)) (node (node (lf 1677910037) (lf 116553870278710) (lf 1677910037) (lf 1677910037)) (node (lf 7047028745) (lf 1130534361507938372) (lf 7047028745) (lf 7047028745)) (lf 69826438225983) (lf 94565113888792)) (node (node (lf 10773132750418740527108) (lf 1080966172667363386) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 123709085556881) (lf 7231871351402665394188) (lf 123709085556881) (lf 123709085556881)) (lf 3350935) (lf 85770363125788))) (node (node (node (lf 2483134469) (lf 810742494550982700) (lf 2483134469) (lf 2483134469)) (node (lf 1369155863667154960) (lf 126452293746788) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1585320401457315920) (lf 105564391661632)) (node (node (lf 3288473609) (lf 1008905279020531764) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070832541726) (lf 1130525562596212762) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 131957436235950) (lf 1008922873824018516)) (node (node (lf 85232590957989897477251082) (lf 116555346772022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 113263389532298) (lf 7231754255613330292744) (lf 113263389532298) (lf 113263389532298)) (lf 3227913) (lf 6040240152)) (node (node (lf 783718705347707014) (lf 105561572720704) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1531272257522516036) (lf 7010510428015306260502) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3342673) (lf 864790095776448564))) (node (node (node (lf 1188963496839159812) (lf 7527109346167288709164) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7084346957107568115856) (lf 1130511267736879112) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13134550210374361710628) (lf 963864887317676076)) (node (node (lf 10134659219) (lf 98963160776756) (lf 10134659219) (lf 10134659219)) (node (lf 1017928978064244931) (lf 1130517866820010022) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 132507124760752) (lf 9060728922)) (node (node (lf 14832345229) (lf 131948912345142) (lf 14832345229) (lf 14832345229)) (node (lf 990906280989769868) (lf 7969687068957837836296) (lf 990906280989769868) (lf 990906280989769868)) (lf 3211543) (lf 7114129432)) (node (node (lf 1044931881915957412) (lf 126450683035720) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1108007568621101266) (lf 8191237156723686408214) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3408225) (lf 11275157558))) (node (node (node (lf 1155085) (lf 963864886713696300) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1130534357749841932) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16175145191) (lf 9060515894)) (node (node (lf 810733704834072708) (lf 963872580610506806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6912925769) (lf 1130514568956166192) (lf 6912925769) (lf 6912925769)) (lf 8523800663) (lf 9329164394)) (node (node (lf 15033958544) (lf 102263037689914) (lf 15033958544) (lf 15033958544)) (node (lf 16040730831) (lf 8781532959386884407304) (lf 16040730831) (lf 16040730831)) (lf 3195179) (lf 1035951066443415576)) (node (node (lf 26941055131661) (lf 1080976068271964236) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384981) (lf 7674728331454972461094) (lf 14564384981) (lf 14564384981)) (lf 3416479) (lf 112161460944968))))) (node (node (node (node (node (lf 286731) (lf 11275157576) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 1080976068272013388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224275530) (lf 8781650069469870669862) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539327)) (node (node (lf 81000834017453136398098442) (lf 1035922479141126188) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228309043) (lf 1130500273425743892) (lf 4228309043) (lf 4228309043)) (lf 7449960523) (lf 102263910252602)) (node (node (lf 954862087519248516) (lf 1080966172666970166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1468229559387799624) (lf 1130511271360757822) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 2023655) (lf 105564391079960)) (node (node (lf 11208532131) (lf 963872580879171642) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 8560226073697495678984) (lf 1712209) (lf 1712209)) (lf 3244337) (lf 131948912394264))) (node (node (node (lf 1597579) (lf 11275321434) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1080990361923141722) (lf 12819226791) (lf 12819226791)) (lf 105784551419033653416149022) (lf 131950455947288)) (node (node (lf 1695889) (lf 1035926877187260468) (lf 1695889) (lf 1695889)) (node (lf 105015911276715) (lf 1130531059885998102) (lf 105015911276715) (lf 105015911276715)) (lf 69826572574827) (lf 9060433992)) (node (node (lf 1677893641) (lf 112156226453558) (lf 1677893641) (lf 1677893641)) (node (lf 58829979623499) (lf 1130534361910591562) (lf 58829979623499) (lf 58829979623499)) (lf 3187075) (lf 963869282075574296)) (node (node (lf 99517413499013) (lf 105560230395968) (lf 99517413499013) (lf 99517413499013)) (node (lf 1080987069898670224) (lf 7010438369321756573716) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227975) (lf 85769021243420))) (node (node (node (lf 13221568645) (lf 837764092583657516) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849705) (lf 1080990362862747750) (lf 132503030849705) (lf 132503030849705)) (lf 15101321425) (lf 11275395172)) (node (node (lf 11879456909) (lf 8265096207105371308084) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 1130500274499485732) (lf 1581121) (lf 1581121)) (lf 7584210993) (lf 117656804687958)) (node (node (lf 837755303000948874) (lf 1080981565829988406) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5436448843) (lf 7010429355525432049672) (lf 5436448843) (lf 5436448843)) (lf 3195149) (lf 131948911968280)) (node (node (lf 97318121824421) (lf 112156226453576) (lf 97318121824421) (lf 97318121824421)) (node (lf 121510599237781) (lf 7010528442413815775254) (lf 121510599237781) (lf 121510599237781)) (lf 3490133) (lf 98967321821236))) (node (node (node (lf 79174032212100) (lf 864785691287486508) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959857203) (lf 1130485979237498892) (lf 3959857203) (lf 3959857203)) (lf 7449927719) (lf 94567328989228)) (node (node (lf 1220629) (lf 1035926877187637300) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 1130500274902138922) (lf 55531042054213) (lf 55531042054213)) (lf 2023651) (lf 1080987064931844192)) (node (node (lf 6375596059) (lf 131948912394294) (lf 6375596059) (lf 6375596059)) (node (lf 663631) (lf 7674593206973476683784) (lf 663631) (lf 663631)) (lf 3277083) (lf 1008923970718318616)) (node (node (lf 58827831877675) (lf 131948912345160) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553951382) (lf 8560289131788860375062) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457381) (lf 102265856409658)))) (node (node (node (node (lf 9518817198302440800260) (lf 112161461059660) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 792728653582860428) (lf 8855446078252865290324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101304989) (lf 8560226106682844512324) (lf 15101304989) (lf 15101304989)) (lf 94567328481304)) (node (node (lf 7526974222789667537028) (lf 1035922479409578028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 1130525562193559572) (lf 34638307581975) (lf 34638307581975)) (lf 925803) (lf 102263642112058)) (node (node (lf 10256777044238889312274) (lf 105559156588598) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 7047028805) (lf 1130525565012131902) (lf 7047028805) (lf 7047028805)) (lf 2015464) (lf 11275108376)) (node (node (lf 11476983971) (lf 102261695660090) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192777) (lf 8781650052977196253192) (lf 62128917192777) (lf 62128917192777)) (lf 3178809) (lf 8486276978811053899804))) (node (node (node (lf 7158066364012550996100) (lf 11275157604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 131949851967578) (lf 1450033) (lf 1450033)) (lf 15034212566) (lf 810733703893778460)) (node (node (lf 1695879) (lf 837768493851426868) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 1130496975293464602) (lf 35738356244535) (lf 35738356244535)) (lf 69826438324303) (lf 126452897726536)) (node (node (lf 32437673631771) (lf 112157300195382) (lf 32437673631771) (lf 32437673631771)) (node (lf 99740291179273090748661770) (lf 1130534362313244752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3252619) (lf 98963160465432)) (node (node (lf 810740302977712260) (lf 954868680830386240) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5704933395) (lf 7969732111551181389844) (lf 5704933395) (lf 5704933395)) (lf 3195211) (lf 85770363551772))) (node (node (node (lf 11074183301) (lf 1008900880973873196) (lf 11074183301) (lf 11074183301)) (node (lf 132503030833321) (lf 1130485978969063432) (lf 132503030833321) (lf 132503030833321)) (lf 15101272273) (lf 11275427946)) (node (node (lf 14026940553) (lf 8265105214304626065460) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 1130525563267301412) (lf 1597507) (lf 1597507)) (lf 62129454063665) (lf 117656804900950)) (node (node (lf 156132597514260) (lf 7114276918) (lf 156132597514260) (lf 156132597514260)) (node (lf 114912724082885) (lf 6124994647185017716744) (lf 114912724082885) (lf 114912724082885)) (lf 3211535) (lf 1008911876090232856)) (node (node (lf 128104984289447) (lf 112158642372680) (lf 128104984289447) (lf 128104984289447)) (node (lf 972894631594852500) (lf 7969849206241004863510) (lf 972894631594852500) (lf 972894631594852500)) (lf 3359067) (lf 112161460944950))) (node (node (node (lf 221195) (lf 1080958476085690412) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 1130496974353940492) (lf 3959840787) (lf 3959840787)) (lf 9076870068535266394278) (lf 963869285364187188)) (node (node (lf 46732801187861) (lf 8855473082258443518004) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289221) (lf 1130517867088445482) (lf 117111747289221) (lf 117111747289221)) (lf 2056403) (lf 9329000548)) (node (node (lf 12953297041) (lf 864793390150582330) (lf 12953297041) (lf 12953297041)) (node (lf 6375989323) (lf 7231979435594699227144) (lf 6375989323) (lf 6375989323)) (lf 3178789) (lf 117656200593432)) (node (node (lf 10994736881380117200906) (lf 8486457149184428113996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106603545) (lf 7010528444612839030810) (lf 48934106603545) (lf 48934106603545)) (lf 3359091) (lf 954868685393788992)))) (node (node (node (node (lf 1335429) (lf 963886879764824148) (lf 1335429) (lf 1335429)) (node (lf 96768634421388) (lf 8855446079352376918102) (lf 96768634421388) (lf 96768634421388)) (node (lf 1008927826794610844) (lf 8781650092559614853200) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 9060286488)) (node (node (lf 139275) (lf 94566456573996) (lf 139275) (lf 139275)) (node (lf 4362510361) (lf 1130494776001740822) (lf 4362510361) (lf 4362510361)) (lf 925797) (lf 1008911878707740736)) (node (node (lf 14362534022) (lf 1080969471201902646) (lf 14362534022) (lf 14362534022)) (node (lf 5436416009) (lf 1130522266879852612) (lf 5436416009) (lf 5436416009)) (lf 2056379) (lf 94564040146968)) (node (node (lf 15235113123) (lf 1035930175990972474) (lf 15235113123) (lf 15235113123)) (node (lf 101553901350691461298487312) (lf 7231799293808627335180) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244351) (lf 954848888547098652))) (node (node (node (lf 2483101701) (lf 126455112515686) (lf 2483101701) (lf 2483101701)) (node (lf 1369155863667154988) (lf 1080987064327864416) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 1843297) (lf 98967321894964)) (node (node (lf 1140957193) (lf 8486367063997741006900) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705567) (lf 1130514567479771162) (lf 69823216705567) (lf 69823216705567)) (lf 13503584176538450182222) (lf 1008918476045942860)) (node (node (lf 50031738707987) (lf 1008922871206674486) (lf 50031738707987) (lf 50031738707987)) (node (lf 113263389532354) (lf 1130534363252768862) (lf 113263389532354) (lf 113263389532354)) (lf 3383707) (lf 4832280600)) (node (node (lf 161635054706722) (lf 963875880487796800) (lf 161635054706722) (lf 161635054706722)) (node (lf 14295916691) (lf 7674755343157132083220) (lf 14295916691) (lf 14295916691)) (lf 3178833) (lf 1035922483570327596))) (node (node (node (lf 1237127) (lf 1080958476085542956) (lf 1237127) (lf 1237127)) (node (lf 106114751733905) (lf 1130496974085505032) (lf 106114751733905) (lf 106114751733905)) (lf 15504007363) (lf 94567328710700)) (node (node (lf 1204243) (lf 8855401024664405458996) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1130507971215212582) (lf 13624713411) (lf 13624713411)) (lf 132506789224625) (lf 126453166162010)) (node (node (lf 121506572230805) (lf 1080987063388209206) (lf 121506572230805) (lf 121506572230805)) (node (lf 121509793800333) (lf 7969669054559328321544) (lf 121509793800333) (lf 121509793800333)) (lf 3326223) (lf 123151745351704)) (node (node (lf 128104447385737) (lf 1008923970718318664) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054807) (lf 7453367393773962166294) (lf 6376054807) (lf 6376054807)) (lf 3277151) (lf 123156577386550))) (node (node (node (lf 1269899) (lf 8855355984270085161004) (lf 1269899) (lf 1269899)) (node (lf 1482805) (lf 1130517865075179532) (lf 1482805) (lf 1482805)) (lf 1108016365720846502) (lf 117656804573238)) (node (node (lf 99516339626117) (lf 1080962875072053300) (lf 99516339626117) (lf 99516339626117)) (node (lf 116561454579844) (lf 1130534359763107882) (lf 116561454579844) (lf 116561454579844)) (lf 1126035161941164210) (lf 126452897923174)) (node (node (lf 12886179984) (lf 1008908577555415098) (lf 12886179984) (lf 12886179984)) (node (lf 7449862223) (lf 7969876220142187741192) (lf 7449862223) (lf 7449862223)) (lf 3260711) (lf 7114276888)) (node (node (lf 837765199679471754) (lf 112158642487372) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287332377) (lf 8191210143922015158310) (lf 53332287332377) (lf 53332287332377)) (lf 3449251) (lf 1035933478686605376)))) (node (node (node (node (lf 1335431) (lf 1008923975550238806) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 1035945570495938646) (lf 16040468655) (lf 16040468655)) (lf 69825498701911) (lf 9060433944)) (node (node (lf 1216014782356914186) (lf 918833285130797108) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 34638576050203) (lf 1130511268676403222) (lf 34638576050203) (lf 34638576050203)) (lf 827437) (lf 105562176995392)) (node (node (lf 48929945346069) (lf 6711476278) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120437257) (lf 1130517869235929162) (lf 44535120437257) (lf 44535120437257)) (lf 1720444884563640414) (lf 1080958476085461016)) (node (node (lf 99517145063587) (lf 102263037968442) (lf 99517145063587) (lf 99517145063587)) (node (lf 132505178579089) (lf 7231889365801174908940) (lf 132505178579089) (lf 132505178579089)) (lf 3547567) (lf 85768618442780))) (node (node (node (lf 4630618117) (lf 810742495758942252) (lf 4630618117) (lf 4630618117)) (node (lf 97318524526761) (lf 131948912394340) (lf 97318524526761) (lf 97318524526761)) (lf 193520556769360) (lf 11275395144)) (node (node (lf 5435957257) (lf 98962757976116) (lf 5435957257) (lf 5435957257)) (node (lf 12886466746) (lf 1130531060154433562) (lf 12886466746) (lf 12886466746)) (lf 131957436039342) (lf 1008922874092453972)) (node (node (lf 85232590957988797898440714) (lf 1080980466318344246) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 112163810721930) (lf 7453115184498247565320) (lf 112163810721930) (lf 112163810721930)) (lf 3260681) (lf 123151745204248)) (node (node (lf 8486285992611741450374) (lf 105561572851776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531272257522515988) (lf 7231871356900223533078) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3375445) (lf 963869287578779700))) (node (node (node (lf 9740205143287027277828) (lf 837764094731173932) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8855301943827497320616) (lf 1130514566271811592) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1892455) (lf 963864887586111532)) (node (node (lf 10403094675) (lf 1080962874132348980) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 1130522264866586662) (lf 1613893) (lf 1613893)) (lf 132506722107568) (lf 9329164378)) (node (node (lf 121506572181645) (lf 8456536118) (lf 121506572181645) (lf 121506572181645)) (node (lf 990904631520952460) (lf 7674584199774221926408) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227927) (lf 1035940071326973976)) (node (node (lf 8560081976655523119240) (lf 7114276936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999917878962176150) (lf 8781532967083465801750) (lf 999917878962176150) (lf 999917878962176150)) (lf 3440993) (lf 131952670539830))) (node (node (node (lf 42334217805837) (lf 94564711612460) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148162724) (lf 1130485979774369812) (lf 12148162724) (lf 12148162724)) (lf 132506789404841) (lf 9328951350)) (node (node (lf 954848892909928580) (lf 102260621656118) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6912925763) (lf 1130517867491098672) (lf 6912925763) (lf 6912925763)) (lf 8523800631) (lf 131950456062064)) (node (node (lf 1335331) (lf 918836584605384762) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 7674755336560062316552) (lf 14966972619) (lf 14966972619)) (lf 3244331) (lf 123153758814232)) (node (node (lf 3288703019) (lf 112158642569292) (lf 3288703019) (lf 3288703019)) (node (lf 15101272279) (lf 8191237165519779430438) (lf 15101272279) (lf 15101272279)) (lf 3359103) (lf 116559507521608))))))
set_option maxRecDepth 524288 in
private def p25343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c041898467060d22664488895095a2262655c033016e04846554cd78086310266ac07103fa02e46414cd386d60ddc5778c2315e5334606b80db10fe2aba667c0bd0242027c2a685510a4e14bc29c855f199b0174000810a847708ec04f4ccb808a01a2664c081046a331e2a385fb0b093316021806a9987145c483885703ce259a660c55f197f17d42a84c4b9896042a11dc555047616262998588997b32f455e816b152532f60b18167154932ee0028302997312345504cb780de01c45574cb5818202f45304cb39562058c54d4cb1955e058c54c4c7b80ea056463d4caf84f6047414c810b0b1e32b62fc855a9957017404f8c7f98fe14e2654c51703ce1fb425687e8994f089c6474c4f989e08d204dc09b19422c12616c24b00d1026e616809b0a2e08bc1088ca584460b121eec3dd0229328e28b8c8318fb0b1c15f41b198fa320c59783730361325e0a9887a985b325c04d820d160a30b453280bd04162bdc0fc8517057e31e416282c7044e2b940c282350b06161c293852f0ae214f40da828d1552044c06e8a91006a049c02e4c2d992e012c6168c3e993f07240344c9d80aa019264bc09b192b3284617c5170426085c03c8223027d30b604d8517014202941608251018a084c2aec217027f06240fb409b99122bdc04d8ca1160a07f453e80c519122bdc6508b05013607f453e807503f62b440258c79011a05645488153158215740a5813e8abb012c093806714c904fe04d8c8915ee328458281fd14fa01d40fd8ad1009602340ac8a91012201c406c8c95027e2aa40b18c9d021615742af852b0a5e15942a8813b013e0d443aac373164e2cdc267c365192104fe64a809b19122bdc6508b0503fa29f403a81fb15a2012c0468091068601c409f8351164e101459b8c23165e1d541e983db16660d9416a83130602168c29385390b6e0e542678063167230bc53247558a2e10d421780b102e60b021a8c34306a60d4458e8b2f06ce0b441858567166e0dfc2188435086e0f4c61645b38bf2168a2b3c36702ce027c2a685510a4e14bc2db85a70726106c180413f960a07f453e813f164e0d4c1a88b1d165e0c2c3aa413f960a07f453e8159152203641a18071192e2cbc1b28c9f0b6614c42b3813f03ce1dda64fc07105aa0cb264bc34318460d5459b8b1d06e6059c64b4c9599422c1404d8c8915ee325459380c1165e308c59b8405193d328628b821d05960b0264fcb0503f607f411980bd15a229f4532804b185e136c3bc4c9580f6026c6448af70a2e0afc16282cb01622c1419e81fd0182325264ec517051a0b141138ae4992f0b4c09d832d0ace17a42d94c93808201a243dc51700ee051243cc0dd02251986085805d0ab617e429c409b8a2e0afc1638c8915ee21e4330809b00e2323c052821d160a31f45978c23166e0dcc64e8c8290f3322457b887b10f2124444b4c898a2e01e4644487b991a0b1c04d807110f62cdc647821d19262c1243dc071191a0b1c43d809b0a2e325c1624c9d817202f453e8a65193701040334c9786e602a4058821d01ca2c145608c83080a31f405c8c97164d32661a8833c992f0cf464acb2f06a229f243dcc8d10f62cdc04d82c7191e08741118b0515ee01c4649cc7d1923308c5974c8f8a2e0b12624c07b1891323628b82be90f7108420c887909de13941f3849110f5322e2bc809f0a661552072c51701c9322611181f2990f1394642c431088a14420d8cc23166d06ae0d580170361026e28b809b05891e360c281b48137145c05480b1044e08741118c8515ca2c1457b8b37030a10c415f809b01320b1c64382351582160c293857b02e607a409a812f0f19321e28b81730289321628b816b02ce2aa456080e581ca0522641c2351903027c2c18c7f8bf2153263ec0c1046a160c293854d06ce027a63dc049011931e628b80ad058931de28b8c75814a0b12639c059044e31760c381bc80d70154035488d89ca143a442c3c9020521fe28b8077029121e64428879166e1114272851090f321fc44684e5084221e41ff8510910b21fc4468885083a317459b4c7188021442637c4110795064e1fe8510832306440c984f68bff096426f414f8266053a29bc5ff0a6e176c21d4c6d98c210ea635c04b0359319e1d983fd18cd31a627f852298cf03e41e64c6584e20a02631c43918c317042fe85dc98bf0eb41df4c5d885e106444282ad10a2223427f85230bfe14dc2ed85090a220fa421d45f18be2138a2b6c56d0b8717dc2e14c5b81a602ca62cc47d18af141c28745c98c02173a12dc5bf0c021722124c25b049202ca22dc0290056116a1d4c10907b10e861d080a7075131561f683ab077907c615482ab00f2062411181f098a710340bc4c518472313e2b885f90b050aae28b82aa989b029c0bc4c4b8bd215820c6c27104fd062e0c5818d09ed31261bf8340988f032c0bb4c45881a0d72621c0cb02f131060658c3f80aa019a61ecc23184d30ee20683609873111c1bd83a6986f145c4cf4c35890a30ce28385109863015406681d300d130be02a81d700d130b618083931857168c1f2c5f90b6d0f7e1f284e907bd30a6226851a984f297c2028a62867301ec16b8338984b015406780689847111c1bd843098430154067806686730d3c1bc8338983f105428d4c1d881a146a1dbc6010bfd0ed61da83b7005d) (q (ReplayFast.packedGroup 6 0xf7404b8ca718a2277c570846105aa2b8c0ff84c7197e08e42c185270b5a060c1994cbf8182308c56e49df86e2059c20289df05aa0bf419985af0a56153c2ea809f084e02d405e843714aa15ee67c8c42830715342bd81eb03da060c09a8ac3013e075c05e8a5498a3026c44980e5196e025c0ff89e8947315342bd809f026a07ba4f4c185091a145c0f5857b0a4e160c15f82c7098e08da449c3dd0136329c430c46715a51e3e064871b809602322c4c079044607cc6768c2f00ae010467e44af80e2061419881eb0ae617ec2be44ab997e15d21eec09713d207fc1ee423383f607e403884cd19f608cc0f38a45144a12bc25580c91932162404f8135084a308c55e458980ea01c42a785510a5614bc2d7857506622b6c56182d5065e012c67044af80e22b7455c833106ea33c42ba43dd87ba27a40388ca709ca13b423b80e50136025c2578aad030a0cc42b885730a4e14ac2c1857d03d6123455b8c9909ba2ae406084cd0e3512be4f481e5095e08441ee8071194e139427684770136025c2c484dd10c21e3c44984cd099633ec56e8b2d030a0cc41ba81d70ae632d42958ca30afa04d40f58899894e28a2449c0750f56022c19e888f8162323a3c7c0710a2e2c7c1ba80c1099a328c5138135133116264f481e5095e08441ee8071194e1394276847701ca026c04b80c919320dd43c7886115b6061419885730a5615f40f581e9111e1eac67c8588911f132c2538b251452075c09a8a5f017a328a430c48d1486125c51c478f83ca084428b84c509b6075c2c4848d132e289451c81330f52022c24e8a008b132b6c52f8331017a3142257c3dd13d201c465384e509da11dc07280970136145c4408861111e224c44c848d095e13740648c99156e04d40998ca30f1e02f467c8c3c87bb025c2c480e500ae13bc27280b5018202f405c8a771496308c67c80671886005422783dc8b1331dc61789e9194e1394276847701ca025c04d8cef09ba162444c81fd14d229dc26683170f5633e45254899911e224c253889899df1394682851093d3329c04d809713d233b45698a5706ea02f46778a6f19ea0c5c18d8aef15e2034c682c0e500ae1464227817910f20582680c54d0bf21512677cd0113d2329c6768a5700ea33bc18b831115de2bac06483551a0701340484d0193d2329c6768a57185e33bc18b831b06222bbc5788aeb01920d5464780b1089e0e8a676c51700f2088c0f98ced185d27a602b851713d201e411181f303ee30bc00b8cfd8186019a4f4cca709ca13b423b80e50136025c65b8ad3155e0dd44f480cf19f233f43d584db03ae08445628181036e15c4293858319fe29bc05c8203047133fe03a8041011933f62658af503ae08445628181036e15d4297855119f633f43d484a70f5933f60978133013e08cc4404cfb8a2e266c25389968f57145c513899902661eaa67cc05719ef019c66ec5190082010c0b049e98136329c27284ed08ee015c04b84dd15de13344f48c8f0616029466e8aea99eb00cc65d8061036e14e400685270b460c0a64cc379193133c6297813519e114d62d5809f0a6a155a65dc5710af2149c29985390b5232ea677cca719da1394276847701ca026c04b8ad314ae0dd405e8cef191e02c464c8aed05aa0c0c2d185a90a4e14cc29c857900c2000c0db4cf38a5e33c62a8809e99df13746754ced80ea145c11181f30416076a675ccb50a2e32dc5578aef14ae0dd42668a27133204d4673c09f0a9a1544293852f0a72169c65dccbb00c132ce04f83030aa217d42d34853841607ca2c4c07109ca13b423b84dd0a62162419885710aea149c29785830aa21c6c2668ab916560dd40b3809e8e37145c521899903ce08e22c4c0710a2e2b745568ae106d613340b38a431332027c0f385550b1208e2298c0710a2e14c41b584cd1486289c4cc81e70472160c293854d0ae2027c1988135155914c656e833106ea15e429985a906060c1c16a83d3163e0dfc21a437782fe07da198c185036d025e653809b0e3632cc05a853100ae326c56a8ce915ce06140728ab1016a025c52c80bf15fe308c0ed8b0300960cc4295857310a50cc603a83750afa16bc1bb8c9915fa123420281eb066207e4670c3430121326603a8c988a6332cc04c871b194e2b5454d8ce915ce06146708a59192e0a3455881b501b615dc29885610242042a670c71b196602d402a8c9a99b30b541eb830899671c6c03a8ca715aa026c6738ce915ce323c0588cd91966338266cc18510a6039455883750aea15e429785330aa216a404f81671606308c66c8afe99d3145c6524ce78a2e01bc0388ab115ce21fc1118ce5805207da670ca9b06ea027c2a8852f0aea0a3428b81b50f1a05fc5738cdb844607da659cc9719651c6e04d8375194e2b5428b8c2f14e232240368ae7057e1c6c670809f058a02c466d8a9b196605ac43d8b0319c705cc2184cdb830a0394558816708ce2c0c0db8c2319b62bfa670c1850aa214bc2ba885388ce06da38dcc2f19122b9c5388ca715aa026c27280b714b2337c38d884383ae143a38dca7109e209fc563820108ce214c42182930e35337e27684e508ed3376023806686ef0ddc1bc8afd091a0b54202833281cb01dc0724cdb80da0dac2bc85330b5215cc29585af19b20dfc57e848d06920b541974cd986d610c421a844507a6) (ReplayFast.packedGroup 6 0x7cc06f8a9919a22a12101c1f90a2e2abc101807904d305fc0fa415382a60554152826d04d2099c101807709e2145c454828101be0522101c1f90a2e2abc03c81f503e6005c0168189031e02940588219044a0d045558aad15622b0455b8203036a01cc1b88a690af202442ec83430aaa16d419782d3156a0d5455c84dd0182133404f82b7149132d60e5850e8f13073c28742a383f209ec6518a8085430ab416681c705122ab20aac2ad09e2055415a82af137e0a8413f88f505261e22150c4e5059a09be0ea850e82ab0ab44b482b103f2245416682590936330a0a9c2a1054609bc134826702aa054c65a8a51199e29a410081fd1556074c5584ccf8082030c61f4cbd883a2af20a9c1f91566296c2ac8a730186054c67f4559840207f456481d315f1055628b8cbd156601dc0728a9d0292325c06f8a73151202dc08d8cc700ba14e429d85f90bf615c42ac878d15ae0554539820103fa2b240e38af882ab01dc28b8155151203c40a5814482ab01dc28b8154998f01dc28b8033006a29cc544815581be05540a34cbd8a2e32c465a82c1059607e455881fd14d213c46518a810502049c3974cb589e21ddc072822f050232845438a9b023a1cba658c22b043a025a651c0c518f5326e2ac85fb0a751ed611787b909221ed263bcaaf091a2ada628c0cb00c9309e6138a50884b04d42128abc989708ac1624a9f89da139426184bf08fe11ca54ac37d016528e656981b9036a11940c08af503ae2b124f4c383086108be1178097129f08ac647484385aa003a3bbc0df10fd08ee25e84c3098a0d8c11d44b19896154c2bb809f096206ea119c23319de29ba297c0c300c9149e04f85510a5e15d42a685270b06145c1988ca308be32a415f883b058e12a411e45ad80f2088c28b81f303f2328a2c4c467037115ce54c8a8514ae14ce08d810a8a5702f405c8a4a8467080c0fe8ac483d717d429e4183891a2b6a088c09f1982044204bcca70136025c0c1877703d608cc56d423587a60f5c21a8ae084670dd454b8ce10a2e0afc64782c70162088c2d68ad319aa01c4536809f1932153456e8527099a160c11e41eb83d6060c04d8097194e145c27684e518f20afc63b8c8f015202c41118233068211dc00c802b059e0b5c43f8235153e2a641ba8467066215e429985a906060c440338a4e846f030404f4235996e0b1c14682351962334c667806714ad08d628b878d0ae2149c2c1846712ca240c25381e7046d08ce0c18517057e0b1c63b8c7903d61ddc04d8097154208cc1468185036a15c42938583046a02f405c8a5f193629d211ac517046a08f40f384a7121112be27684e509b611bc6638b2483d7145c15f818303d612bc6748a98895f07ac653809b09da139423b894f19d22b4a119cce915d907ae3bb8183012e329c0388c7704662a8456d8185051a1e342b9852b0afa07ac0fc81fd14ea31ec6688a8a8467329c0c18c8f016202a42728c7703ca01c4163809b012e13b41a08477005621fc4218233152e16242d681d706ea314452a423389ca13b423b823309ba32646118cbd095e253e2338883851a2582257ca6706ea3352119c88308ce290c257823303fa299a441c28d1955210e26d8cab11060a34421488395c6132c2308a42908713b427284db08de2a9c265846314851dde421809b06e2060c04b8517057e31dc64782c7015202c41118cb5153212344418cd514ce325c54989e903f207ec54a804b011a05cc2188aa5080a1ddc4a749e980e627a23bbc4f102b21ddc140829311b9220e04d8183191e088c65a8a99091a02c428b82bf012e28e443d8c9702e630bc533843103fa2a9444b8425110528e604c809b0306323c1118cb515321234421837100e6025c5498cbd1846137451c8aa2996b060c64782230162145c15f8843012e026c65a816302d60a346718cb1197a123461184dd157213344b34ce390fe21ec06f817308622bcc547848d19a304743a24a39899a28e265acca7191e088c28b82bf058e210c04d8371064601cc04b828d199e338c6688a57091a33543c6894f149615d464b852f14a2154461e8cb5013d334664782230a2e0afc1638c7718f20dc40eb82111936335c668848d19aa2154677c1fb14d533466688ac5195e2a12671c4ed09ca136c2378cab091a2bd4663c4cb08c6258a655c96912ce12a44b0484381360dc40398183012e329c28b84e5152e33a4569848d057e31dc64782c7016216242d68c5110862952628c0bd0242027c6418cab0a9a07e4536852718f614e45418893806a01722d6c16302d62ab45708ce310f5162656984f104222b0c13f81fb108a2154149871c8307329c28b858903050f762338ada83070f74072809b012e329c65b88930b5a277c6288adb00f60dd46708183094a12b464084dd19320de419c8a6d067a2b640fe803f068608e4663808499db17ec2a34c818a2e28bc4d081e7026a31f664082388307329c04b8ce1013611845718c7d0305338606080b9197f2b7464c8a6c8307026c6538375012e32fc11c85830a4e060c4418a2b185e326426e4cbf83f607f45618a6d03ae326452a84dd15ba0c5c4f54c7d899a12a456e8c99185e29b40fe889698a30f74233809a9473061428b8a2b1472149c2c18c7d047916b607283dd194e026c2d689df88ce2ab22d6c09b112612341b880e5196e))) (q (ReplayFast.packedGroup 6 0x343c03d8381067a0d041a182cf05ae0d840628d11016608945774d0f8a2e2bb458f8079044a02fc6874d1386fa13b427280790b2a089425f84c309a211ca688c06f0acf02fc18b85669a1f07dc18b81891596343604f80371a1715440f580609a132cdc1eb8aa89a0f13bc27283e715d22a645798af707ae147450a4d0594f232645954c5d8a2e3172680ca7d19322cba540cb0f161629cc2028a8099fb2bcc5378aef080a32645764cf1853e0502677c29f065f123463f832e99c72a942028aa08a5b17d42964ce1868232d416b8b068b0b32dc28b8ce11326050406d858499c31fe414f8a9915e614741eb842899ab073c26c4cd386860cf2668c3170236017a666c3430725332608d810c806300c40304cc3821631dc5604cbd94ea29f42028333891a0cca65ac54d0bf214e464dc03906220182645c34115d90cbe0f684a1065d31fe14f800b001a050419581ee98bb0f5c28e8988986f0c746734ac787ae04423aac3750ea92a0664c8b08937f32dc557896f830a24524b4c3170731254e5748aed0a3a10145144915991606da12ec08104ba15e2487c2b10f91215628b8855055e0acc4c948978a2e243c4de82b512d90ae614f82b890f30f4c21b842e90d3117c261466195ee081c568456385162c222a0c5410bb215e40da8009000619822a0c5410ac63332255c4ab0371215628b8953056223fa415caf9051e2a6a2c0c55503d217642c0481d89a612f209fc517158e2b9c03c813e8ff31fe456042078312081a3fcc29f15ed15a60b2806f0ad11f760d781890425166e10c8ad2841301d428b820903e515a615c81390b3617642b4474b9a02027a078cc9b01e11c76573829f15f11c6e03c8594840f145c03c820703e9193e05b808100be19360f5854888130ec420d84088c0f016409144b9897213b4272846c8ba3145c10b82150b9f08640fb45958a2e16522a5c0cd00d109762ec854a841b00cc01b8a691556031c106825c8b8301d4063820d0e35167e6508ab08b2b063c11081f68b0b2a9428e8aa889c3086c0de4355862e09be04f8c7f00bd09b602b8878828b135425f41238436317208fc5fd0ba1042e27885170216193c08f87f90246052406f87dd05220a043e24123821620ec28b87eb023e1fe415882bf1565047e136810b0a2e09bc08f8ab30fba0b1414682271559047e137826d0216209441d864d0c9e145c0a48145002a037c0b9816f0e2620ac032841d06aa10ec091811f14990d5620e85dd0bc217f42f185d10c0a1024270852284df145c08587eb10760ad43ee426d821609bc3e284f10502039c326887904d90b4e55980e5153909be28b810b0c9e09bc5498149002a037c3898a7f024e3104527426f84ee042c412883b09ca0394389829705a61fe42df85110c0209bc2e7881d01da0eb4540840901ba040420e817310550b4e085882509ca14441f4826f103a03b462f426f8216209441d840107fa20ac2178cbc84db2a4c3bb8a7e840717f42e0410b82160554101826d04de0b4c1aa80e5153a2be428b8149028a325c014802b01be052c5398a8900da02e401d80810a8e17ec2a785850b2a07dc0588225068208e45898b09099a0dc4585809f184605ac587459589e2084c434828110aa0a44422435595f2145c1638149028a325c06f814b14e62a2403680b900763322169c2d3045f0b1c28b822e84db080c28b8ab306aa0b1c117c26d045e30da1aac20315660554169c2cd0543145c15042a3899a2672150c26d12dd09be03c80750426199a100c5170f1a06d41bb8aae82ab042c650815504022acc137824b04d909be1008ab302aa225c15a885484db09b415782b5137d09b64b482b112290806072807702aa145c100824b112e215415a8149153a037c544811d0e390806272815504da24544df82b504022a72136c15504da0ac4157896884db139454e826d04de13c413f88a9052e1d12136c4e504030a343c48ad682ab13c428b8c3710c6092c11f896f02aa0804072890505662a74146829115ae22bc0e3827e840309b455941558a2e0b02085c2030215054e2fa85750f19042e0a9810b02aa2acc28b868d03f213c4136896f048a07cc55782d305422aac13f8201115e0a8c53442d38a2e2412136cc370a2e08be159890482ab145c27889050d1a052406f82810e960a4c45741538216054c0aa81f9054a30dc28b82cd12de24141598af905a62ba20aac10b02a6145c5598ab1059a0b244b7415383f232240aa8aaf156207ec0fe8aab14d2012c28b81530e95055628b80e50eee08bc54d8a87023a1d2a0a9cca31502049c6208a50821f13f420f85228217080c0aa8ab310fe05541368ab301ca2a740fc82a515d20d5456b878d0af217642b1896902a616542cf860701ae037c544811d0216043c0b584fd0a450d560fc82a515d20d5457c82d383fa0b4a1aac4f1038e2b2413f88a90336256a136c15504da0d5410180e5051a2a722dacb0906e22c4a152c0770a2e0a921aac20309ca2b5c1aa8cb515910d5643f820300ee07e42728517005207d457481fb0f122be2169cc9714e509b60aa8ab3040732c4647415583f2145c156815504060ad415786fd137e09b455781f304320b32136c6fd03f2145c072826d054b07d4014887e84db0a2c54c420382aa0ab40fc851712d20ac4101807701ca245416682450292) (q (ReplayFast.packedGroup 6 0x1fb269dc51709ae12e45928461133534d600d840503fe2bb40f585171a6a34e62aa85d90bd6154c2f48599164e0dcc0b3829f0a3a0aec1638d3905922bf269cc977014e2c9c13184c509ae12d42308b2484c7145c4cf84ed09ca098c4d081cf094a11b44cd4977964e13b427285171a7507fe00d8405164e0dcc0b3806f12ee02f405b8afd041229d20f5c01b080a2c9c1b9816700de2c7c05f81ff013e154c2f485991a722bb40f58b09044e08746588d3795b6149c57e41eb880a2c7c5938517053e14740f5821b1a6d07ae20281eb164d34ee23b83dd133534e61b9806f02ce2c7c05f809f0aaa17642f58b27044608645848afd0a3a1334259849518f907fe2028b1f017e006c593837302ce01bc0ff897715da027c2a785fb0afa346c02c8d39194e2c2269ccb1f164e145c14f851d0d2202cc0688d3789ba2bf426689a09a37145c68d8d35858a2c2268dcadb030a01bc14f8d1b03d125de28b80790b2a07dc56d817f07ba24520ffc01b070907ae14f81670a3a0af4202807f85122b6a00dc06f003601fc0ff807b07020cf468c834106862bcc16782d7163200e418889771656326453c80b71a46087c1148b0315c207f40c281e900c207ac2bf4d2380f60e041a080211917348c25f497780de02fc1b384d504562c3c0b28d0a89ab0d9c05f84bf0986131422f839518562c6a0ffc07f00de2c8c0ff84d5043e08a4115822516062b845878af3017a06140b2837d06da245422f84650976134459a44d583fe0df403f8b2300de145c25f84d509a22c0c59a8c8b0986117c2b3c0bd06da30da0ffc07f164601bc59580bf06ca159c058821f045208ac1128b0315c22c3c579818502ca245422f84bb098a07fc63e456780fe2cac28b856712ee322e0b28c8a92ef130c22f807f164625dc681c36505aa2c6e18b83028acf01fc5918b2b0a2e159c645497796460d9405f806f0a69159e03f831705aa029c0558365017e006c0378165069e2bcc04f854d0a9e15442fc85fb0bea16dc2be85a70606117c25e84c5072a0d0c1938345069207b458c8a79084707e4681434f8a2e07dc0c48d0d159d01fe0378167080a01fc05480b1043e08a411582250ace108c5748b0915f22b5c19e834f068202f468e82cf19e62c4422f84d10975108e2b3838700fe0894114821f016202a42028167003601bc211833d19320d3c1a082cf1a5e34cc69a84d1073625dc18e8311163534d625d845f19e70dcc6798d309a6702f405b8a709a63169c2ba830306220cc456c4d2f82ce01bc67e8aeb016e00cc1b98d2e88470894114821f01622bb457e8adb017a108c2688b251a3b02f41b98465186d108e0c285170976117c0db89150aea108c2fa89a10afe165c0f482310575159e03f8229043e02c4054840502ce006c03785671a3a0cf41a08343059e0b5c6888aff162a02f41b980391a5f0c44685cd0b013d34b62db83949a4f0c446734d1d963e2bf456d80bf06d2061404f89150a9a153c22f85f90bf612ec2c1857d098a08e468dc49503dd159e03f80ad0acd25de28b897d083a25da03fc405003601fc1c3837d097e130c26a84d108be345c68d8d290c770df425f84d51a2e145c0698d1d0166016454f863a9a3b2bf428b8d269a37059c0378cfd15ea0dcc05b8c369a2f145c03c81f7003e346a03fc51900fe01ec1c08d1d067901fe6978d17080a059c00d806f19c62c7c06d80bf06d2027c2a6854f0aa217e42fd85f50a7216dc2b2857d0b4e04e46968b1f017e02ac0538317012601fc0f44d2f880a059c03781370ace01ec1c080210681345e202801b0a2e015c68b837d097e135468d8d2315da2bf406980b31a4f01d453a821303fa1952691c07b1a460cf268dc51700f207cc0fb80b30312346a68bc057003614642b38d27080a059c0378b1f017e0da404f854d0aa217e42fa85b70b4e345c696c4bf0986131422f8d2b86d202fc18b839908360c1a68bc06f080a2c7c05f816706d2027c2a885f50b4e153c2fd857d0aca15342fc85b70a72015c05580a7062e024c0f4807f0272035c0058d158602210e1e981148127000c030407f829614640fc807f011a024c026835880ff2c7c1b485190a2e0d7453a807f130a10741c9456782ce345209bcb1f06d2343a00dc135026e159c00d80ad0456210c587401b8a2e006c645c2c5161d006e28b829f10862bcc00f801b03ed159e099813500de322c2b383871a2e087c115822515022ba41b98af9016e00cc0fe874b0101345e2b3837d097e345c694c07b067a0d041cf8d25804202ca68bc56706fa130c22f84bf09a21354202813500de2bf459280bd06e630da2b3cc8b00de146468b807b07020cf41a08343059e0b5c1b0807d1a4a08ac2b38a809a4b345c03d8381067a146468ec34105ae0d840108d209a2f322c2028d249917101428b829f1a2e007c00d8021015a02bc0fb8c8a908701bc28b829f15e601e411281f31a3207dc591817f03122b3c01b884316560df468e4843817e0d9404f854f0bf614a44214d2780f60e0419e834101660b5c06283609a4b145c6258b089a470e7c0594d21818a02ca68fcca115f9347625f80b309aa346e06482169a33145c03c822503ee00b41c083409a2f0a7c2028133026a01bc1b98d15070e0df46898aed19fa01ec19e80b700660d0c3a580829a2b0dcc202806f0a32) (ReplayFast.packedGroup 6 0x34f459647ad89da139428b8d3e824707941b98517013e15342a885530bf217d42f485b70b4e1664091839d0a3a0aec34787ab19320ce43d68213134221941188afb062225f23d5c2c915fd1a3e28b899f00f60dcc1c384dd1342129418b84b796360c1c167841b199a0cfa1cec373013e154c2f485990aa217d42d3854d0bf216dc2a28b05073a0d4468d439d80f63404597826383fa0de412fccd30f61048e1b9809f0aaa17642f585530bd2166402c85170f520e7428e899f05760b1c091845f094a070c66a89a08247016427684e50a2e12d44cd84c508da098c0e780c70246085412f439d8f520dcc04f854d0bf214e402c8b2f062e091c22f81c5030e2b4415ec03700c1091e18b8ce6843b07fc0f5801b073a091c15e80bd016e02fc540821d13110af600d81eb03fe0e74123890900f602c41a082d7059e0dcc0b3806f013e15342fc853919e6119c64d8ad8848f01ec058834105ae0b3c27284ed08ee07941b9816700de145c156829f045a091c04f80b7017e340428e899b08ce32fa123c4e509da11dc0b38517057a14744cd899f094a268412387ec857b154c2f485990aa217d42d3837315ca2c7415e831108420c021cec1eb0d1e0e7405e80b7017e2a046508988873b07fc00d868f121207ac03d837302ce01bc04f854d0aa217e42fa85b716260e7425b87ab06f20d040108c5a896f0dcc03781671212027c2aa85d90bd615442fa85a70a9a17e42db8a3508ce34ac24784b6946b0e1c26e890900de2b542668c8114910e762d3807b083a0d443d5833906f21eb419e834100420b3c0598d31073a12b42548a349627006c1b9806f02ce1a3c484809f0aa217d42d3854d0bf216dc0f587a90f560d445894d0b88ce342a589c06f02ce027c5898d0b99422b5a589c5550bb217ac23386908f5301ec3d447ab8a2e0b14585468f803613940f584ed08ee07fc0b3806f0a2e0a7c3d5851d1336267c25289a10f5a1a3c05f8b128d1f147428b899f09ca13b423b899b094a26843d684dd06e6027c2a685530bf217a42db859905760b1c34747ad86f234a2347c51d0a2e267c27284ed08ee266c25289a10d1e01ec28c87ad067a0d040598d2919fb0b5c06383608f5b147428b84e509da11dc4cd8373014e0de42338add0a2e267c2528317073210dc0be47ab8f5602dc05f8d008f572b940c2807b06e6027c2a6854f0aa2154c2fc85fb0bea17a429c85b70afa169c2cc81e90f562c1465a81fd05ae29f41a9833e8f5701ec1b982bd06a22cbc3d4c37901aa34941a04351862e01ec210841d06020e4c1678343067d07fe0ff8351072f1c6c6538ae886a3006c0ff890903d601ec1b9816700de0d441cb80b1044608641a08ad715f20b5c23380bd1a4e2c1a1cbc351003607fc48481eb0f5e01ec28b81f7005a0cfc1a1834106f207cc0fc84e509da11dc1b9816700de027c2a685f90a8a16dc3d88d1f06a6082404584dd0f5a10743d487ab072e2c4e2338adc8f53129c2548cfb02661ea2484c09b16250d460ff8ae9191e07ac03d80b1067a0d041a182cf05ae344469741ff83d601ec1b9816700de0d44058834105ae07fc38d821b15d62b9c01c8311017a342a0ffc1eb00f60d440588341005a02b428b8909043207d40ff8995817a02fc4c4cd3319322bfa0ffc1f9003613940f584ed08ee01ec1a082d700560cf41b9816700de145c277809f0a9a17e429c8cb50a3a1eb464c81ff133e266c25289a10736265420d898902260f9a0ffc06f013e15342fc854500f60cf41a18133010e29b4538846703fd1eb628c851706c2137404587ad0266267c4cd84a5134132d664d8b1c921307ac03d835101620d04167833d0686006c57b8d11121202dc67e435183d6006c1b9816700de1ebc1a8871b013e34dc19c8cb515d5350628b897c9a6f1c6c577831706e601bc0b3809f0aaa17642f5854d0bf216dc57b851d0d22117c2308af51a6e137457384cd149234ee24983949a6f016469ac1cf03851a4634884b68f5f01ec28b80b5017a02dc05f8cfd03ee007c059837915fe082453b4351803613940f584ed08ee01ec1b9816700de145c04f854d0bf215141a8851d121207cc0fb81f9005a0d0419f837906861ebc099899f133612944d084dd0412347c3d8c03301091ebe1a181f9013e15342fc854509ca13b423b80871a3e082404584dd0f5b1ec43d784a50f59347e53b8a6d062e29162338ce69213147400d837300de059c04f85550bb217ac27284ed08ee2b4c2338a450d23123c25a435180f601bc28b8af703e607dc0fc802d03120cfc568834306a200dc0428a7c83d7101400d837302ce01bc59381eb0d222bb44848b09044e08746588d1f1a6d2426202869115da07ac00d8b2706e6059c037829f0a3a242410d8afd017a027c2a985e90b32346e16482ba9213006c2028b270a3a1a44576829f15b60a2428b8908857b0a2415e469180360dcc037816703d6101410c8afd017a02a42ca8b2704462c2428e83dd03ff027c2aa85d90bd6131c25a41eb83d6006c2028b2706e6059c03781ff15da34d43488b091a3e027c2a785fb0afa329c68d4d1f817a347a348caed0a2e0a7c28e86910d1e316a69ac01b080a2c9c0ff8aed03d60dcc0b3806f09da139428b8d35013e02f457e8ca116120a7c28e899f12ee34ec4d084a51a7f266c2368d3d839e)))) (q (q (ReplayFast.packedGroup 6 0x18ec21884c5163e10dc4b441ed837201bc0b2809f0aa217d42d3854f0bf615f42b2854d0bf216dc29c829f0036145c63f864d062e0dac1808343064e0d241e980310d1a07b421a81f9014e0e0c0488a7c83ff006c27684e510f22c9c1c181fe90f306e40378165013e15442fa85a70a9e17ec2be85650a9a17e42db829f003631fc42984cf0c9a10d4218821f07a62cbc180844310cb0c6c5994853862e0dac180832707a607bc21a818507062b92326c4cf086a10c41e9830106120c6c22f84c30b332cbc2218b32899f0dec1c18b2e86d70c5c1808879072506e60b2801b00de145c0dc807b06fe0cf41a08343005a0b5c1b584cf1a3207d40fc837506ce2c746808cb50072193404244cf86ce308c577436b86fe10d41e9807b06820b5c167836b0b2a346404f854d0aa217e42fa85390b4e32d418083090622119c56c436b86fe01ec1a082cf0a6a16620dcc01b099e06e41b583711077308c58f41b9899e059400d806f013e15342a885f90bea16dc2d381b90e361fa6576871b05aa16641bd87e915de2b9c2668317073221e41804599886a10c41e9830106360c5c2cc47e984361c6c02c837b15de340c22f84611a6a2bd20dcc4cf00361ebc03c806f02ca027c2a885f50aea169c28b856f15b60f740db81b902fe003414781f706122a8405687b187a6045a2b7c06f013e15442fa85a705aa1ec401b80b1086a10c41e9830106360c5c0cecadf08862b7201bc0790a9e17ec294854d0bf215bc29c806f0a2e07cc0fb81f9002e00a40bf8189158600dc007819d00c2036413b831b06222a0c56f888515b11ec616a8079013e15442fa85a70a2e119c18483d3086a02c40fb817f122904c603c85170432081c10281f303ee07e40bf813083d70344059413180de027c2a785fb0a5215342fc854503d600dc2bf8adb14da0b5409841eb8a9e17ec294854d0bf215140378acb03d629aa098c13101011ebe0378165013e15442fa85a715da2b4c16a84670612340c1e98aef06f610d2267c01b0d162c9c2678af702ca01bc04f854d0aa217e42fa85390b4e1eae16a87ab06360c5c5998b2f0f5b0dec22184308f5701e428b830100c20f4c0198037086a29f456880b110a51a462a885f50aea2bdc03c859515ca145c3308219030207dc0da801f00520a3c0898aa88d171a2c347c36d06ce2bb46898b1e8d170594037809f0aa217d42d38383086a0f4c21884b305aa0c24180845f06360c5c26182250b332bbc2218af089672bb46898d0e88c70e0c10ec4ed09ca07fe10f84bf0986134c2394123851e044200dc4ed09ca145c00d8123166e07fc23184b3084a2c3c10e81351942329c04b8ae108ee119c3f4421d966e08741ba806f030a15fe2338914884b12cc0378165053e1092259c0b7017e3412212cb37084a0dd403d809f0a9a17e42a284b31606339c2638b2b19320de412f8a78898f145c1c384cd09ba2684256899c8967109459b8375013e15342fc85510bea169c2ba84b300b2153c2fd857d0b6e086c3d48b2b098e2c6c22f84611a6a2cd2263c07b059e003419f81ef06863504253839489672cdc1ba84ed09ca145c5708477030a119c0dd868b060e0a3c1e981171549118e00d8123166e07fc1ba807b00de2bcc2ca8ae108ce12cc6748b0f02ca118a259c12315e607fc05e87af04322c0a231cce7084b0c4418b8b1906722caa0ffc01b02462cdc03784ed09ca145c59181ff017a02dc5818a7919422c3c1028af3091a0a7c212846308da2cd4230899688c7145c0e787ea884b145c4cf80bd160602dc53c820515e602fc5958b3715c206140f7857f0bea15d419884a908c62674192c4d716690aee5708b3709da139428b826388ee08262338996840b086410441ff8036048c59b8b2306e207fc5878ce915e61234102821d994e2b82102c01b02462cdc6748af300de04b428b8ca11606025c41d8527084a1faa0ffc01b02462cdc1b8806f02ca027c2a785fb0aca15f42d781ff0e3633bc57941ff8036048c59b837100de059404f854f0bf615f457081ff15e6123414f818503dd07fe091801b166e0dc40378165013e07fc58184c700f2145c63e81f903ea06241028ace83ff01e42a785fb0a5215342fc8545024601bc28b8219041207cc0fb8a7903f205fc0f5c0330f62020419281318262003a091c01b03d607fc10e812304c602dc05f8ca71501098e0ff801b03d60874091890900f60dcc0b3806f013e15342a885550bf217d42ec85450b6e169c2f582bb194e2be41a88b0b04c62a0212fc1fd04bd0d461a884cd096e12ca15dc01b06e607fc0f5821d02460aec48444b780f60c5c1ce84a50b310e7618b807b096d0aee10d87a900de059c118809f0a9a17e42db85510bea169c10d82bb00f60c5c1ce84b50b330e641ca841b06860c04167833e896b12944f6439d813e15342fc85b70aa217d42d382bb0aaa17642f5869085771ea41a8823199422c2a091c16700de0a7c091821b132a01ec09180b106820b5c167802d043607941b98517013e0e742a685510aa6155428e85f90bea17a42ec85b70b4e16642f5868f05761eac64c821310ca08c428b899f00b2117c25281c11342120c26d4231896a0c0c118831115f5048e02c807b024602d405e80b7017e02cc68083790a3a2bfc3d680bf00f6016405a80b306f202f457f851708c2) (q (ReplayFast.packedGroup 6 0xb0418282c70b15131e19b8347003604c421a83d30862003427684e50a2e131c18d87e504560b0425f84c3058e131422f847309a221e457f83090b1716ac11e859d0b1521e616782d5106a2c7a3f2cb0b08862c32263c337003604c421a83d300de131c04f854d0aa217e42fa85390b4e21e418044c7801a006c09a84c70b7708ac2abcc231615131e28b8a9f0fc90cde1a3801b026210c421b843507a600340378367062e0cdc4198909194e2be426683990b7616f42fa859d0b4e155c183809f026a131a419c22913050cde18b8367068e006c0988431086e10d41e9800d00de26044848833026a027c25a833690671394276847712fa20ca4c0c31706ce260c115822515d22b5c0c2897b06020b3c16a8835161125ee2d185a90bf217642db8579073206dc262845f09750d1e00d800d04620d1c00d81310862031c00689810262006c21a83d3086210dc18b836700de145c16a83010b46169c2fc85f50b6e15441c98327013e04d44bd498386ce12fc26184c50a63117c2984347801a006c1a38231984608c20cec375086a0f4c218819d059e0b5441a83dd065e0c1a41ac07b06810e5e63c80b2833b0dd421a83d308620c04184831b08ce06721a3c00d026208744848d0b0262006c21a83d3086210dc006821d12120c5c1a3833706ea1394276847700de0e5c419c37519f614c61838c2b07310cde1ba854d0aa217e42fa85b70b4e0e4c180830706860b3c19b83dc868f0c5c0068131043a24241ba84e509da11dc00d8431086e10d41e9806f05aa0c042d185a70bf217d42db855107320e4c1938347072f04d404f4347898a145c4cf84a912f104c6006801b070624241bd84ed09ca04c4585834709ba329c04b8add08ee119c4198835094e20da1a3c00d00360dec1188131801a006c1c1890906fe0dec1b1806f0a2e0c5c098839709ba14c46538b0915f21234266899d026a027c2a685f90b6e0d1c1ca453180360e0c1bd839709ba00344848131062e0dfc1b1806f025a13b4272851708ee14c424684b5013e04d4429c979133e12a44ce453195fa0f7429844b58aa217d42d3854d0bf216dc18b82d51a060c0423383d315aa10bc2668852872f003400d837f130212d4006801b070624240988317072d12d600d837f001a12d44c0cca1161112d61b1806f001a006c1c18909026a027c2a885f50b4e15342fc85b7062e0b54681830107a610bc21b8399095212d21cbc517091a25ea098c00d072e006c1c1837b0262137418b800d12120dfc1b180b1015604b427684e50a2e11dc2dc81f303f215bc09a897912fb119c2638ad492f3145c67d89988adf01bc2b78afd099a31f22dcc05b15ce2b4c2338cea82630034098871b12f104c6006801b070624241bf837b016202ac27684e508ee04c44c0807d12fa00346508a7280fb146403e834906ba16e24c0c51715da0f7458481f319f60b0412989988b73145c4c18985095a2602098c00d00360d8c0378135026616e40ff813112fb08144bccca115d104c6006801b070624241bf8363026229ba2dcc00d00360e0c484837f06c604c457641ff80660b541a480830a92151c2fa85fb0b4e16e41b541ed851e1234482400d8036003405b80bf12fa01d405e8969110a0a7c05a84ed09ca145c0ff8431131208740f68d0108ee326419e8add06a61114233868d12f1262602c821b016507fe00d837f03fd25f66118a7683db08746118b1f165e12340f6496998462bfa442cc23107729dc1028aee8b332bdc1028a7c83ff003405f80b7017a006c28b837b0706133c58f8aff14ee0814577829f091a07b44bd80bd017e2bfc28b831d0fd6073c59641ed89da139428b826315b906e61148598812712540f4400d8126006c006837f086206e41ba836703da07fc11480c71a4616662cc84be83ff01ec1bf834105ae308c0ff468d86360c4458b41ff95ba2c5401c831100c214e42fc85710d1907b6648801a8127006c006837f086210d41e9807b06820b5c167833d06860594037809f0a9a15442fc85f50b6e169c04940c780f60d0416b8021067a086c3d480b3018e30ea049c36b06020c6c1888b1708862c52006c01b001a0db41b3883a801b06e40378165013e15442fa85a70a9e17ec2d7857d0aca0a7c00d81ed03fe024c21a843107a60cbc0068300865f0c6c18b8b2108862c7a006c57d00de003424481ee812706e40378165013e153c2fd85650afa16bc0f681ff065e15342fc85b70a720a7c00d837b163e0c5c04981ef110a2bf42668d3a910b0c5c058805900de059404f85510bea169c2a685f90a7221e458d845f08c2070c0e78b2490f300140304853886e0e62197c1ed037201bc0b2809f0a9e17ec2d7857d0aca07fc56d822d87ba25ba0ffc29f02ca01bc19741ed83720a7c00d81ff045a07b45938383045212fc31d8599898611ac26f41ed837201bc0b2809f0aa217d42d3854f0bf615f42b2801b18fe07b40588229086a10c41e9830106360c5c2cc422d83fe06e40378165013e15442fa8575045a2b6c346c2890f1908b60dc806f02ca027c2a885f50b4e153c2fd857d0aca15342fc85b7053e0794156801b18fe214c267864d086a10c411683d306020c2418e831b08be12ec346844309a22cc2346c445165107fe0dc806f02ca027c2a685f90b6e0a7c00d81ff043607b45938383097e) (ReplayFast.packedGroup 6 0xb5419941bf8a2e264c4c5841f130d04de09b81190e3600340378517062e06fc0b2816715d224241bf8b0905aa123417f898f0b6204bc2fa81ff0f4e14f45398159151200d4093805e837f04dc006806f013e06fc2a785fb0b5e0c1c587890906fe2c2416a82fe860f046409b806f013e153c2fd85650a9a17e429c81bf062e00344be82bd8e362bcc1bf82478aa217d42d3854d0bf216dc38d87e90d2106fe18b81370232086c02c806f013e15342fc8539060e2424123845f08c22c440e781bf030e0af45644307862e003428b84c7070e046410d8d36826f0e0c09b816782ca059c587413780de027c18b83810706046410d871b001a01bc2a6854f048617e42fd845f0a7216dc2b284bd006213141ca8399026e2c3c4be8af2826f0d0c1c0824308be12f42a885f50b4e0c5c05380ab001a04dc2218b0905aa0d241808a73083e0c1a221c00d0a2e0c1414f841f132504de1a183810486117c25e8317014e02ac1c3800d00de2ba409b83050692107c5378307904e093c04842438aa217d42d3854f0bf615946818b1b00362c2208ccca1023106ee255809e8233003408c81bb16160354183836304850c1e08c81bb060e0dde2ab8b0e860f04640dd8b0b01aa00340b38307048705144848ad709da139428b846708ee1b4c36b8a25131a28a405984a70432289c574824303ce22020a2c21f02890c1e08c81bb16162b5c006806f09da13941bc837d161211dc48482d508ce027c5128a290aa2129c2fa8a270b4e135c181831d162106ee08c81bb06c60c1c10e836308620034096851706ea1d5459787a90672110c10c868d0ff225d2183c30706e60dd459b430786c608720ddc1bb02320ddc0b2806f043a027c2a885f50b4e067421a83d308622cbc2218865060d0dde00684ed09ca145c05580b106f60e0c1bf84cf15ba2c7c23b8467144a2634514848d0562129c3d789b9144e094c0f941bb8232003428b81bb043a0ddc5708add15ca147406a89930dba1b7c059829f0b350dde0b2806f0376087404f800d09da139428b847706ee119c3698a25131a28a414f851d094e2bcc2c58a2686ef153c2fd857d001a01bc28b8691053e0614049898e837704644ca816500de027c2a985e90bae003427684e508ee06ec5708ae50277147409d8a2905fa27820ddc16500de027c2a885f50aea02c4055800d0a2e266c233898d14520a7c15a851d15e60ddc0dd499b82ca01bc04f80b1001a145c59b8b2f0d220de469c8999853e122c4c74995816202bc0b2811900de0e041be8b1f16562b7416a809f0aa217d42d3836b19b20c243d88aa286d7117c23284bd09a62cb208cc36706d62b5c08c800d132a10d4218821d07a610dc48484ed09ca0c5c2dd846708ee168c5148a250bf2129c2db8398932b0034037838306fe2424584846705aa340c17f85a50bf616ba1b5c36702320dac21a83d3043a01bc0b2809f0aa217d42d385ba930b01ec19e45bb862e0c1a1b5c16502320034037838306fe027c2a6854f0aa217e42fd85f50b6e16bc2d3898515b62b9416a85bb06d5261618b84e5070613b423b80af00de059404f85510bea169c2a785fb0aca003428b8985053e05044c680d70016036c233830110862aa24c2c06f02ca027c522869092fb0a7c3f2c141000201822c5c21904a9161604f854d0bf214e403080031229095628b807903e60954059442981a205e217fc333065a2ba41a4820514e504ee28e84288233003403784ed09ca0d9c18b813b043a11dc08c8b0f15ae24240b38467013e28a4512854d0aa2129c2fc85f50b6e169c1cc841f060d046609d821d062e0d9c006806f025a059404f854f0aa2154c2fd85f50bd215942d385d7060e0f4c06882ff00f60d04010802b0166086408c858485ff15442fa85a70a9e17ec2d784e509da11dc1b3800d00de0bfc58d858b07ba119c19685bb86660d242d5cad3040a29b22c5c00d062e145c34884c7853e25d217fc2d505fe2c8c59383478a3a28a2183c301060e0b3c16a883507ba2c9a09dc31706ce003403784ed09ca04ec5878ad702ce0d1c484847708ce027c5148a250a9a154425385f90bea16dc2d38399083e0c1a1a3c0b106ce01bc1c08b090a6a340c22f8465097a134c588433794e60814574413b862e0d9c1c3806f02ca0cdc1c2809f02760f4c1a3806f02ca027c2a985e90bae153c2fd8565016202ac006812d0a2e1614684834f03ee0f5c0bf857f152d04ee2a885f50b4e153c2fd85650a9a17e42db8165014e02ac18b8367001a01bc18082cf00160cfc09d834302960e4c21b8178866f05941b3806f013e0cdc1e9838101620d9c2a785510bf617d42b285a700362c6c22f84bd09a604c41a3c0af022d0cde1c08165062e0d9c037809f060b153c2a885fb0bea15942d3801b060104c6098846515c20f5c54b4131966a0f5c553401b82ca0034037800b05aa050414f84b2801b006c0068131017a02fc2ab8ca112d10b0604f8cc1021904c600d800d066e04c4653855682630cdc1a38131001a006c03782c112120dd40ce85a70bea154404f813518461394276847715ba1374233897885830cdc00d813108620034263836d05820c6c188832f0fca01ec1a0822b05ae12fc6948b14858304c41a38337003610d41e9800d0b7613b42728517097e130c262845f08e613445858aff10f2))) (q (q (ReplayFast.packedGroup 6 0xc57f800d00de344c573871d0232050409e831b0622035c06c814b16022bec5438051079203fa001c36700050d4e14f828f11fd09a60fc8268860b01bc006885519050af6266851d145d00c626288550479000e1c38093001a13b4272800309ba00c4653809b08ee0c141a78ad508ce090e44c8a2480630e1c049800309ba00c418b800d04861c6c15e835302ca059c48484350862133418283d3086e14c21a9c00304861c6c0068093070e137415e8031062e01bc04f854d0a9e17e42fd85b70b5e0d4c4848ae9099a0bfc36d839519a62c221a9c00304861c6c037809f0a9e17ec2b2854d0bf216dc29c800d01260e1c26e82bd00620c5c1cc829f06a50e6657b84cd145e0e6428e843708622bca121c3870126000c26e8031001a01bc27684e508ee090c04f816512120c1457c424389ca13b423b838709ba15442fa85a70b760f4c21a812f060a342402b8242860b13341a7424387a6045c684412f89ca13b423b8af915aa2c1458180058a3a119c514400380620c5c1c38093001a06e4001822b153e200a001c093070e00c40dc800302ca059c21a843107a610dc4c0400380620c5c0378003013e15342a885f90bea14e42d38575025e0a7c56b85850f1a0184031845f000a130c18080ad07a6042408b8a9c825f003428b8974823301bc049809f0aa217d42d3854f0bf615940f2800d0a2e1c74342814101ae002c06d830110862a6a001c11900620c5c037809f00023464112886904850006037809f0aa217d42ba854f0bf615942a685f90b0614e40068ad315d21614030845f0002000c25d8141036a1314157823c8233024c57c8ae71a3208943458305160500c61c38093001a046438d8031194e137415e812f02ca059c4848ae906fe1334584848d145504be006809302321c6c0188ca7070e137415e831700de027c2a6854f0aa217e42fd85f50a7215942d3812f06a60a7c48484cd091228aa1a9c00d00de1f9215ec5170e3a2c144c789930463129c4c8412f870e13745748ae715ee13345178a2b0a3a12b45798d0306fe2bb2018c0b10a2e0e0c09780b10a2e0b14018413f96060f5c54d403187020e0c05380b101560c5c006806f027e027c2a6854f048617e42fd845f0a7216dc2b284bd006213141cc8395068608c45918b0f06920a7c53c813d0296023a118c5510bea169c18b800d08862c2416a8231060104fe1c0838302321c6c0588317001a01bc57482bd15e504661c38093001a13b4272811909ba11dc09f816512120d3c266888f15f10d3e5178a2b095a289a09fc0b10a2e0b140498119027e0794037809f09ca13b423b838709ba0c5c1a9834f15c22b5c572837f053e12d41ee897886a70794006834f15ae091c572434f80de027c2a785fb0aca15342fc8539001a04b42c2806108ce000448487f902810c1e57c8247160904fe04980b10156145c0968387062e046418381f303ee062410b81f9005a01bc04f854d0aa217e42fa85390b6e169c09f834f070a15bc3d58b26869f0c5c19f834306a60e542668cb4860f1394276847709ba16e457b413f95aa04fc58281810afd0466058851707060464097c2c502cd04660588517058a0e0c05880ab062e0034037851702322c3c1a784aa82330e0405880ab062e01bc28b812f023207dc0c483051a1a2b22182c317001a01bc15ec09f0a9a090c18285f908be16dc25e84c5073208c620f89e0825f0e0405380b101560c5c049806f013e153412185f908be16dc25e84c507320e54221834316122be41a4834518fa29cc2118b068233029c058809300de2b9c569809f0b0a153422f85f9097a14e42c184c500c208e4019803503f229bc63d8a8481270464049836706c6086c1b68373018e1ea40a28754818f2cac58f80c70861024e097809302ca32841188166848f145c14f851d1325024e650812f0232086c38d800d00de024c15e809f0a9e15442fd85f50b5e169c26383070b16109421880c7048e0cbc16a82ff0c990c1e0378119043604bc04982bd013e01640068517060e0a7c4c986870a3a02cc06a8b2e857b12fc261814509a6117c43c8b2d063a32ca049c12f00de024c04f82bd16160dec58742bd8a9e17ec2d7812f026e046438d800d00de0af4212837b06fe133c17f8b1e826f0e0c1be8b2a812704bc08c821b0e3600340378137013e153c2fd85af0126131e5748b0b12121ea417f8b08812701bc04f854f0bf615f42b2800d0a2e0c1c14f898f028200240494307825e046410d871b001a1a44577851d0f5228b42438aec826f145c1c0837d163e2c2c4cc8aee825f046410d8059001a01bc28b8137060e059465080d102ce02cc03a807b0d0e29cc584812f03fd0c1e650813702321c6c006806f062e0c1c263809f0a9e17ec2d7858b15d2242458782ff0862031c584458b8aa217d42d3854f0bf616bc2b281190e3600340378425086a10c41e980c70602091c0058cf0884b00340378b3715e6109417f8b22898f0c5c08c871b0a7a131c587453d862e10d421883d3086e20ca263c00d0a2e12ae2638af2860f04dc08c871b001a01bc183809f0a9e17ec2d784ab15d2242417f8b0900f63382255c1370232086c38d8059001a04b428b80d101661a1c36f851d0ff10cce1a486b4860f046410d81370986117c02c806f01a202cc03d8243013d04de650813685ff) (ReplayFast.packedGroup 6 0x17e42fa85b70b4e34ac1ca8abd16460d0c03b833c860b000405b80bf14ee325c55c425f80020e0c00d838106c602ac09d8071027a087c28b809f0aa217d42af825f157204dc07281491546035c06f82ff87ae3324546425f8002145c0498ab7164603940a48aa101ae037c1eb8cc9151508c6000838300360e041b180ab0a2e024c55b8b2315b605b607281491542035c1478ac6827704f410f800102da04ec38d8aef155e0d9c03b8231048703444c4423180022abc0728a990a2e01dc0a480df150a046c01a810b07020e0c08c8af3033b0cac0c1c31707ae017c0a2c3010b6614e209ec37d0289031e000851715662ba403b80c6827708740b6821f000202ac1c083830276046400d813c82db02dc05f883a827b01cc1b1821f0002027c2a885f50b4e024c55c813706d6039466c8aa28277000428b8aad018e2b4a08cc0010a2e2adc57680c799ca0522049c00102160c9c006401b82d205b455280e51579003603983170006027c22f854d097a17e42628d2c800701cc29a8d028003003400080b5017a02fc001801b1a662bfc03a844304560df41cb401b9942000e00080bf017a003400d8119000625a41838b02800704640068001017a02dc05f801b018e13b4272800304361ea404989091612123441281cf162211b42308a248127046414f800d0006145c2728092800704640068001017a02dc05f801b018e000c539890919322c24246812f95ae242427684e508ee119c5124003801a046414f801b0a2e264c4c784ed09ca11dc4c684ad00062b9208cc00d000202f405f801b023234cc4b48ae700ea16540974119801a000405e80b7017e006c06384ed09ca1664442833702321c6c10d8af30f52147441381cf15ea11b423089528233000405b85ab017e221400d8599001a000405e80b7017e006c06384ed09ca11dc2338a2514522774253851d063a0c941a740c789da139428b8aff16162cbc41d829f048e263c4c98b2b091a12b458f898d06fe031c23b401b80360df40a28001017a00340648af88037000405f80b7017a0034272851715fe2c2c41d829f0036024e3c487e680372c2c28b8add00070a2447f4001801a024c00080030136329c04b801a8007253c000c001000604641b983768233003404980c9859a00de42a8896801734643474001812600040058ca7012e026c006801b89da13944138825095a108a005c94f000304ec0648003003601bc08c809f0a9e17ec2d7854d0bf2151400680011616242417f8b0900f632641bc825f14e5000609d80c90006006c03781190126000438d809f0aa217d42d3854f0bf616bc2be8565001a145c14f898f13261a1c0a0813d0016002406c814b03d207e40fe81fb0306067401b8247095a109418483d3086900de5488a7d15a2013c01b419d8a2e003414f8687132601bc053837b06f2109465e851d011a2a440278ad08307145c4c9898f09ba08c4597413b8192000c00d806f0232024c000871b013e15342fc8583001a2bdc57482cd059226ec4de84a704790326001801b00de0464000809f0a9e17ec2be8565045204ec0648b0b06fa130c22f846b186e2c42064c22900b2000c049800d00de145c14f8687028204f400480d9029607a40fc81fd03f6060c1be8d23098602cc31d845f08d603242b38a7a83072a3453b8acd0372013c053808c827708a438d8aef06fa130c22f846b186e2bd2018c18315c90006001801b00de000404f85510bea15d42a785fb0afa15942a685f90a720464049800d073200c409d829f15ae24242338330827713942768477001a01bc28b898f13261a1c0a0813d131a002406c814b095a07a45488cb503f207f40288a7d006f0324046403189ca000427684770006006c08c800d00de145c0188ad715d2242403c8467144a2454514817f094e07d40fc8c7c80630034049800300020e6427284ed08ee006c037809f0aa617a42eb85510bea169c0188ae515a600dc0ce813b15c100de0588379006e0b5456d4031801a024c0018001073213942768477003601bc04f85510bea15d42a685f90b06046418284b31a2e029401884e509da11dc0068243001a024c001839900de027c2a785fb0b5e15342fc8539196a0ce459382d5095512ce28b8af70b12119c4c682b514510c160068093000600041cc84e509da11dc00d806f013e153c2fd85af0232145c05580b106f60de4259830503e512ce57b842508ce254a1ccc4e509da11dc56e84dd165e090e2338243144d00060018001003705942ab81668003000400d8119001a01bc28b809f0a9e17ec2b2857d07322b5c14f8687028204f4004814b03d207e40fe81fb14da1e3c56143998aa217d42ba854d0bf2160c1be833108be119425d84c509a208f442a8b108037024c001800d0a2e2c2c14f82cd10aa25b2000c119001a01bc1cc837d1a262ba40b2809f0002153c18e83110bf62bd457585650b5e134419c801b097e12cc05284ab865a0d0c1d243998232000c28b8aef161601e411281f302ca0c160fc83048233024c00681190732110e6538ad5012e2c1427684e508ce108e23b88228733253c08cc09315f205940378399013e15442fa85a70a9e17ec2d7800315fe0034211871b15ce0464183831b084a1eb45804423960a2bfc097837b03390e660498af902ca01bc04f854f0bf615940498af902ca)) (q (ReplayFast.packedGroup 6 0x46c449400d85aa0d8c04380010706006c1be83050a2e02c40558093029200a40fb80e501ae037c02d8071013e15442fa85a709ca13bc1f3887b02160c5c1928231001a0c0422f8855006e0d2409f823b03ce325c0b981bf14f1024e000838300360df41828363014e02c40558ab1156e2ae4039800d00060d0c1a2834908be2ad4534804d012207e4164823a810f000408585170126021c55982d3121201dc0a48cc70056037c544811b027601c42468b0906820d8c1bc837f060a2c2c587831702d609ba09dc087018e086457440878126146404381810e36086c09d834703060e1c03d833d068233f44c4424f992e29ba08cc0010036145c03b814901be035c0728af7166e046403883730ac217a42a9834f013d060604980870002093c21a83d3030201ec19e8341068600ac16782d710fe2ad456089df00720c441ba83090b4617e42d082eb000212440854181810e093c21a83d30862024c27284ef03020394181c44507c506063aa800115822ab455b818308ce0b541038309155616a40c085d90af206da127c4e5012613b423b80870002006c127807b068200ac16782d710fe2ad45608abd13be0c441ba851d06061be42d385f50aa2027c05b8305193229a2127c4e5012613b423b80870002042c2778755049e0cac072813b07ce0864106807106d612341ee8b2315421474199436b8a2e01dc0a480d701ca000400d8aa91a122b941478111069f02dc183432b89ca13b423b800115722b045568abd0306035428e846700f2086437b80b2849f024c3aa80010036021c0858517017e0cac03b80e5029204ec06b80df043208341278071013e15442fa85a70abe16ec08c83d719710cae05f875500022b045568ab708ce000a09dc5170275060e0008cc2810f060c19580b1015e024c38d83470a2e02ac0a48029038a13b42728086868f00040858ab915821ea463b432b83060cac19cc0b101560004085851706f6133c1bf8ab9163e0524246802903ee2bba195c4e5012613b423b818301620004277832b0f522cbc55c8add1656119c072851d15460f9c199c3d7143d0cae000801b012602c4055810b0a2e0cac07281490052035c06f81f7026202dc1068307091a325c53a420d89ca13b423b8af304860832195c363016202ac000810b0a2e2b045568ab718ee01cc10281f714d205fc05b857e82630d8c000810b00b601c404f85510bea157c08c848d15b62a840988a8a82332aa4548813115c9016e1b180b10156016c08c8ad3153201cc147809f198215ca192c317017e0d8c05880ab000604645508a8b00e200d408d826e830713940498183006202bc28b80ab029200a427680b1038a021e23681cf09c100c628b80b10156052401481f701be035c07280010216021c1bf803104bf05a45548aa10247123454c4031817e0d8c000810b0246090c038809f0aa217d42af803108ce2aa45488131851e14ca091c4e509da11dc05f8363016202ac0018b2715b604645508a8b030a01c4098408781ca139427684770a2e02c40558149005207dc06f80d7005621ec0a58317017e0e1c1b18001021613bc00d838507ce0cfc1a1824f0246341c038809f0a9a17e42a285b7072a0e4c21b81bf03ce021c12f84a5060f325c53e425f9452107c508424f8002006c27284ed08ee2cdc5798ae1154a2a3c0388467030a04c6147811b09622592091c317017e00040858131048601c404f854d0aa217e42fa85b70b4e0e4c25b841b1552048c572424390c22bda098c4e509da11dc05f820d00e204c2106caf715a62a640f5c51d051e25920c1c00102162b040c1871b09122aba0c1c00115820c5c05f8363021613b42728477155a119c0c18c7706fe2af40b68346830700041028cf514d105b60008ac1155a119c27284ed08ee02fc1c3836300360e1455e851d0df204c604f854d0aa217e42fa85b70b4e0e72049c0010a2e087c09e830501262acc5858077029200740f5800105a62acc28b80770292037c544811b198e0d8c1c0838316122c3c16a8182812704f410f80010a2e04c41838131012604f4000816d048608720b6c51900ee01d403d8a6906ba0ccc55b4131812604f4182800109ca145c27780ab06c60e041c1801b02622ae409b8b1f01ca0524039816d154504c6000838300360e041b180ab012604f4182821f09ca145c277813102322adc591807101ca0524550816d87ce035c1eb8a15130e0ad40884131826200041c1801b06c602bc055813d060a087c28b816d029200a40e2845f000506761eb8cc882db01cc18b80010706006c1b180a7015604f4182821f001a000c04f8343068a0d2422f854d156a29a425e85f9009a024429c824f04a60834030413180020e0c00d838106c602ac09e8305043e145c0988adb02322adc591807102d904c6000838300360d8c0ce80e505aa01cc18b813d060a087c001809f08be154425e85f509a6169c0988300833b00041c1801b06c604f4182821f155a000c22f8465097a134c55f4093827a0c1410f80010a2e024c5598b0b00ee052400e81eb00020b4c559851700ee052406f8a890236331c085836307020e0c584819d161d024e09e8305043e000428b825f01260c1e55c813b80ee052400e81ea8127087c09e830504be12fc26284c308be04ec038800106ce0c5c10e853d0036027c049854d0aa2) (ReplayFast.packedGroup 6 0x21e0018ca70006021c08cc1191942060208cc0bd000600042cf4087810e000c06383750135031e4a78002810f000c0498223010e01c40398aec810f000408580070006021c0498223045604c404d8cb1013e15342fc8539016a12342938ada8127323c0014087800e00045588ab7010e0dbc1b281bf1579021e0008ab700e6000c28b85ad0063312c0c140079942000e0008517010e000c5598af905a601dc0728149030200ac06b80df000e2c241a0833f01620d8c1c0837906fe0d0c0638909161e01c40b58171013d001e039800100060b4c559851700ee052406f8a89023621ec0a580870302331c449853b0bf6151c003816b161e155c64b8a730692020a003c087000600041698ab30a2e01dc0a480df1512046c0c088930a7217e42ad854d00e6035c04f810d06c60dbc1e98435161d000e0438001000601ec00380590e3600c40498099013a006c1bf8435086220d419e823507a60b3c16b834301ca0f6c5588ac10d1a111c1808ab90b460f940b6409380f6139428b84ef0232024c43d8149030200ac06b80df06820cfc1b1837906fe0d0c1f3813b027e05c404f807100da093a0b8c54d0aa217e42fa85b70abe05b455182ff165505b618b84cd072904fe57b8aa915222cbc038803502360d5209dc14b0002042c5818a9b027e2a1c5738b0515fe147462e8035023601c418b81e70c9e21f40458a70812700045588a93196e2b0405e8375013e15342a885550bf217d42ec85b70b4e17ac0498835059e0b5c55a831106020f4c1eb84351579046600080e5156232dc56080bd06ea027c2a685510aaa17e42fa85d90b6e169c2f58093106a00ac16782d7156a0c4468a409380022b041ba8ab1017a0de41bf8ab909ba2af41a882bc806301641c08229191606e2003c0030002001c04c809d00360dfc21a8835046a0f4c16782d701ca0f6c55a868d007205140304007810e000c02d807b09ca145c277800701ca0524015834100620de41bf8aa315ba2cbc59583e7051e14741eb8948800f016c0008ac115622ab44ef8375017a26fc049883505ae2ad418885851976001c0db409380022b041ba89df155a1394276847706f20dfc0498ab902da1b5202dc0010702346441a802b05ae21fc55a8ab1155a32dc5578039062202f403085390bf215342b8809f06620d9c22f8465157212ec2688abe8007000c04380010216046438d818301ca060412f81830a2e01dc0a480df01ca1d5409d805b15da2a845458071006a046c04f854d0bf214e402f8317065e0ce4218405b81ca1394277823100e6027c2a685f90a72000408580e50a2e01dc0a480df10f6052c1bd833900b607fc24683068277060c28b80770292037c06b80e50eaa0004085813b00e6027c2a885f50abe048c0b8848d1a1233245484171950a0674579412382462aa209dcaed15422a2c591807102360f5c160413195fa2b9c2468b048233000c04380010472039408c801b046a00c419c4119810e000c11c851700ee052406f80d700521394072818109de04c41188003010e08e403b80e50302145c0a4802901ae037c0988755041a027c2a885f50abe05c4001808704720394106851700ee052406b81810eaa046409d82a503f206ea106c4ef09ca0f9c276847700e62c9c5508b2307ba0f5c36441bb89ca13b423b836b190631f42338cfb055e06ea09dcafd10562a6c09f80730221046611c807701ca060428b81490052035c06f81310eaa04ec106811900e208b2098c517016207dc098423989ca13b423b875500022b045588ab7155a119c11c801b1846137455c8979099a0adc523423988ce01cc0008ab1017a0a240dd409380f2000428b80b103ee05fc48a81b7003632ec18b8338801b2abc245810a800700340438517012601dc0a4801d000606e41148c5a8007003404980e5046a021c0c0851700ee052406f8003044a04ec56d8aa115160a3c08d8540846b000427284ef003608c621a83030861060664b8d3282770b541b680730a2e01dc0a480df01ae039404f854d0a9e15442fc85fb0bea14e4294855f0aea02d409d8171952e2a0c11a8cc88277145c03b814901be035c0728185001e00d453f828f0f1902d628b80770292037c0728a8502762a62001c51700ee052400e802910f6039427684e5098612fc54f80b303ee117c23980b509a2000c0b884308007000427284ef00360f9c0018adb15422c8c1eb828f0fa5000e039836d00062bbc4b78adc81270034043800115622adc0398093037208a4261845f08d62afc2b38c230035024e16a836d010e000455880bd155a024c1128aaf030a06042188231088a2aea118c431086e10d41e9800106360c044bd81bf98462ae20c0c001155a024c1128aaf030a0db403980bd0216145c00d8abd013e347448a854d0aa22afc22f85f90bea12ec2c185b70aea13142688239047a06d455c81e705660c5c1ca83271325024e16a8001021613b427284c3097e2a7c23984d115720c5c26a8327100500360438517016202ac0498149005207dc06f80e500020e0c00d837d015e00340e2845f08d60c945968aef163e2bfc038856680b70c145428a9915de00d4668400d8a2e02c405580870126052401481f701be035c07280010706006c1be830506c6016c038809f0a9a17e429c8181001a2a8409d8a8a83030c145518a8d0277))))) (q (q (q (ReplayFast.packedGroup 6 0x1456d8aa1164e0f740f58b22800b145c0018079043207dc00f8207040a07cc0fc809100de059400280cd09ca13b423b80b3070a021c04e801700620024091403189ca13b423b803115ca2b84571840508c22532018c4ef09ca0f9c018894d1286119c6844031880a2cdc2338030800b1d540008a5f01360014063c0d506f602ca04ec517000601e410c809d03ed001627284ed08ee000452a8a65184e001453140918a2e000c03c821903ee081428c84e509de04f41ae80c70706024455e8ab3156e2ab455c8a69013a0d2454983e7051e0f5c49240918006031c1c18519040a04f41ae851700f208640fb81e509ca13bc0488b0916160cdc587809d0692101454e83e707ae27c2063c51700f208640fb801f04aa12fa048c06f012204f400180790432145c0f981f903ee081410381e508c61a3c063809d022e2b6c5508b1f14ea2c8c14780db02230f5c05d8110822f118c10e80a700de081409e851700f208640fb817f003e005c0f981f9040e045c06d8119080a048e616803682332cac5678a79010b0b5401e834901760214007852d0a91045e28c835d0a2e338c5518a6701e30d244bf89f7056a249a063c0010136297a04ec029003e044a04dc00114c2294c525803d069202ec049c74b0109000e27684e50a2e000c0488cc302ca2c2456b8ae91212123423b812f08ce04d44cb409181222acc231801a8123118c0b3405b851202d2004c40519c60a3c570400380b60024272800309da11dc0488b0915ae242454e8467091a220a048c4e5001213b423b805b1986000c28b829f01222b6c5508b2707ba0a3c481409180b6002466180030122026c1bd809281371394277823081270a7c0498517013a026c47f409d89ca13b423b809d016b0a2c54b409d8a2e0a3c55481230411026e05380af09ca13b423b85190a2e2414481848d064e2b9447d846506ba2ce402081d900d1024e000851714aa293c0f68a6481230a7c27284ef07ce02442028093166d016e004800315d22bb45698a99051e2bdc27684e508ee090c018c48712c10026004800d801a2ada004c00300121394277846307ce00c402d8b0915ae2c3c54e83d7080a0a344a1405b89de139423183e7027a145c14f809119c6016c56d8b23051e0f5c47e40918a2e23fc4c3874902120a2454b405b8a32145c671840515c20a3c482832711f6333c1ae40318002145c52a8a4f14b6309c1a9400995d22bb45698a99051e2a6427284ef08c60f9c57983d7080a250a001c0090006330c018805b019a00d406680570226008c00a80b3048a314202dc003001200c402d80a700ae13b4272851708ee0244611842b188605f40a58cdd058e31440ec82590226035c04d8b0915b62c9c03f829f08ce240a04dc4e509da11dc04d8ad7161624245888467091a1324521409b8a2e0a7c2b48099091a214a04cc28915c9024627684e508ee0e14043809116122c8c593829f0a3a25da048c091161e2cdc14f8093891a0aea048c4e509da11dc2028091025e123448440918a2e0a7c123898d15ca119459c408783b2135c2424031800213b4272851714aa296c52f8a65053e12341314003843a034410f8057000213b4272800314a200d4089801518a207640434003870603440048057000213c428b803100062c3c5708a63053e00d416381130512035c06e87350ad22a3c14080e9113500c6068800114be2c2456d8035006201fc0a98596806b33e46234031858e01fc15c400386c603440048cb7080a000c2fd854f0b4a175404f803100b60f4c01a8426810f096423984bc80b7015c08b4031880a0d8c09e80570002145c52d8a61053e0b544c980310f62109a018c41f0061000e2028363027a16bc02d800316160b541968349199e29ca001c3830afa15942028517053e000c24a898e80b715f40008a5514b6061414f848b03dd00c61c88300801332dc5578009006100d621b857a8063000452b8aed15ee0dc45698ae900ae13b42728031013e00d4611847715de090c05d8a6f008214bc0ec84d915ea0a242648962806b2bcc57b84ed09ca11dc12189528063000452b8af706e2033402b85510bea169c16a824306120f4c0338015022900260008a57019a015c10f80090166004c033400995da04f45778365043e2abc574800114ae32dc27684e501560e0c57984050012027c05d8a6f008214bc0ec8473006e096425e400995da0b545578af3080a0d940008a57019a32dc2a785510bf617d42d78575065a0d0c1a2834915d629bc02380910a5e092c51c803700fe10141448ae0800707a4004818502822b6c2028ae08003000c6538000800f0e0c0dc40018006145c018807b00020524015888f0681000600180010a2e001c6528aae800f001c0008aad0062016c04e80990006042c27684e5018e026c04b847713be32a43db8331185e32ec64c8317157100c60018517006201dc0a4802919b6145c01880770292005401480070006000408580c70136025c0988c97185e1ed411981a904ee00d424681fd14e900d628b80770292035c43d814b0eee039402d8099150a02d454c8035023603c2018c0030a2e329400185170061016e0018087194e016a043c1190005016e043807b0a2e016c0a4802b068202c4049405b810e001c001800109da13945568ab100b6026c04b847706ea119c4df864b0b59) (q (ReplayFast.packedGroup 6 0x4b403b800109e2145c64b887b02920544014801f003600241698a5b15ae29cc5448ae903a615641408ac90ba20a3401840358056005417b400981ca04b40858c9700ee145c0a48029003e21ec0a88009002a00740688066806309ec41e401f8a2e173a00dc003192e04b4085851900360b4c5848ad714e62ba42468909027a0a34585835d06921f3a00dc51700ee052400a801d10f605440688c97025a042c07280690011003628b80770292035c00e812d0216039428c821f027a02cc1ae83630706006c0028aed15422c7c53a8b2300e20442002c005006d0026000851914aa297c5278a4d14ae0a3c246811d14ca1cf409e832706ba1ce2002c327000a242a003c0451861000e001871b001a000c00084e5000e296c00480070006007c57c871b15d22c240188909091a00d4564821103f61ee201ac00114b6032c02c8cca8063000452d80cb00b208a40de801700c9007e0008a5b006a073402c80cb0e3600f46498214800f000c272801f0012001a00fc00300b2001c00f8c4719ba314200fc0310599001e00f829f0062000c38d80010a2e296403e82cd000e0b244b640078002309c61e800680fb000452c8a5f14ca031c61184dd00f9007e001871b0002139452b80090002000c38d8a570196016464980030e3600c457382c9059a2bb428c8a6f010a2bdc00f8af318461374577835d099a0d244d44085800601641148085002e06f2042c0010e36295c065805900c900c6001805900621c6c0428087039a00d401e82150082152a01ec1cd01a2086c02c8261007a005c2704087853e1c6c00084ed09ca145c52f8a65018e12346118087039e13642368852810f0004532848d0a2e1faa042c0d100061c6c02c800114ae073464980030e3629bc0008a57039a2bb4068821b0a3213c401a8ac5042a09fc130803d008633740238a8515d60d7c0a6827b06961e4201ec1cd01a2086c02c84e10386009404284b9131100c60188002806b07343034031911a086c235881c803f101400f400983a2143a001c00300122acc55b8ab10062308c01a8ac109ba0b3404d40359562308c55c80c106ca2ab41c18431086a10dc22283d315760b541898983060208944bd8185155d00c60048aad156e01cc0018ab315622af40188ac10a3a0b34164809880632af40008a5101962ac45568ab309ca13bc01882cd01920b241448919084210744868911089e00d41f04031957a2acc00d8ab1157200f42a885f50aea0b345568ab305920a2433982010f1a089455740098006002416680010062296a037c0471841002600180010012297c16680318196015467b81768013002400180311846021c037409b85920274266809b15b9027628b897113820ad448b409b8542129c04cc2891231021e166809b090e08ba002c005056224ca037c16500de145c5828ae5165e0d94060809f0a9e15442fd85f50aca15f42ba808700f2026416481b104d206d2043c00114ca032c0b2806f15ee1fe40c281e903f207f453e8cff1946052c0438a9080ff258c2568caa80fb000428b8a5714c20a7c24682a28063002400180b500622bf45938b230a3a01fc1648918806302d4004800300fa027401840c78002295c613824714c502d600182cc813b0b2404dc487054101f603e8b36803f14744de400b80f2145c2ae81f28013000c0b2806f0a2e00240f28079044a07cc0fb81f9003e062410b80c5001602cc04e837d15fa026c58f409d8006002403c82250a2e07cc0fb8189042e031400f81f903ca0594037800b01660e0c01880c9080a04dc04dc0c10592320a042c47f00d10026001851700122bf4576829f059a01fc16488f8807b03041b4809e8013000c0048c23007a026c042809d0082308204ecc230006000461380c8810b0a7c001816500de145c109808503fa02e442f8863080a0ca4570809f030a160204dcc23006100f6611803c806301f4581400980061394004803107063212018c07d15c10026001800900620e0c643409186ca08da018c165006200f414f818500fa2cac1b280cb00de2c0c060809f0a9e17ec2b2857d03d207e467f8ca302962a3c043c0d9027100f603e8af28063146428b821306ba00c414f8085007a2bfc59581fd080a217a042ca7900fb1014064403d8a2e0d2442e897f03fa101458140318a2e29bc5798aef080a03c2004c16500de000452a8a6114ae29640608365053e061404f854f0bf615942be81e903f207f40fd8a4b14a601d40258ca3018a293404680d9029604e2002c517120a23fc19388fa8007000c03c8517043207dc00f8001000a294406680b301222b045568ab71566081428c84ed09ca11dc233809d15260a3c018896506ba14741bd8abc800b000c0f28005066e081c564803d15ae02442da8909161201bc28b8079043207dc0bf82d508ce027454e80db02c6003c29485fb0a9e169404f8cd901760dda002c0910a2e000c03c821903ee007c102851909da139423b809d000a031c1ae800915b62a8459383dd051e2584249892c80131464102835d00f2086428b81f303f207dc27284ed08ee05fc0f28009010a02d428c835d051e2a8c533834900fa119c15a8a04810b079401884670b56021456e403180622532042c349125e12b4499403192c20c9c496400980de2aa459785990cc2036c042400589ca027404884ed08ee) (ReplayFast.packedGroup 6 0x1dc0f28133058a10d410381eb03ce1b2c21086fc83d701e403b8beb05122fba0f2c1eb03ca079c36c41e5804a07440548079058a009a0b0c0eb03dd009e5f9828d178d00260e981d10156028403a80270026009410180090412058410281b507d207e41d182f303e21afc35586d10d6e0eb417183bd03ca16fc2e484070692086c1468bfc83e307440e98025040608240b08027002607e417980ab01420e8c0f9821d03f608940f8865883f707ec32b422587120b8c5fe828d17b108760fd865a840b080c10481f30cbe07ee60f81fa82c301d403b84130172058407c861d052619c20f2cb97051a2e72004c0a102f2081420a802503a60744054807b058a002410e81e5064e1adc20e86ba843b1b9436c841d0df908160f9851a84070814101421b84362e6c1a28b9684370d241a58bd88407080c0e941f9882a07e2101c3d3004a074405580a9058a10cc10d40258152009404c820318ad086e03c8077040e083415a829f0c5604245e4420d97a20a345fb4209814205e2103cbbb051a2fb2102c2050da2108437542058836107c36f42038152009404f8481013108061ff81b483f301ec03a8027002607e20ffc0e5019907ee25081f083f30bdc1af41f781b616320fac49f0d1107ce054807b058a000a0f8c49f0d7107be1d583ef077d07b6282810907de03ac1ec825b077d07ae36f82b50cf107a603a807904a6084a0f2c4950cc5074e0e9865283b3076424b84910df50766377848f0de5074e24f867e83a3008c00641979036202c17287fe832b06540cb84f6839b13ec2904045819601120e4c2e905c61ab20e2c349068a2e420e1c45308aa256a039c40500e507061db851e8223044430241bf8b86180a0dec40b0a35041e20583ca8203041c00a81008377088c16141b9870613020dbc2f100320bea0dac5090a2106c620e843a835309c4155419d8406107c2ee84388327094c26e416d84960b32004c16d00120a345fa418580ea34820c1c04d010906064c2883505ae30ea0bfcced0b4905c6188831b18110106020808482db00245e64151814e029425f407181be05440384169835606b41398280828301440a041678826146a0b2c15b0a35058e207851a816f087c2698260806702dc019805c82ab104428d415381fe041c070827e829b134c28a414981ba01fa022c045193904e609c82f6827f04fc3c6414788220f320a1c02d05e905061e482f6827f15dc0688298827b0114620413b81a605e209cc2db05b213da09bc111087104d606983a28263011461f412f808630fa091c41518a5020e28b81f080e701cc196406d80da020a08cc5f70be1045e2fb85ca822b17f42b541138bea1642007c5f9001d04462f185e081e3178c2e640e58bc6171a06dc5ed0bcd032630080c881b316742de40d18bd2164a066c5f309c503262f784e2801f149400740c780b21382060c41318cd02e62848192816b034c61c409580ea025204fc0590379027603d833a813701ec19f409980b20712049c0590381024602c81c2811f01e40fb408d80f207d2043c5170551021603a808e810301d4046407f80ae045203ec077028501c603b814680d30c8c00240678002298a032c00114c1016e0008a5e807b000452e403b8002296201bc00114ad00c60008a4a803f000452d401b84562a52006c0570225002e222817880130a241458bc0800b3284001c0010a2e000c09680e500120b34085800514be2c2457e8aa10ac6015416488f900161c6c57681e700ca084c10880410186327a005c00301ca00241668517000a2a842b18afd16120b2447c81690002297c096810b00ee2b6c00f8c9710f6052453a815101ae02e4545800d195e2bb4565800b03ae08942578b26801b1e340f38c4e800b000c096810b001201dc000851700e6325c43d814902960544014801d000a0b4c52d8af914e62a2406580b90076003438d8ae9091a07f4484808104520db42a480b3038a17d41c1845f0b4e3364587400d8006325c0028a7310f60544544803b025a0b4c0048af90002296c28b8077029200a40a5807309ca13b456b828d001a006c57482a503ee174411281d71212136c2378b11099601fc4b5401b81721e340fe825c801b0014001812d05a60a340008a5b0a2e01dc0a48015192e042c00d87d5064e1f3a002c00310f6054464b812d01ca042c00482cd001a00dc194832700621c6c109803d00b600140e482330516019628b8849108e0ac442c40058006039400482cd192e21ec0a8812d021600dc1948327006200f4006851700ee052400a801b0516001202dc00301ca00241668c9710f60544096810b006e0ca419380310e3600f400680cb0a2e01dc0a4801d0a3204c41458229000a02cc1be835c807b1c6c10980730a2e2a6c53f8a6715320b2401d80b903fa21ac42d82b7012500c6001812d01ca042c00482cd001a145c03b8149002a325c28c805b000a30841ae401f851a1f2a00dc519184a0d72006c07310f605440a58c9701ca000452c8a4f0a56292c52681690076003404085470bf6153c048809f14c20dbc6118a62801b00040fc81fd054a295a004c00301ca04b403b80010a2e002438d801b02aa071c0e68a5b14be293c52b8a5302d212341458c9701a2299443d8149001a054406b82c7195e293200dc00900b2000c03b8517029200a427040098006))) (q (ReplayFast.packedGroup 6 0x143c28a85090805021e15581bb010d0b4e1b08335074d05f6050817c859f1c1c14987ca84bf097c1af42c985921cfc14b891085930a44149874e826f04dc28f4117822e174a160c2c10936125c44442c1947e127c44a42bd8816009a15dcc0d06222e1215cc413004d0ade24f88448563290424e8a088553031404042a58922124c4ff429f881a0a7a151c41f0a3d0a8612c82cc853f0e6c228428f8906143a13ec27d051e127c24e8874851f222425089fa84fb124c248849510e109ee025808483ef07dc13e426f855a0b32135c8e9093a2312134c50708ed098e285847684bf20d41bc83608433086404741af803206ba12ec24b042d096e4f5849713c909561dc802e849f1054013424781a60e9a122c381097d090e27d84a90a3d08ee00683e684730eec27b423583ae137a119c48309bd073625481cc8443094c166418f831e08840474231846223a424788ea8463125c24888f280bf0c7402f422d856631a2112c0ad004202bc41a8c8f000508761fe822483df03b40f742098902315a0c3c029002a06ba049c1870125071e0e38606820b013c08241d983b2082424c849713f508260ec8a3f093a281a0ecc48f03b1081e20583cc825304a45a141f5917e2744077879e81870ba417387fc8083030c02041ed88b200ba0e8c2ab058907260c38098837312ec05884bc83672d340908bac808f011c61f411f80ae047c188831717b105fe20883d082d70c2c5c2414b875a0ef20a2c4490a3504360b583d70219047e02b805516a60c2c5aa405f862a017a08cc4f509d60f9a084c31117b50366188831d0636304a05dc30d16f501b6034805a80c72dfc1a58b4080bf0c3c5ba403f88ea139c23840018002074408f803f07fa185c0f6823308fa081201fc001023e00fc2878507040e08c402f86af00da02fc10484c504620164010801106ce02ec031854301b20e541a182f8817730542328bfe80bf08c435186af041213141b3806d017e00e402f854301b207241ca406d80b2015410e8b6a807f047c000860d090607b430b400f862e01541858b488003047c01f8317007e003c116811f0d52000431f84830d620e340aa86a080c303e40bc403f83a2003c1fe803f0cea0184352403f83a2003c1fe822d023e00fc1c7806d00c21a0c23e82fd0d010186084806080db1b34241864280c307441fe80af00ae01542198b58807f1b1432282fd09021b8a007c22d00ae01540108011007e003c17b80610cf61aa435e806d0dc101860108011023e0bdc03080bb0cea18fc3578483015a015c02a828d16b206e42338b5a8177015c02a838f0176120c31c864100da191a05dc05700aa1b0434186f100db0b9c1468b5280c3120423e81f4801f047c05f822d007e07441f480bb0c121aa433a86a30d5a18fc24086af0a0606cc229806d00720b840308539001e09ac1d78119087502ee18f806d8042004417b8121015a015c5ee83170c7e120424186af0372119c5ef403f823e016402b823507a600fc0368121046e2efa036c039063e02fc030836705a2051201fc05900aa015c00e8011169e0d9c08e8b4501fe05640a58b3b017608dc5b2830b05a200fc1a6830102fe01b211bc02100220bda11ac40303a1087602b805516b22e34146821c845b08cc116423180aa08c2119c11f00aa143c1038231862e0c545c6422d80b2015c33a822d0a1e141c10386af178611945f3422f8cea0a4c335422d82121a94114c5090a1d07b6310838f0c4d07460e8811f00b2015c02a81ed17122f94601828d062e19d20fac63f071e19420e8c05703a219140f683df0c860fc431f41d1823e07b4288805707be02bc05685070a2a120c260822903a207d419086b10d5e12a4359422986261a92112c50900ae0ecc1f14207815e142421941d180ae01545c483d516b1047e08f81d10a2107d602b8c1907aa2fa20e8c11f03da015c1ef80af0146141c28a81f509060e9c10381d10d0107b605781b50865047e08f80af0861047e02a8067023e015c0f680a3015e0e8c091851a843b11943404209815e02b402c845f098208246028461180d08262328467183507b65f181211709047e0f6811f07d2188431484fb0872176c1db851f0952189c241860c840f117c05780ad014601641d384c11802119c60b41ed823e189423e81fa83a3016402b81ec838307042ed412d826e148a08fc3e9015e188431486130a1e13ac284861b0866047c15681d0823f188402c8057041a0ad430a8087025a10f42ee861f023e10220e8cc69026f04dc30240a981520742102c6250c2e0bf430d42038c7218341498636823304642ef41fb8c4e125c31141f985fa19da0fac63f0c920bf432141f38d62125c35641f1892e1bb20f6cc01051a2f8a035c04700d507ae05380a5098506460c8809e83cf038400b827301f90766249849113f9074e2498a0283a3182c30c80ef0c2102a6054862f01da18c2054c0eb01d219b2013c5170a35009600481e903b1008e0d1820e801300240fa8654801307440e9800902e6080401280270cbe008c28880a90ccd008e316807b0046004c03b840101fe196c30783ab01d604240f68ba51752101433140a983a202ac05485070cca130c1628669095a0ad45ea81e5851a2fea013c02502e60744054807903ca18cc0f382c50c6a0ad401341e5804a08040e880ab0152) (q (ReplayFast.packedGroup 6 0xacc00741dd8c7e07740f9431d86222ff2161c1bd02f10ace051844f02f100ee11281550075080e11b800f80aa003c5d983111695046602b811883e30dcc147820280b302b402c8055049607c20eec0ad0146016412c848303b907e6045821683e3068c0ed41e58cba127c36340ad86ee07e418e80ad09060a5430640ad83f202b42408647092e1942056c0ad05860c741bb836d052a02bc260862706ee0acc0f8805903c90db637f84970de9079625481e506d90c761ba81f9090618e2145c401043a0cd2144c225003a00440b180fe83f302b4161837707ca07e414483b1063a016402b805516c60a345a8428980b2015c02a83e305160a2418e8b4e83f30ddc05682c303f219f21f2c6ad03f307e433a82950c2d07e628785070a1207e434082950c4907e623d83e507c607e21f2c3b103f10dde34c8377092e1a721f1c05900ae0a2c1448bc487c3102c22843b180b2015c1d88bf886ef1a4c1bb82010d2a0f8428382fd0d350dde1bb83e18a1e120c31e4369911612844fe407980f20da45c343df84460e0a1eec0b105890f6e0c782108437105c28d4139843604e45cc834d17c1060e1ab818287b3048408e8b46824f2e9c0938b5087af068c142409d870202721e0c41d083627621d8c28d17a5035606a83a6875f00ac41a434787ee0d1a1c5c2b7139908b629b822c870f25742488966841f083c3c184910f0d083e24b848f0f01073e0e7818f041d0e0e27584f109ea065218ac38f071627d200dc0d300350a8e27e82a280f30c5403c437f88160e0a182c40d07ad082e1058304806330bc018432184a60842042c15901090c6e27e832085e727544f0841f13b5055e062818280fb037c0ab807c856f0ec418d8313061a2dd209bc37f042d04b620f812c82671424179410b8e5e042c09988b8821708c447483870f8a0a3c241850911aa042c47288f5083e04dc15b4387870e230209bc10b11ca04dc27f88a8870f042c47283fb0e5d04de1b183cb09460e1c09b438388020f32135c383097d042e135872f081a04cc45c81730216146a099c2951151042e3ca8517021622bc09988dc8133076c113809886470c8c13f437f8fba06aa1a4c37f0781065e5ba834916e504e610d8bd68187030c09c88128053005c01480fe8273065c06182e31009014602881388187030c0cb436f875e0dbc07580ef0e590dbe3b080e9119101ce1b7807284ab038c12a4085818a012404242b184ea01fa152c4110562104415241c1883a07021ebc4e50a350f56014801503590f2e12984de85df0bbc0bf43c185ae20d21dfc3bf1756049c5aa43bf823a04845a543bd883628821ddca2305b628ba08dcbe9171e046c5dc41b392aa057e24f884e81c309fc14280e10092057c042841101fd04a60d98125025604a2059c22b016506560ca808e87670fa428a43b187622ddc18b8c0a87630c2c1888b8286cf013c07f4091812207240f141c5838a2eca1a5c367176e0d2c5ca4367869a0d145c9420d86ce08321d7c7010f4603b43c941bf893e219a0d4c1bf029501e618b830b16f501de03c807703510ea64aa83a3892e255a1cec49b10a10e6624f8714872f125c45243318e56127439242d985b20cc43bf424d849a085a1cac4770323089c0c8439386362d7a0a1c01702850cf619e82d700050e462418514871b08ac25f43858936125c436437d802a00ac17a437b8e521c9c20f873286f30a4c33b437180420dc4000437780420004284869f083e1a521bac67d092e1a0a1b9c509066b0cd400043698622303a19ac02106d20cd21b8c629083e186a1b6c05900ae2f542338bbc86d7089428d4369883e1074361436785160a245e1436584ce0322010c365044a016402a801d00221aa401083670d8a0874310811d02422d140b280fe80430d9402c805700aa2d3c18e802117890d9e1eb800086cb19ec146862106ca00863228483015e028c1d386a909021b8c0108011023e0bf417b821d0d890d96322805900aa19ec0f086e1052a1a5c12c84970dcd0d8e12984da86ab094412080b286a7068c13f435184ea0a021a7c1a303190d1e1d680eb077e15b40a74341842e0854120808e861f1074634423981b22ddc1878b8a8077028c05783a2806f0ee416e4031807600dc01841fd8a1608e20c4c07b068100de64487b503fa00da046c189011906ce0d98127023a2d5a1a0c2d7005d0cfe111808e867b20d4001433b87a213d414043398456130a157c7e10fda0abc3fd42b5856a243c3e540f381e600ba19bc27304ea00ba15ac2b3056a1f8a19ac6e90dba106c36743338faa10743eb42d985b21dc4210876686631dec197c41b0edd0cb616787bb0f7a0a54381432b81c2038c27b4329856a0832193cc4503020cd4624432597b20c5c5a941178a0a0ec419384210642045c203432389d614420eec1e102620772190c42106410be617c827e86430ec41d44309881e009a183c41307990c160c48c6a84df09641374303855608ea180c50b09ee07b622b81ec85ff014c17a82fb805a06b217cc19f034a00ba0ffc1ff07810bce1fe851285e310844f942eb852624fa174c94305261d92172cc1f04f90b8629b852285830b0424784950922222a0e0c1c108750b6e20e841f14250b6620e841f0ec90b3e167829705221c1216ac24f04f90aae1bf8984833b0fd40ce8c548377) (ReplayFast.packedGroup 6 0x7600e851080e3100c2258171045d010e0f481f2802704fc14c80d10a7e00cc5cf831f1741001600280130a1e06ec2758175026209fa009c0050026075c0214013800a01e402280058026077c002404980e202fa009c005031e0b02002c005186a1452002c00504fe13ac28784850092001413f84eb0a1e13cc2018073059a05d40f380128093001414281530092063408f834080e7001413f84eb09e613c427a811707290076275822e802702dc13440058026096c20180050a1e139418281b700390016242810d08060b3422585c10a3601cc071838100090436201810d0a2e0772086c403089612140a2810d022508f638980631029087e3a28063125d072e17d82f683130d844c24145838e31cc16640a5814a05e203cccd70509004e00982b300be01e4191827f09e2077420140bf817e2d9a08bc18d021904263e688091002200c3fe81170e1102d60c482f30782278a03cc01300f2141c288840302120b340ba844b016a069c0a284690456060407f8c8f065502d611784f304e202d20a2c01300f204240a24181850205c6278851a828b141c1668c730a22100c225811399be146a084c0790a0e14442018109043e112c122806d0a3504361ee838c8213141c28884030896146c071c4ed038e09a206bcc1d03b102fe1858b64817b123c16140b598e600241ee80b304d101e6009848480e7113c225851b0302000a038c3170639004e009805f8376015628784e503ba1452021c2850086054a009c05f0646068c009805480bf08240dc840300be0c9c13f405f83aa0b3404b81dc80270c040ba80130a2a143c27284eb04fe0a040d2813101fe00ac17b801d828a017c03c4013858e0c040ba820904ee063c0418013064614440ed81d5034a072c0eb808d09d606e4166828100e20f7407f802b01ae0bdc15b80b5074a20d41a1801d02e202f4039812b02420422039c2c704ee0a740898587091e08f200ec01d017e01cc2d881130536038c1868b5681c704941468b6880e70c341688b5d170201cc5c440bf853a163c656830d16ae0c340868b88803b2db45be848d16e5004e1808175066a04bc009401582420c44192401384120c0419a81750a1a038c00c801500260c9c00e405d853a034429f805d006602fc1888ba28133026416640e3831e020407f815304ea038c22d81d509ee0cde01882cc866b0c04140832789e20772180c40303760c8c0c7808303aa03660f282cc8177036405d42f980ca0c2c01e42dd826230fc07d8284815f0f2417680ae85673314022828482a305440bc41e7838e031c13f81e70509081e03b827118ca081c15942db85b60b72103c4f308ae081a16eca17146e10841dd42db85b60ef41dd42c3892220c2123cc4d048d0ace1e184f6831f092c1eb834f0346063c0a942a787360c9c14f428b892e26ca057c0af0501086641784971071085610a8219042d0a263a0849d0e7102be27a80ae85070e6c61d424d854e0f7a11fc387092e123c4ad41f981f20a04278816683b705241a8807e80470f5c07d834f0496008a0e7c49712bd0226044824c831f012402181cf03b5023e28584f308ed00ee01d81f9047e023a011c1a30422063c1a981a303b6333c61f8023014a0e0a13dc4f309d613d416e824508ed081e22c820684d70d241f34255874e0d6a057c27301ea0bbc057424984d608ea0efc2c1069e068c12581de844f05540ec41e184ca241a0efc3db03bd024604881e0839309640f181e10392089c166419f846e06940cf8010846f09fc14280f7015d00460578011050108be13f828107aa0d9a08fc273023d000626d82cd0002137a0fdc1fb0421089606f8086843b02bc103c0f50501052e0a588de840b13c40b141d3840a074c5214205891e126450042038e12018c3fe41fb84f6084a0f9c3630796000411041f1805a00640d640f581f603d401741ed855a0b82081c3b90205020e138827f034a020c63280df01fd079663a8178832f127448d418985e6107421089d6804301840104177878e0a0209cc0a702ed018e09c8121001f003c0318345069a2cfa0c2c491100d047e014828280370a4442540018002006a08ec00104a9046600081ec8207000418040b3800202ca07ec00106a903ce0008188815f000419b40ad80020612054c001049100be000802e814700041da408b893a1d4a030c491092e27aa02cc49f107d015e24f884a80ab015424b849f10dd01561c289e68077022c10a402193ce123c4f2401d80020be2008c00101ee03ca007c19716790006054800f00020804321805903c9000600e80a9001e02b401080110002106419a8119050203fc0ad836a8043018401080a300ae015410e803b0c36190c0bc848301f21b341c783be80c3028c0dd850f09d6018414040ad80020084353841d0d65003e007822f0c2d003e05480ad04020874008801d020608dc05780a303e20e9c08f800f023a07ea056c61b06f219ba054c225015a02a4051805701fa01540f9812901f20b0a0f9c28b015103f61e98371015208940de40ad81520f4c056801d00220cd4145851109d205cc07e8206815302a41e98334815302a4288822503bb112c28d40a9815213ac144828081530f4c02b8055003a004419a810303ba0acc05481f30a0e080c09482048407113c10142b3844a058a0f9c2370a22004400e81030152)))) (q (q (ReplayFast.packedGroup 6 0xc01b800303b200b416081a3007500f6272828e806f0e4414784eb050203e400e4031837e2692012cc6504e2145c043807d0a350046491849d1271000e0128005000609c40c68c65034a0af411280fe8007000c00881a306450046001802507221444272801080070094001832706a5000e012844b03020094225800280233074008402f893a125c498402b80562f3c0908b70805704940958b508007113c6518005057e04e40014025800a05ea001c0030a3500762018509051d006606784de8023004424d8499092e21c2008c369093a127c43b400b8e3e002624d849f0f050016007800902e60014004801109e20a04114827f00160d4c0a28019090a094c0ac8336803313b427284ef04c627a4040400b800a002400884f1050203e407b827f0a3213942778019051e072c0f881590016097c0314019800a002400884f1050208a413f851909ca13bc03c815900160cdc135806303aa012c1b0401180120074008851b04a608840ad815d0426088c06f4011804a002400280c1003a307c0db82290a120044017802d005600641dc8485023201c401b838102de02cc07e82cc802308dc0d081a7002100be004819f0346092c016807280530e3c498401d85ca002600282010011000e28c8003067a0622004c00909e20a0413f804f0a2e001406c806d017231341d780fe8017000c02d8069006100260058c59007a001428480b9051e08bc13a84f50012026c11d400b800a002c284850f011a121400e851b0346097404480e0803b0014284850f0016121400280b901060794166825702f1002e0028509017206d4046807b003a0a0413f80510052069c03a802f0092115c6248247013e002a053c7790147125c3b940a1892e252a047ca0f092e283200ec0050a12082427a801d00f609d427a8509011e31341c6824904820b3203dc209017208bc138842901b101d603a807b014202ac12a409f818a0d6a04dc9e918461372025c04b01a9025605e82188127125c3ec408d800a02e410d408184da0f9a004c25300123134054407984da0d44006407792be019624e893280c70c0c015809a80bb1e0c1738762809702c405382608093142c07f811d01ba0f9a01fc239063202ea017c1fd020600ba019c34b038a2ec2007c13d00f100160028173001d008e102827e801f001400781f90805003e28884e509d60a040b28005800a003c06582dc802b084c06281fa801f0014007840b002a05c413f401d83ce06441664015801e001402e8015054209640d2801d02ea02040194015803a0174002800f002a008c02982ff02d2328c153401580ba003c00e800508160cec6518015059a00ce01881bc802b07c4141809b00da06f2004c0770011003e007827f09e200140aa801d04f9003e02e8c59001e004e24181c8801f0074002800f0a22139427581db03e2055414080fb05ea025404d80bf056e080a007c0050066017400e8063000a008c28683e9001e10bc05a8067002607c40338155013606b402581db021208f2007c0230a1a0be40078013802e062c1e18168801f07c401182f902aa026c62c82c704ee06b407d804b03b6024c632808d0026003c626842d007d004e02480150025018e00284d7059a02946268135191e0552012c0770049017600e82c0807f00fc01c402380a60f240b4401d800a007401184010645008e00e8022807f2044406841b101d008e13f827309d613c427a818d0682008c10880a50329008e13f84f104a2038428d401d800a00740de84e518e1007600e8023007b094c0bc80d303d61372011c01d000a008c2428515000a00ce446850f0a3613ac0bb401d800a007401981a7034201ec10e82d7014610040834033803a00140d081a700f6087416b803304a6170401e4033800a06840d3807b043a0b5c051803318de31344c2403d848206840d3807b0146008c01e828102fe031c13d809a807b094412081a100f6008c07a824500ba0e8401e8c35038e00fa01ec3c70a3600f403282ab061602d4033405d88220b4a00ec01d00c60684002805d037a0b342788c95050201d40ab82ed01e9018e00e81a1000a018c20581bd059a009c2778c95018a0cfc08381fb089e0d62031c01d00bb06846198033800a141c16680a5189a02b41098c95040e0cfa00ec0050a0e144400e83c9078a060200ec5c1000a094c12880230a0e1444200801d06b609040d0842f013e076c036851b040e05441e382a5059600cc03183bf016e017408d820d043e129c498405d85b60c541c782f08067076c21782d9041a1c1200ec3a1074e10441af80ab015d004e14e80d10a7e004c02e80330039037e63282c4816f246c4e789730652273c4e38421138901ce104809880e309a41ca80c7059900e60b58b78803b00e41468b96800b007403c801d023e0014038825903c611fc04c4071803a0c8c039807081172d8418b8bf080e7007400283210442093413f401d827a007403980050a1e315c27581c9045d01ce00e80430009007605b800500e60e4400e4073800a069c0d180b700e611f428881db059a1394275851b050203fc01580df05ee02fc0c982b704560ce40f581d10702048c071820b0116018c4e183ef1389038e0848806817f30a409d40b780e6001420184830896113c16680b700e1022e0458758816f009c625819280e7001412c825300e2) (q (ReplayFast.packedGroup 6 0x1e620f8221019a0ab40464065893628ea025c4971465001e28d8253089a001c26e401580ca14442728c330096005403c8873093e27e203cc49d0942221a00ac51b00f2127451d8253002a031a03cca0304a600544e540659866126424b89f900970c1428840018096144427580e7050230cc000806d11cd0006055804b0a2213ac073828109ca30cc1b78c1f0156012c619800113de03b43af40018156012c28884eb01ce0a04619836f02e6019400082930ec21e143be80790eb502ae025851101ce13a46198515036a051c1e780ab090601ac1be807f02521c42055c51109d2039c0a3804b1866074a032c04b0a2213ac073828109d230cc0da88d300ca282c18387a501d21daa032c51109d6039c14081b51866012c46980ed0ed5012e28a804b09060194000851109d6039c14081b50169012e0da80650002144427580e70502012c149803280cb00ec1c882fd0041012e46b849711a100ee17e80cc80230bf403040018022000401d804b01de1e6c28884eb01ce0a0424b80ea80970374008804a8003038406e801100ca06d40b980ab126a24fc0798000815705cc00880e1007601940da80ed0e7602ac39f40e181ba00ec619893b01da1d0a06ec01101ce14442748c33028e0374496849912c5037628884e901ce051c1bf801100ca06d407080dd01eb24c4249896681bb126406e89248077144427580e705020044455851109d60a041cb40118a2213ac07382810a2a120c3dd85150906039c28884e9036a00440a383cf06fa01ac03f81290511004628884e50076004460f80f50f2d0046008803b8a2a120c28884e5036a03dc01d8925093a251201dc5150906019401d8197018d00ee077803b0f3224ac0b9807912a903de0778c1f0f15019628884eb01ce0a0427284e9115a257c032894101de12743ce8c1f126501960a38064815703b43a384a9015503d628884eb01ce0a0461981b501ea228445382fd113903d60778939092224f2079c089123903ae45280ef0f3103964b182fd128d038e24b891281c324a424e895481bf0e8c058815e81bb125c063808987e2022206dc291005d036621b804101ab120c03a401588960052069c0cf0eb903460018074819f1244063407580ea1c3a059c0eb016501e6171807880fb01f441840cd830a031e06680c7117d03360018804818f247c1498758816f01b447040198e56125c00c8330802b1134220801509b9001e2258441000d02463dd87b303361f6202fc4fd075607fa020c055008200bc1498c570efa1d5c287850905fa1d9a020c04100aa315c2878509119e238c17e88bc8087310c048404180aa000c3868003005e015414a80050fe500be02a802f00820b2445180030fad010602a802f0082010c1d4404180aa06cc017c05f005e02dc02040bf893e1eca020c0bf00060102060c7df000622aa05bc50f09ca017c0178055093a03040aa81ba809f125c48b402f800a017c06680cf0a1e14242728497009e010c0178946809f127c02a87b3006e013c12c84df073e02da017c497008600bc4558155018e24fa067c50f0a12315c4ac894505fa247a066c95f0a1e139402a81bb093a05544994029871200a2063c3f7083e31b40f740c592320a5c45680030fc103064858297113e000c3e740bf914a0a5c489405f80be1cdc099873b0a1e141c17e8742817b125c4a240bb92c6125c4ac402d852a22c445982fd116d00663988703051e139460e80190e421c0c14787330a120e441f487230e520dec11640198e56006412983988033316401687030906072400c80b798b20a3c1c88483039213a400e8c3f025e0bba016c39b081a009c01683990e5500b6129802d0325023e3e187f705221f6a000c08f103202dc4d686bf000102de49b8291118e000c40c405b841202c40b681b900b502760d4830e8083001438787d9052a1fd201fc7c705261f82019c769092e1db2016cc4b05990056003800307c20a7c159802c800f114420783e1053e0104003802d002a07d4248810b13a603bc3d0402d836e00fa00ac4510082103c1f0829f016e145424184d3036e061c01681ab002a0414105809d006502de020800707c20a7c05b81b7007e2722003c007046a011205bc1b709220e44022838a808302dc28a8041053e201424e87fc80831144269829f07c206dc20782b70082085c13e40b7829a08ca05ac7bf05261c2a030c06113cd02ce1fb80968163120c021400184b2120c000408b81160c4c1c940af8f7e0a443e940ad80a6013410a40ab87d6107c29b82a281530ad4157409f8ec60fb43b6403985760c5c01c409b883a318c62f40978362318462f408d87e20b82044c41f01070e3c041408789f60b82041c4390222090a040c0f306b901ee173807a80fb124441c4063871e018a03dc5c501ca036c22e8279019901e61c4819c80eb1244389402d805a06ba039c49712d501c61c7843e80db1244085406984ce0782031c4fd0259016e125809680a3052c465404f893a127c426403f807e134415b404b9272125c49f403d805e257424c892a807712743e74037892e127c42b400b8016002424b87188047113c0154003806e00ec001803d1839000e00181a304f9000e0018023006d01261ec8126807700ec1a982c0807700dc1028002806f000c01b827106a60b5201bc003000a00dc0be819e806f) (ReplayFast.packedGroup 6 0xc424b88d8805300c4000801500520ff403a801d014d00a601d8037005100ee01882e9119900de01b841f003600541f4803900ea08243ba80830ef202c43b9849f0e2d00e60188000806f00c400087708063001400187f10faa0a5403a4021862e006e00d8031019a02c40104031818e00c42488039021500c6063849112420a444d3401b819a031c01d8031006e006a01dc00300b100c601880050002034a01cc003019900de24f80c6805f0a540174033800201d2017c9af051631644d887ef051e14244d582fd134500b620080148053209c00180010ef500460018000800f0014000c0010526001c62c802f005202c41478509021600b400888f105fa230a016c495108100460088029000e00bc14784f9083e00b4019860504de148a019c02f00020a4c003848307663164078831b11b500b600082930052001c017810b01620bf424a883e805300bc0008293000e0a3c2848c590059001e0008293052a00a40108001052600bc104803311de001c17e88d6800f0004149802f041200cc4778007002223ac2298503002a0fa405c802111960b9c46588df00a202741d685bf050e0322019c001052600541f4802f0412004424b88e711da0084041841d11b100be00082930f820004149806c802300041498011005e1f0c62c807d092e1f02017c001052602dc100801100761efa014c8bb092e22d2008c0010526010424182308003000401780110906120405d401180021f6c62c809300f90006030804b052e00bc01980390906013c01c803300960a5c008803f01be0044025800107d200bc01c848300660a5c01f803d005200da01cc01101720172019c02f0fb2120c11f4011807a004422f804b00c200cc10080570f921f443e9803902c20eac2df836508a61f6202bc20101d200bc241805700d2251c4b5893f12ba0b9c229805e80af080424b8901128a24e42808161075616fc0e1836480670184008803d009600bc0318483075203a402b80330bba125c08a8901029e252a02bc907127e0d1c4a8403d809600f4100801100c2015c02ec2fd0fa5015e14b803f040200bc2418065005e11e4229849712d6251c49f84fb02c20eac03d403f805e100400a803e807b012c14b802f007a00fe167848300b900f6017806100d602e401e87d7007e1f4c27d808900fa015c3ec403d8a2e055401e406b805e012c00083e90022018c241806b00e6257a035c3a909f601ac25484970382252a035c93f01662542031c0110fae00fc3e880b30fa9018601787cd09060082008c01100c20334025801100c60184196878b049e1f3c00087d700d60ae4201406b87120cb401f804b00020fa405c87d101da026c3ea4061805e120c01e824f00c100f601784830079018e017806309060044184806080c7004428b81630f150046025806300220cb40b9878a802300444af802f090601ca008c02f09060084100829700d6114c24b8917002201a44a38401127e03b4173805e80d7244c0b9879880c7012c14b806300d6244406f895480d700bc03184830042012c14b83fb00ba00bc241802900d6125c1ce406b90ae127c4ae4029805e120c010816d00b60ab40f28c1f00ee00a421f85db076e073407a406380960cb43eb803f00020fa403187d9093e1ecc11082ad0666021a031c04b065a00041f4803f09f61f5c03e84a903821f52030c799092e1e6a02ec0e3122d012e3dd802f09060e5c06040398a0214143ed403387f601c200ac1b50a2a00040198483000a1efc0008015000a042c17e80ce806700140088497000200540da88d105fa031a008c005000201b44754007800a23da000c007002200cc28884e9036a0184000810718de012c1d082db085e00e2000c033000e01840da800100c60a4c04f40018066001c030801104ee0004035817302022ed403c805d05262572035c033000e004461981b500d501e65da805d05ce0baa035c06105b610bc608805d05260392031c9470e8e0fbc49f400780c61454241851109f206d403a829300ae14542418075036a000400880cd0a2213a4035829304ee13940b98107000e04040d58091175d01ae1fc83f307f6205c083881e80c7145424180630fb1015e241806b017d004628a80570022031c0da8483002a09dc17e80b51289015e0088033002a06d406382fd143500460da8033011a015c4a380110029015e04682770a2213e42728515036a015c003806b89061f4c3f080790fad015e0da8515090601ac046801508a60b7c13b84790a2213940d5809108ba17941db8057059a1f4c3f080cd055a022c0878c290fad015e28a808d090601ac13b81ab0122135c0458056811b145414980d504ca005422982df0002145423c808d03ee1172046c09503320b0428884e5011a146c1ab825c811b092c28884e9186606dc0a1809919ae032c18383cd0306085a032c2fd1289018e1498074806700cc0e784c50042018c2888033002a022424b895509320c144954063806606d405e4033802a06d414984c500420bf4019404b99ae0f3a00acc33011a0e4400a8a3d092e291a00ac1b51866144427c8015011a0e44032804b0156125c4438a19018e05b41568062815728744488061083e0fc40f6816c80c70fc4031404b809628c2032c49f00c90236619808d093e20b2046c0150a2213e461981b5105220dc3db8821012a))) (q (q (ReplayFast.packedGroup 4 0x8c2098005005a02e4277802907a210bc0b7812f003d008e2098005005a02e428d8029085e05bc023801f80ce003e0008034801b0004001c00300ea000c00f8005006e003c01180b900560fdc00680e7012e00a2007c0030ff60a54062400d801e001401282bf00960a040248275001900ae01787d08047008c0ed8003005601d2020cc59012900ae00182b30096007c002802b009205ec07c8402804700140114035806a0cbc3bf40358842010200fc04b000a007c011c025057d007e02782010006034400f82810562011200fc0d100ae013c0d08201000605240288401001e007c0118c1d010a00d40294057809e080400183d500fe015c03a8045808a012202bc04f000607c410083d500fe01d402884010282003c00f8c1d00a7030c5b78121179501460018cc50055013e1918003000a003c00f81dc809700940028003015100960028024808310743b3401f8a2e3234054801e807f000c000803f0016016c06b403f8906015200dc30b003500f6188801a802f005c05640198002006201dc2fd003500d60db8053006a10340404039936a12444db403780ea1f5c14a87f28033036c00c4031800a00ca014c031000200c400c80310052000439e4029852200a401880010e9900a601b8029007203643bc4037806e028414980a2806f) (ReplayFast.packedGroup 3 0xfc00e8011092200343c34011892e123c0068780801f0824020400b80060026000820e800f000c0194005800e007c0078005009a0aa2002c015001e0f14002851a800f001c0048227000b001402d80328013005400783c5000a02c41298137004e005a003c00f000a001c03780010066004c0054007800a00cc00480070022006c38f4007898a001c0054009800a0004004801b890617fa009c2090025003e007801f005a310a007c01b003e00b40188483048e00a4002802d017210bc007401b803e00b4214801f005a029401882090085003e007801a803f007c0b3401b80422de400d8b848043008401e8c0c803f)) (q (ReplayFast.packedGroup 2 0x1424147820e800300140048403000602e400780070016120c00080190076004a004c055000e120c0054005836a00240018c33002a00ec002400180020064008400980060e440044015815e004a002c005011d004e002803880231d44002c011000e00fc0028015003a000c00980010f05004e0028007002a) (ReplayFast.packedGroup 0 0x680070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25343 : (runProg 6 (evenMask 217) (s25343,get4 s25343 0) p25343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h35 h46 h54 h64 h76 h79 h80 h91 h94 h99 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s25343 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5129 u20 20) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5743 u117 117),Z1082,Z1082⟩,⟨(R u124 Z2280 124),Z7624,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3881⟩,⟨⟨Z268,(R Z5287 u109 109),Z268,Z268⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6108,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u124 Z2701 124),(R Z4350 u91 91)⟩,⟨⟨(R Z489 u76 76),(R (R Z5425 u91 91) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6520,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R u57 Z3032 57),(R Z4746 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5537,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2019 71),Z6870,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3524,(R (R (R Z4890 u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5160 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z5815 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2413,(R Z4022 u76 76)⟩,⟨⟨(R u71 Z318 71),(R Z5318 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6212,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4470 u100 100)⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1836,Z6660,Z1836,Z1836⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4784 u76 76) u91 91)⟩,⟨⟨Z895,(R Z5585 u127 127),Z895,Z895⟩,⟨(R Z2077 u100 100),Z6977,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3632,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5199,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1210,Z1210⟩,(R u80 Z2484 80),(R Z4150 u20 20)⟩,⟨⟨(R u7 Z344 7),(R (R Z5359 u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6292,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R Z2876 u127 127),Z4578⟩,⟨⟨Z625,(R (R Z5472 u91 91) u127 127),Z625,Z625⟩,⟨(R (R Z1923 u109 109) u117 117),Z6726,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3357,(R (R (R Z4807 u76 76) u91 91) u114 114)⟩,⟨⟨(R Z967 u91 91),(R Z5651 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7221,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3708,(R (R Z5082 u20 20) u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5230,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1231,Z6012,Z1231,Z1231⟩,(R u35 Z2619 35),(R Z4222 u109 109)⟩,⟨⟨(R u65 Z421 65),(R Z5397 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1720,Z6440,Z1720,Z1720⟩,(R u57 Z2940 57),(R Z4650 u114 114)⟩,⟨⟨(R Z703 u94 94),(R (R Z5499 u91 91) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1976 u118 118),Z6802,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3427,(R Z4863 u76 76)⟩,⟨⟨(R Z1021 u92 92),(R (R (R Z5686 u100 100) u109 109) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2238,Z7278,Z2238,Z2238⟩,Z3762,(R (R (R Z5101 u20 20) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5137 u20 20) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z5749 u117 117) u127 127),Z1105,Z1105⟩,⟨(R (R Z2318 u46 46) u61 61),Z7708,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z3927 u100 100)⟩,⟨⟨Z289,(R (R Z5299 u114 114) u117 117),Z289,Z289⟩,⟨(R u28 Z1346 28),Z6136,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u54 Z2723 54),(R Z4400 u114 114)⟩,⟨⟨Z503,(R (R Z5430 u91 91) u127 127),Z503,Z503⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6580,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,(R u124 (R u121 Z3047 121) 124),(R (R (R Z4756 u20 20) u76 76) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5558 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2041,Z6878,Z2041,Z2041⟩,Z3550,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5173 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5831 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2427,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z5323 u91 91) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1496 u94 94),Z6232,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2830,(R Z4486 u100 100)⟩,⟨⟨(R u28 Z562 28),(R Z5457 u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1885,Z6676,Z1885,Z1885⟩,Z3319,(R Z4792 u76 76)⟩,⟨⟨Z911,Z5605,Z911,Z911⟩,⟨(R Z2082 u100 100),Z7047,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3649,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5209 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,(R (R Z5870 u117 117) u127 127),Z1217,Z1217⟩,Z2491,(R Z4170 u20 20)⟩,⟨⟨(R u71 Z364 71),Z5377,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1611 28),Z6368,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2884,Z4603⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5480 u91 91) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,Z3375,(R (R Z4818 u76 76) u109 109)⟩,⟨⟨Z999,(R (R Z5657 u100 100) u114 114),Z999,Z999⟩,⟨Z2177,Z7235,Z2177,Z2177⟩,Z3716,(R (R Z5088 u20 20) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5243 u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u57 Z1248 57),Z6040,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2640,(R Z4252 u127 127)⟩,⟨⟨Z452,(R (R Z5404 u114 114) u117 117),Z452,Z452⟩,⟨Z1729,Z6460,Z1729,Z1729⟩,(R u121 Z2956 121),(R Z4670 u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1986 7),Z6814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3447,(R (R Z4870 u76 76) u114 114)⟩,⟨⟨(R Z1044 u23 23),(R Z5699 u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2242,Z7291,Z2242,Z2242⟩,Z3823,(R Z5110 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5141 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5791 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u126 Z2391 126),Z7812,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3986 u76 76)⟩,⟨⟨Z296,Z5304,Z296,Z296⟩,⟨(R u28 Z1395 28),Z6168,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4420 u127 127)⟩,⟨⟨(R Z519 u3 3),(R Z5436 u91 91),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u35 Z1822 35),Z6596,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R Z4763 u20 20) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5563 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2048,Z6893,Z2048,Z2048⟩,Z3583,Z4941⟩⟩,⟨⟨⟨Z35,(R (R Z5180 u20 20) u114 114),Z35,Z35⟩,⟨Z1197,(R Z5838 u114 114),Z1197,Z1197⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z4082⟩,⟨⟨(R u71 Z332 71),(R Z5340 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,Z6252,Z1557,Z1557⟩,Z2842,(R Z4502 u100 100)⟩,⟨⟨Z606,(R Z5461 u91 91),Z606,Z606⟩,⟨Z1895,Z6696,Z1895,Z1895⟩,Z3324,(R Z4796 u76 76)⟩,⟨⟨(R Z916 u114 114),Z5612,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u57 Z2095 57),Z7146,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3665,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5216 u91 91) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z5968,Z1222,Z1222⟩,(R Z2501 u128 128),(R Z4178 u20 20)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5384 u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6400,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,Z2910,(R Z4624 u109 109)⟩,⟨⟨(R u80 Z679 80),(R (R Z5485 u91 91) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1954,Z6755,Z1954,Z1954⟩,Z3385,(R Z4833 u76 76)⟩,⟨⟨Z1006,(R (R Z5666 u100 100) u114 114),Z1006,Z1006⟩,⟨(R Z2187 u122 122),Z7262,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3735,(R (R Z5092 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5262 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z6060,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2662 u99 99),Z4280⟩,⟨⟨Z461,(R Z5411 u127 127),Z461,Z461⟩,⟨(R (R Z1759 u100 100) u114 114),Z6480,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2960 121),(R Z4682 u114 114)⟩,⟨⟨(R u80 Z799 80),Z5518,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1993 7),Z6852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3498,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨(R Z1072 u117 117),(R Z5717 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2247,Z7557,Z2247,Z2247⟩,Z3837,(R (R Z5119 u20 20) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5150 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R Z5802 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2401,Z7850,Z2401,Z2401⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z304 7),(R Z5311 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6188,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4446 u114 114)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5442 u91 91) u127 127),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u35 Z1826 35),Z6620,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R u126 Z3198 126),(R (R Z4778 u76 76) u114 114)⟩,⟨⟨Z864,Z5578,Z864,Z864⟩,⟨Z2055,Z6911,Z2055,Z2055⟩,Z3610,(R (R Z4960 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5187 u20 20) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5853 u114 114) u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4130 u20 20) u91 91)⟩,⟨⟨(R u7 Z337 7),(R Z5348 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1574 u23 23),Z6276,(R Z1574 u23 23),(R Z1574 u23 23)⟩,Z2857,(R Z4532 u114 114)⟩,⟨⟨Z620,(R (R Z5467 u91 91) u114 114),Z620,Z620⟩,⟨(R Z1919 u109 109),Z6712,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3351,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5627 u109 109),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2123 121),Z7171,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3690,(R (R Z5069 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5221 u91 91) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1226,Z5988,Z1226,Z1226⟩,(R u121 Z2548 121),Z4212⟩,⟨⟨(R u1 Z392 1),(R (R Z5391 u109 109) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),Z6420,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u80 Z689 80),(R (R Z5494 u91 91) u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1971 u118 118),Z6761,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3413,(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨⟨Z1015,(R (R Z5679 u100 100) u127 127),Z1015,Z1015⟩,⟨Z2212,Z7267,Z2212,Z2212⟩,Z3756,(R (R (R Z5096 u20 20) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5279 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1290 28),Z6092,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2666,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z485,(R Z5418 u91 91),Z485,Z485⟩,⟨(R Z1763 u114 114),Z6500,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3018,(R Z4707 u127 127)⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5527 u100 100),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3505,(R (R Z4880 u76 76) u109 109)⟩,⟨⟨Z1076,(R Z5738 u114 114),Z1076,Z1076⟩,⟨Z2257,Z7603,Z2257,Z2257⟩,Z3866,(R (R Z5123 u20 20) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5130 u20 20) u100 100) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z5744,Z1088,Z1088⟩,⟨(R (R Z2290 u76 76) u100 100),Z7627,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3883⟩,⟨⟨Z269,(R (R Z5288 u109 109) u117 117),Z269,Z269⟩,⟨(R (R Z1339 u94 94) u122 122),Z6120,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u124 Z2710 124),(R Z4358 u91 91)⟩,⟨⟨(R Z490 u76 76),(R Z5426 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6524,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,(R u57 Z3033 57),(R (R Z4752 u20 20) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5538 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z6874,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3545,(R (R Z4891 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5167 u20 20) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z5820 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2415,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u71 Z319 71),(R Z5320 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6216,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2825,(R Z4474 u100 100)⟩,⟨⟨Z555,(R Z5454 u91 91),Z555,Z555⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,(R (R Z3234 u61 61) u64 64),(R Z4786 u76 76)⟩,⟨⟨Z901,(R Z5588 u100 100),Z901,Z901⟩,⟨(R Z2078 u100 100),Z7011,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3642,Z5016⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5203,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1212,(R Z5863 u117 117),Z1212,Z1212⟩,Z2485,(R Z4154 u20 20)⟩,⟨⟨(R u71 Z361 71),(R (R Z5362 u100 100) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z6352,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,(R (R Z2877 u117 117) u127 127),(R Z4590 u109 109)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5473 u91 91) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,Z3359,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨(R Z968 u91 91),(R Z5653 u100 100),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2166,Z7224,Z2166,Z2166⟩,Z3710,(R Z5083 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z5231 u117 117),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1233,Z6020,Z1233,Z1233⟩,Z2620,(R Z4224 u109 109)⟩,⟨⟨(R u65 Z422 65),Z5398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1723,Z6444,Z1723,Z1723⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4654⟩,⟨⟨(R u7 Z716 7),(R Z5500 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,Z3428,(R Z4865 u76 76)⟩,⟨⟨(R Z1022 u92 92),(R (R Z5692 u100 100) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2239 u99 99),Z7284,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3763,(R Z5102 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5138 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5756,Z1108,Z1108⟩,⟨(R u126 Z2386 126),Z7808,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z3974 u76 76)⟩,⟨⟨Z293,(R Z5300 u114 114),Z293,Z293⟩,⟨(R u28 Z1347 28),Z6148,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u54 Z2729 54),Z4402⟩,⟨⟨(R Z514 u3 3),(R Z5432 u91 91),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u35 Z1819 35),Z6584,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u121 Z3058 121),(R (R Z4759 u20 20) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5559 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2042,Z6879,Z2042,Z2042⟩,Z3551,(R (R Z4906 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5174 u20 20) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R Z5832 u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2432,(R (R Z4048 u76 76) u127 127)⟩,⟨⟨(R u71 Z326 71),(R Z5324 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1498 u94 94),Z6240,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2833,(R Z4488 u100 100)⟩,⟨⟨(R u28 Z566 28),(R (R Z5458 u91 91) u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1888,Z6680,Z1888,Z1888⟩,Z3320,(R (R Z4793 u76 76) u114 114)⟩,⟨⟨(R Z912 u114 114),Z5608,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u57 Z2086 57),Z7048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3651,Z5048⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5210 u91 91) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1219,Z5956,Z1219,Z1219⟩,(R u80 Z2493 80),(R Z4171 u20 20)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5379,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u80 Z1640 80),Z6380,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2885,(R Z4608 u117 117)⟩,⟨⟨Z652,(R (R (R Z5482 u91 91) u109 109) u114 114),Z652,Z652⟩,⟨Z1931,Z6743,Z1931,Z1931⟩,Z3378,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1000,(R Z5658 u100 100),Z1000,Z1000⟩,⟨(R Z2183 u122 122),Z7257,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3719,(R (R Z5089 u20 20) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5246 u127 127),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u57 Z1251 57),Z6048,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2646,(R Z4266 u100 100)⟩,⟨⟨Z453,(R Z5405 u114 114),Z453,Z453⟩,⟨Z1735,Z6464,Z1735,Z1735⟩,(R u121 Z2957 121),(R Z4672 u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5507 u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1987 7),Z6815,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3452,(R Z4871 u76 76)⟩,⟨⟨(R Z1046 u23 23),(R (R Z5702 u100 100) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2243,Z7320,Z2243,Z2243⟩,Z3824,(R (R Z5111 u20 20) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5142 u20 20) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5793 u109 109),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u126 Z2393 126),Z7813,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z297,(R Z5306 u127 127),Z297,Z297⟩,⟨(R u28 Z1397 28),Z6172,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4422 u100 100)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z5437 u91 91) u114 114),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u35 Z1823 35),Z6600,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R (R Z4764 u20 20) u76 76) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5565 u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2052,Z6895,Z2052,Z2052⟩,Z3585,Z4947⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5183 u20 20) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,Z5844,Z1198,Z1198⟩,(R (R Z2452 u79 79) u127 127),(R Z4108 u117 117)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5343,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1560,Z6260,Z1560,Z1560⟩,(R Z2849 u23 23),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨Z609,(R (R Z5463 u91 91) u127 127),Z609,Z609⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,Z3326,(R (R Z4798 u76 76) u127 127)⟩,⟨⟨Z932,Z5614,Z932,Z932⟩,⟨(R u121 Z2112 121),Z7147,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3666,(R (R Z5058 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5217 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,Z5976,Z1223,Z1223⟩,(R u57 Z2509 57),(R Z4196 u91 91)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5385,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2911,(R Z4630 u109 109)⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,Z3386,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨Z1008,(R (R Z5668 u100 100) u117 117),Z1008,Z1008⟩,⟨Z2189,Z7263,Z2189,Z2189⟩,Z3737,(R (R Z5093 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5263,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z6068,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2663 u99 99),(R Z4320 u91 91)⟩,⟨⟨Z472,(R Z5412 u117 117),Z472,Z472⟩,⟨(R Z1760 u100 100),Z6484,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2962 121),(R Z4684 u114 114)⟩,⟨⟨(R u80 Z800 80),(R Z5521 u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6857,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,Z3500,(R (R (R Z4877 u76 76) u109 109) u114 114)⟩,⟨⟨(R Z1073 u117 117),Z5718,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2251,Z7569,Z2251,Z2251⟩,Z3840,(R Z5120 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5151 u20 20) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R Z5804 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2402,Z7852,Z2402,Z2402⟩,(R Z4014 u76 76)⟩,⟨⟨(R u7 Z308 7),(R Z5313 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),Z6192,(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,(R u62 (R u54 Z2787 54) 62),Z4450⟩,⟨⟨Z548,(R (R Z5443 u91 91) u100 100),Z548,Z548⟩,⟨(R u35 Z1827 35),Z6624,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z4779 u76 76)⟩,⟨⟨Z882,(R Z5580 u127 127),Z882,Z882⟩,⟨Z2070,Z6912,Z2070,Z2070⟩,Z3611,(R Z4963 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1206 u23 23),(R Z5854 u114 114),(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4134 u20 20)⟩,⟨⟨(R u7 Z338 7),Z5349,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1577 u23 23),Z6280,(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R (R Z2872 u117 117) u127 127),(R Z4552 u127 127)⟩,⟨⟨Z621,(R Z5468 u91 91),Z621,Z621⟩,⟨(R Z1920 u117 117),Z6718,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3352,(R (R Z4804 u76 76) u91 91)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5628 u109 109) u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u121 Z2125 121),Z7185,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3691,(R (R Z5073 u20 20) u91 91)⟩⟩,⟨⟨⟨Z141,Z5222,Z141,Z141⟩,⟨Z1228,Z5996,Z1228,Z1228⟩,(R (R Z2556 u114 114) u117 117),Z4216⟩,⟨⟨(R u1 Z398 1),(R Z5392 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2926 u118 118) u128 128),(R Z4640 u109 109)⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5495 u91 91) u114 114) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1973 u118 118),Z6763,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3422,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R Z1017 u92 92),(R (R Z5680 u100 100) u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2222,Z7268,Z2222,Z2222⟩,Z3758,(R (R Z5097 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5281 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1302 28),Z6096,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2669,(R Z4342 u91 91)⟩,⟨⟨Z486,(R Z5420 u91 91),Z486,Z486⟩,⟨(R (R Z1764 u100 100) u114 114),Z6504,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z3029 57),(R Z4712 u117 117)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z5528 u100 100) u117 117),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u71 Z2012 71),Z6861,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3517,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩,⟨⟨Z1077,(R (R Z5739 u114 114) u117 117),Z1077,Z1077⟩,⟨Z2260,Z7604,Z2260,Z2260⟩,Z3868,(R (R Z5126 u20 20) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5132 u20 20) u100 100) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u54 Z1089 54),(R Z5746 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2310,Z7630,Z2310,Z2310⟩,Z3885⟩,⟨⟨Z270,(R Z5292 u114 114),Z270,Z270⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6124,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2715 u100 100) u114 114),(R Z4390 u109 109)⟩,⟨⟨Z491,(R (R Z5427 u91 91) u117 117),Z491,Z491⟩,⟨(R u35 (R Z1789 u3 3) 35),Z6532,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,(R u57 Z3034 57),(R (R (R Z4753 u20 20) u76 76) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5541 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2024 u99 99),Z6875,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3546,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5168 u20 20) u109 109) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R (R Z5828 u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2417,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z321 71),(R (R Z5321 u91 91) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6224,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2826,(R Z4478 u100 100)⟩,⟨⟨(R u28 Z556 28),(R Z5455 u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1876,Z6668,Z1876,Z1876⟩,Z3317,(R Z4788 u76 76)⟩,⟨⟨Z904,(R (R Z5592 u100 100) u114 114),Z904,Z904⟩,⟨(R Z2079 u100 100),Z7037,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3644,Z5024⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5204 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1213,(R (R Z5865 u117 117) u127 127),Z1213,Z1213⟩,(R u80 Z2487 80),(R Z4162 u20 20)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5369 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6356,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,Z2878,Z4594⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5475 u91 91) u114 114),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1925,Z6735,Z1925,Z1925⟩,Z3372,(R (R (R Z4809 u76 76) u91 91) u117 117)⟩,⟨⟨(R Z969 u91 91),(R Z5654 u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2173,Z7225,Z2173,Z2173⟩,Z3712,(R (R Z5084 u20 20) u117 117)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5234 u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u57 Z1239 57),Z6028,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u35 Z2623 35),Z4236⟩,⟨⟨(R u65 Z424 65),(R Z5399 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1724,Z6448,Z1724,Z1724⟩,(R u121 Z2954 121),(R Z4660 u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5502 u91 91) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3443,(R (R Z4868 u76 76) u109 109)⟩,⟨⟨Z1023,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1023,Z1023⟩,⟨(R Z2240 u99 99),Z7287,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3775,(R (R Z5103 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5139 u20 20),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5768 u114 114),Z1114,Z1114⟩,⟨(R u126 Z2388 126),Z7809,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R Z3978 u20 20) u76 76)⟩,⟨⟨Z294,(R (R Z5302 u114 114) u127 127),Z294,Z294⟩,⟨(R u28 Z1349 28),Z6152,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2735,(R Z4408 u117 117)⟩,⟨⟨(R Z515 u3 3),(R Z5434 u91 91),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u35 Z1820 35),Z6588,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u124 Z3105 124),(R (R Z4761 u20 20) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5561 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2044,Z6881,Z2044,Z2044⟩,Z3568,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5178 u20 20) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1177,Z1177⟩,(R (R Z2449 u79 79) u109 109),Z4056⟩,⟨⟨(R u71 Z328 71),(R (R Z5326 u91 91) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,Z2836,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z599,(R Z5459 u91 91),Z599,Z599⟩,⟨Z1893,Z6684,Z1893,Z1893⟩,Z3321,(R Z4794 u76 76)⟩,⟨⟨(R Z913 u114 114),Z5610,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u57 Z2089 57),Z7049,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3661,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5211 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1220,Z5960,Z1220,Z1220⟩,(R u80 Z2495 80),(R (R Z4174 u20 20) u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z5382 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6384,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2888,Z4610⟩,⟨⟨Z657,(R (R Z5483 u91 91) u109 109),Z657,Z657⟩,⟨Z1937,Z6744,Z1937,Z1937⟩,Z3382,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨Z1002,(R (R Z5659 u100 100) u117 117),Z1002,Z1002⟩,⟨(R Z2185 u122 122),Z7259,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3722,(R (R (R Z5090 u20 20) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5252 u100 100) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1253 57),Z6052,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2660 u99 99),Z4274⟩,⟨⟨Z456,(R (R Z5407 u114 114) u127 127),Z456,Z456⟩,⟨Z1743,Z6472,Z1743,Z1743⟩,(R u121 Z2958 121),(R Z4674 u114 114)⟩,⟨⟨(R u7 Z725 7),(R Z5513 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6821,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,Z3454,(R Z4873 u76 76)⟩,⟨⟨(R Z1047 u23 23),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2244,Z7329,Z2244,Z2244⟩,Z3830,(R (R Z5114 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5144 u20 20) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5795 u109 109) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u126 Z2394 126),Z7815,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z3994 u76 76)⟩,⟨⟨Z298,(R Z5307 u117 117),Z298,Z298⟩,⟨(R u28 Z1400 28),Z6180,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u62 (R u54 Z2781 54) 62),Z4434⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5439 u91 91) u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u35 Z1824 35),Z6612,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z4768 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5571 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2053,Z6896,Z2053,Z2053⟩,Z3596,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5184 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5847 u117 117),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z4120 u127 127)⟩,⟨⟨Z334,(R Z5346 u114 114),Z334,Z334⟩,⟨Z1566,Z6264,Z1566,Z1566⟩,(R Z2850 u23 23),(R Z4524 u109 109)⟩,⟨⟨Z615,(R Z5464 u91 91),Z615,Z615⟩,⟨Z1898,Z6704,Z1898,Z1898⟩,Z3328,(R (R Z4799 u76 76) u91 91)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5619 u114 114),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2117 121),Z7148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3668,(R (R Z5067 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5218 u91 91) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z5980,Z1224,Z1224⟩,(R u57 Z2518 57),Z4200⟩,⟨⟨(R u71 Z370 71),(R Z5386 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6408,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,Z2914,(R Z4631 u109 109)⟩,⟨⟨Z683,(R (R Z5488 u91 91) u114 114),Z683,Z683⟩,⟨Z1963,Z6759,Z1963,Z1963⟩,Z3388,(R (R (R Z4841 u76 76) u100 100) u109 109)⟩,⟨⟨Z1009,(R (R Z5672 u100 100) u109 109),Z1009,Z1009⟩,⟨(R u35 Z2198 35),Z7264,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3752,(R (R (R Z5094 u20 20) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5264 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),Z6080,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2664 u99 99),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z476,(R (R Z5414 u117 117) u127 127),Z476,Z476⟩,⟨(R (R Z1761 u100 100) u114 114),Z6488,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2963 121),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R u80 Z804 80),(R (R Z5524 u100 100) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6858,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,Z3501,(R (R Z4878 u76 76) u109 109)⟩,⟨⟨(R Z1074 u117 117),(R Z5725 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2253,Z7599,Z2253,Z2253⟩,Z3854,(R (R Z5121 u20 20) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5153 u20 20) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),Z5808,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2404,(R Z4016 u76 76)⟩,⟨⟨(R u7 Z315 7),(R (R Z5315 u91 91) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),Z6200,(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,(R u62 (R u54 Z2789 54) 62),Z4458⟩,⟨⟨(R u28 Z549 28),(R (R Z5444 u91 91) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u35 Z1828 35),Z6628,(R u35 Z1828 35),(R u35 Z1828 35)⟩,Z3231,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R Z885 u20 20),(R Z5581 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2071,Z6963,Z2071,Z2071⟩,Z3613,(R (R Z4965 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5193 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5856 u114 114) u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R (R Z2479 u16 16) u64 64),(R Z4138 u20 20)⟩,⟨⟨(R u7 Z340 7),(R Z5356 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u23 23),Z6284,(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R (R Z2873 u117 117) u127 127),Z4562⟩,⟨⟨Z623,(R (R Z5469 u91 91) u117 117),Z623,Z623⟩,⟨(R (R Z1921 u109 109) u117 117),Z6723,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3353,(R (R (R Z4805 u76 76) u91 91) u109 109)⟩,⟨⟨(R Z964 u91 91),(R (R Z5631 u109 109) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7218,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3696,(R Z5075 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5224,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1229,Z6000,Z1229,Z1229⟩,(R Z2584 u58 58),Z4218⟩,⟨⟨(R u65 Z415 65),(R (R Z5393 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1706 u99 99),Z6432,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u80 Z693 80),(R (R Z5496 u91 91) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1974 u118 118),Z6775,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3424,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R Z1018 u92 92),(R (R Z5682 u100 100) u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2236 u99 99),Z7269,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3759,(R (R (R Z5098 u20 20) u91 91) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5284 u127 127),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6100,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u124 Z2697 124),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R Z487 u76 76),(R Z5422 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u35 Z1773 35),Z6512,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u57 Z3030 57),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z5531 u100 100) u127 127),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u71 Z2013 71),Z6862,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3519,(R Z4884 u76 76)⟩,⟨⟨Z1079,(R Z5740 u114 114),Z1079,Z1079⟩,⟨(R u124 Z2271 124),Z7607,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3875,(R (R Z5127 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5134 u20 20) u100 100) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z5747 u117 117),Z1103,Z1103⟩,⟨(R (R Z2316 u46 46) u61 61),Z7631,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3886⟩,⟨⟨Z271,(R Z5298 u114 114),Z271,Z271⟩,⟨(R u28 Z1342 28),Z6128,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u54 Z2722 54),(R Z4392 u109 109)⟩,⟨⟨(R Z492 u76 76),(R Z5428 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6572,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,(R u124 (R u121 Z3046 121) 124),(R (R Z4755 u20 20) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5551 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,Z6876,Z2030,Z2030⟩,Z3547,(R (R Z4898 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5171 u20 20) u109 109) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5829 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2423,(R Z4038 u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z5322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1484,Z6228,Z1484,Z1484⟩,Z2827,(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R u28 Z560 28),(R (R Z5456 u91 91) u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1879,Z6672,Z1879,Z1879⟩,Z3318,(R Z4790 u76 76)⟩,⟨⟨Z907,(R (R Z5594 u100 100) u117 117),Z907,Z907⟩,⟨(R Z2081 u100 100),Z7044,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3645,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5208 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1215,(R Z5867 u127 127),Z1215,Z1215⟩,(R u80 Z2489 80),(R (R Z4166 u20 20) u114 114)⟩,⟨⟨(R u71 Z363 71),Z5375,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,Z6360,Z1606,Z1606⟩,(R u54 Z2882 54),(R Z4598 u114 114)⟩,⟨⟨(R Z650 u109 109),(R Z5478 u91 91),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u54 Z1927 54),Z6739,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3373,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨Z997,(R (R Z5655 u100 100) u109 109),Z997,Z997⟩,⟨Z2175,Z7229,Z2175,Z2175⟩,Z3713,(R (R Z5087 u20 20) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5235 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1242 57),Z6036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u35 Z2632 35),(R Z4240 u117 117)⟩,⟨⟨Z440,(R Z5403 u114 114),Z440,Z440⟩,⟨Z1726,Z6452,Z1726,Z1726⟩,(R u121 Z2955 121),Z4662⟩,⟨⟨(R u7 Z720 7),(R (R Z5503 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6813,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,Z3446,(R Z4869 u76 76)⟩,⟨⟨Z1032,(R (R Z5695 u100 100) u114 114),Z1032,Z1032⟩,⟨(R Z2241 u99 99),Z7290,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3780,(R (R Z5107 u20 20) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5140 u20 20) u109 109),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1123 u94 94),Z5771,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2390 126),Z7810,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z3984 u76 76)⟩,⟨⟨Z295,(R Z5303 u117 117),Z295,Z295⟩,⟨Z1358,Z6160,Z1358,Z1358⟩,(R u62 (R u54 Z2774 54) 62),(R Z4418 u127 127)⟩,⟨⟨(R Z517 u3 3),(R (R Z5435 u91 91) u109 109),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u35 Z1821 35),Z6592,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R (R Z4762 u20 20) u76 76) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z5562 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2047,Z6882,Z2047,Z2047⟩,Z3581,Z4932⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z5836 u109 109) u127 127),Z1182,Z1182⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z4058⟩,⟨⟨(R u71 Z329 71),(R Z5336 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,Z6248,Z1554,Z1554⟩,Z2839,(R Z4494 u100 100)⟩,⟨⟨Z602,(R (R Z5460 u91 91) u117 117),Z602,Z602⟩,⟨Z1894,Z6688,Z1894,Z1894⟩,Z3322,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R Z914 u114 114),(R Z5611 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u57 Z2093 57),Z7091,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3663,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5215 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1221,Z5964,Z1221,Z1221⟩,(R u80 Z2498 80),(R (R Z4176 u20 20) u117 117)⟩,⟨⟨(R u71 Z367 71),Z5383,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,Z6392,Z1659,Z1659⟩,Z2897,(R Z4618 u127 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5484 u91 91) u109 109) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1951,Z6751,Z1951,Z1951⟩,Z3384,(R Z4831 u76 76)⟩,⟨⟨Z1003,(R (R Z5662 u100 100) u127 127),Z1003,Z1003⟩,⟨(R Z2186 u122 122),Z7261,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3733,(R (R Z5091 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5255 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),Z6056,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2661,Z4278⟩,⟨⟨Z459,Z5409,Z459,Z459⟩,⟨Z1756,Z6476,Z1756,Z1756⟩,(R u121 Z2959 121),(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R u80 Z798 80),(R Z5517 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u7 Z1992 7),Z6848,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3488,(R (R Z4875 u76 76) u127 127)⟩,⟨⟨(R Z1049 u23 23),Z5712,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2246,Z7334,Z2246,Z2246⟩,Z3833,(R Z5117 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5148 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5799,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2396 u109 109),Z7847,(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z302 7),(R (R Z5309 u117 117) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1406 28),Z6184,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u62 (R u54 Z2783 54) 62),Z4442⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5440 u91 91),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u35 Z1825 35),Z6616,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z5577 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2054,Z6909,Z2054,Z2054⟩,Z3609,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5186 u20 20) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5851 u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,Z2454,(R Z4126 u20 20)⟩,⟨⟨(R u7 Z335 7),Z5347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1569,Z6272,Z1569,Z1569⟩,(R Z2851 u23 23),Z4528⟩,⟨⟨Z618,(R Z5466 u91 91),Z618,Z618⟩,⟨(R (R Z1918 u109 109) u117 117),Z6708,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,Z3341,(R (R (R Z4801 u76 76) u91 91) u100 100)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5621 u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2119 121),Z7158,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3689,(R Z5068 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5219 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1225,Z5984,Z1225,Z1225⟩,(R u121 Z2547 121),(R Z4208 u100 100)⟩,⟨⟨Z387,Z5387,Z387,Z387⟩,⟨(R u65 Z1692 65),Z6416,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2923,(R Z4632 u109 109)⟩,⟨⟨Z685,(R Z5491 u91 91),Z685,Z685⟩,⟨Z1968,Z6760,Z1968,Z1968⟩,Z3390,(R (R Z4842 u76 76) u100 100)⟩,⟨⟨Z1012,(R Z5673 u100 100),Z1012,Z1012⟩,⟨(R u35 Z2207 35),Z7266,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3754,(R (R Z5095 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5265,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1288,Z6084,Z1288,Z1288⟩,(R Z2665 u99 99),(R Z4334 u91 91)⟩,⟨⟨Z483,(R Z5416 u127 127),Z483,Z483⟩,⟨(R (R Z1762 u100 100) u114 114),Z6492,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R u121 Z2964 121) u122 122),(R Z4706 u127 127)⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z5525 u100 100),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u7 Z1997 7),Z6859,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3503,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R Z1075 u117 117),(R (R Z5731 u109 109) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2255,Z7602,Z2255,Z2255⟩,Z3861,(R Z5122 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5158 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z5810 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2407,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z5316 u91 91),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1461,Z6204,Z1461,Z1461⟩,(R u62 (R u54 Z2790 54) 62),(R Z4466 u127 127)⟩,⟨⟨Z550,(R (R (R Z5448 u91 91) u100 100) u114 114),Z550,Z550⟩,⟨Z1831,Z6656,Z1831,Z1831⟩,(R (R Z3232 u61 61) u64 64),(R Z4781 u76 76)⟩,⟨⟨Z892,(R (R Z5583 u117 117) u127 127),Z892,Z892⟩,⟨Z2072,Z6974,Z2072,Z2072⟩,Z3620,(R (R Z4996 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5196 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1209,(R (R Z5857 u114 114) u117 117),Z1209,Z1209⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z4142 u20 20) u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R Z5357 u100 100) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6288,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,(R (R Z2875 u117 117) u127 127),Z4564⟩,⟨⟨Z624,(R Z5470 u91 91),Z624,Z624⟩,⟨(R (R Z1922 u109 109) u117 117),Z6725,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3355,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨Z966,(R (R Z5649 u117 117) u127 127),Z966,Z966⟩,⟨(R (R Z2159 u46 46) u58 58),Z7219,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3707,(R Z5079 u20 20)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z5227 u109 109),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1230,Z6008,Z1230,Z1230⟩,Z2613,Z4220⟩,⟨⟨(R u65 Z418 65),(R Z5394 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z696,(R (R (R Z5498 u91 91) u114 114) u127 127),Z696,Z696⟩,⟨(R Z1975 u118 118),Z6801,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3425,(R Z4854 u76 76)⟩,⟨⟨Z1019,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1019,Z1019⟩,⟨(R Z2237 u99 99),Z7271,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3760,(R (R Z5099 u20 20) u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z5286 u109 109) u114 114),Z267,Z267⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6104,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2699,(R (R Z4348 u91 91) u114 114)⟩,⟨⟨(R Z488 u76 76),(R (R Z5423 u91 91) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u35 Z1779 35),Z6516,(R u35 Z1779 35),(R u35 Z1779 35)⟩,(R u57 Z3031 57),(R Z4726 u127 127)⟩,⟨⟨Z811,(R Z5534 u109 109),Z811,Z811⟩,⟨(R u71 Z2018 71),Z6869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3521,(R (R Z4888 u76 76) u127 127)⟩,⟨⟨(R u54 Z1080 54),(R (R Z5742 u114 114) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u124 Z2274 124),Z7609,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3880,(R (R Z5128 u20 20) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25343 ok25343)
