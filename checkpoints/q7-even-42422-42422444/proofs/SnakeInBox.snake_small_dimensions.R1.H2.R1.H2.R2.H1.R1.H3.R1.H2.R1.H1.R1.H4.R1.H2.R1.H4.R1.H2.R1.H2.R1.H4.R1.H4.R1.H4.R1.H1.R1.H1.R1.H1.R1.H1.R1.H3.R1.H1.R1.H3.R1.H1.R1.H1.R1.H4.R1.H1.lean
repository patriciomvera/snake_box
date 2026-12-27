import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35390 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105931) (lf 7969786150348663422988) (lf 90117)) (node (lf 2751766563) (lf 85767678803996) (lf 8191327255104513048646) (lf 2751766563)) (node (lf 14564270217) (lf 119859653066816) (lf 14564270217) (lf 14564270217)) (node (lf 2023669) (lf 1103478676735262756) (lf 2023669) (lf 2023669))) (node (node (lf 79174032212100) (lf 1116987274916986924) (lf 8781623037976501747732) (lf 79174032212100)) (node (lf 97318390243469) (lf 475176) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 119853881704524) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975227999) (lf 138002266783818) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1450129) (lf 119853881704455) (lf 972878685319921696) (lf 1450129)) (node (lf 16577405079) (lf 1026915279751823404) (lf 16577405079) (lf 16577405079)) (node (lf 14832853149) (lf 9150621013826612281444) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7010429355525432049672) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 1026926274868150296) (lf 101166479114282) (lf 18143888236565)) (node (lf 15235326147) (lf 1116998268757737530) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 1130500273425743892) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 855758702970912776) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138823) (lf 85771235573788) (lf 972854492306014220) (lf 1138823)) (node (lf 10846892702916925472774) (lf 9150485866255372320796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 981897982089117834) (lf 13422395464) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 1103478676869480486) (lf 2040053) (lf 2040053))) (node (node (lf 42333143932933) (lf 125351036928011) (lf 7305676347593705472022) (lf 42333143932933)) (node (lf 7449468971) (lf 1026930672914726952) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 1035944469373567060) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 1130525565012131902) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7969741127546529169444) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 8412616112101741101100) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943790286) (lf 1130494775062216712) (lf 139652943790286) (lf 139652943790286)) (node (lf 3522861) (lf 6125012661583527231496) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682645) (lf 14227767320) (lf 7453376415266868084784) (lf 121506840682645)) (node (lf 117111478853827) (lf 7114162234) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084363) (lf 1130494776001740822) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391845) (lf 5903624713299868942348) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 94567328481320) (lf 6051252713483388846100) (lf 1409392645)) (node (lf 57727649128457) (lf 1116978477548617756) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 119860189937736) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 1103478677137915946) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 1026926277485690944) (lf 909809595080851478) (lf 385035)) (node (lf 35737416605737) (lf 1026937269984591912) (lf 35737416605737) (lf 35737416605737)) (node (lf 16644776148) (lf 119853881704534) (lf 16644776148) (lf 16644776148)) (node (lf 3178765) (lf 1103512763877933126) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 900805692213133336) (lf 891813892295540772) (lf 1237015)) (node (lf 11732696719620923834398) (lf 954857686116761644) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13134568226422340206660) (lf 134699302060040) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3506491) (lf 7305649318299359805448) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 15435874328) (lf 107764488405060) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 1117012562409111610) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 1130500273828397082) (lf 1941733) (lf 1941733)) (node (lf 3244399) (lf 6493929530858903093260) (lf 3244399) (lf 3244399)))) (node (node (node (lf 73735) (lf 136348770959400) (lf 7010510426915794632724) (lf 73735)) (node (lf 95669055742090) (lf 94561892663336) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 9371981927318366765128) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 1130507971886301232) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 14228217940) (lf 972878684917268506) (lf 1187857)) (node (lf 483379) (lf 868392) (lf 483379) (lf 483379)) (node (lf 122610379350219) (lf 1026940568922259546) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 5682227753418909384712) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 94563100622872) (lf 972878685722574886) (lf 1269787)) (node (lf 106115557171361) (lf 1026915280154820652) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273252903) (lf 1103490769752735756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 6494019600652427411464) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 10469310492) (lf 882809987549134910) (lf 1335331)) (node (lf 57730333745221) (lf 109964048269376) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712428351662) (lf 134702523744288) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 7305631306099873546252) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 105562444922904) (lf 101164465848332) (lf 155659)) (node (lf 6778363941) (lf 85769020981276) (lf 8781650087062056714310) (lf 6778363941)) (node (lf 50032947060803) (lf 125357211287616) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 1130507971080994852) (lf 2007219) (lf 2007219))) (node (node (lf 109960827576454) (lf 109960223064122) (lf 7969714098252183502870) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 136347495383080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237781) (lf 868428) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529118) (lf 138003608961118) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 1144034161180262490) (lf 882793494874718240) (lf 1812127763)) (node (lf 12819161239) (lf 1144008871808286764) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451415) (lf 9372063008604333998182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 5903633718300100444168) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 954873077803057176) (lf 8781541985277836836906) (lf 18143888187405)) (node (lf 14161633475) (lf 109956934729786) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1130507970007253012) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 7969885227341442498568) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 954848892238331932) (lf 6493929535256949604372) (lf 1204363)) (node (lf 15503515811) (lf 1035913683047907356) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1117002666804346952) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 1103489671985922086) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 9060565050) (lf 7453277321781414592534) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1144024264971190312) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 8412697198885266473044) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 1103490773510832196) (lf 3285391) (lf 3285391))) (node (node (lf 1677893637) (lf 17046683659) (lf 828755800930730020) (lf 1677893637)) (node (lf 11585104751532957843482) (lf 9371846803936382615596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181492323) (lf 1130500272620437512) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 6493974564656153624584) (lf 3260721) (lf 3260721))) (node (node (lf 8117288054694580748428) (lf 1117009263874179096) (lf 7969903263730184568880) (lf 8117288054694580748428)) (node (lf 117111478853765) (lf 1026937269984591930) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 134702523662358) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539301) (lf 6493920523659648335884) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 105557411561483) (lf 828750302298767380) (lf 9463472261)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 9150566955237920948296) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 1130507971483648042) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 954873081494143048) (lf 1071939182069088278) (lf 647215)) (node (lf 11215841098488869093392) (lf 704552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794139) (lf 868438) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 1103512764146368586) (lf 3293453) (lf 3293453))) (node (node (lf 10134634630) (lf 1035913683047514136) (lf 891802893152731172) (lf 10134634630)) (node (lf 140200686117039) (lf 1116987273641639980) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134568226422339960868) (lf 1130484879725854732) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3277119) (lf 8781388844198808289288) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 1035953265466703896) (lf 1071965575314260038) (lf 35736342732825)) (node (lf 927851487757353094) (lf 868410) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324327) (lf 1130511268944838682) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 94567328596012) (lf 765693307493105684) (lf 1122439)) (node (lf 26941055131685) (lf 94563771711528) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 116554004594764) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 208915397443676) (lf 1103492971191943216) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214731785) (lf 1144030862041055243) (lf 6125057710773940551712) (lf 2214731785)) (node (lf 1466515) (lf 1117018059967332392) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1144034160576118874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 6272523563778688778248) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 1026915279751708696) (lf 7969903258232626429990) (lf 50031738707987)) (node (lf 869299194305118368) (lf 9150620983040286703660) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214782563847118798886) (lf 137998105378828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 828759097586614280) (lf 3457353) (lf 3457353))) (node (node (lf 3422904355) (lf 1116978477548240924) (lf 7969903271426765963326) (lf 3422904355)) (node (lf 99135754527523827993837576) (lf 9150485886046581620800) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973843120) (lf 1130507970812559392) (lf 15973843120) (lf 15973843120)) (node (lf 3391869) (lf 6493992581253686394892) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 1138712) (lf 7453376395475658784780) (lf 548883)) (node (lf 125355869642914) (lf 864776897476165660) (lf 8781623067663315697738) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 139650862661696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 1103492970386636836) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 5771837451) (lf 7305649325995941199894) (lf 352267)) (node (lf 8707709976289488437388) (lf 12885426216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 1117018059967332428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388959) (lf 138004682702958) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403094675) (lf 15301640203) (lf 7969903254934091546656) (lf 10403094675)) (node (lf 1107989974287270054) (lf 864785693569187884) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12913288357382577569822) (lf 1130484879457419272) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 7010438362724686807048) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 1117002666804314136) (lf 972870984980430890) (lf 88521223397517)) (node (lf 55531042021443) (lf 1035937872303685690) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 972858891627593748) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 8191264170624869285896) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 10470121500) (lf 6051225691885624573972) (lf 1597587)) (node (lf 22542605918217) (lf 8412670146501176623132) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 116561655005256) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 1130514568285077542) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 139647037456442) (lf 101165136936982) (lf 702640716170477700)) (node (lf 11745452199) (lf 622632) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 14227947604) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 1130525565414785092) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 1144039659006836836) (lf 765702103586127908) (lf 117108525670547)) (node (lf 12684992669) (lf 1026915279751970860) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1130507969201946632) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 7305631303900850290696) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615890572) (lf 7114244120) (lf 8781623053369664536624) (lf 8117414157133615890572)) (node (lf 954873085387358340) (lf 119852807929914) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176132714901618730) (lf 1130514567211335702) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309929) (lf 7305577262904345001996) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000375941) (lf 1105960) (lf 7969714097152671875092) (lf 10000375941)) (node (lf 58827831894059) (lf 10469851164) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 136352864600136) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 1130512369530224682) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433745) (lf 116557561364556) (lf 7305631313796454940698) (lf 1433745)) (node (lf 11879702701) (lf 139646433148968) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1144039658134208598) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1130534362850115672) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 109955994943512) (lf 972867686445547556) (lf 18143619768329)) (node (lf 35738356162593) (lf 981879283881033772) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 1130493675819008012) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 7010510420318724866056) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976808796176) (lf 1144040757645852696) (lf 1071967774337515594) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 1144039658134208570) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 137999044902938) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506547) (lf 7305604284502109274124) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 94567328743468) (lf 101165002719252) (lf 1122313)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 116555346772044) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 1130525564072607792) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 1138774) (lf 7305658338692754096160) (lf 10805715085)) (node (lf 20669825044) (lf 136347495776296) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 136354743648356) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 7453115184498247565320) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 119852807700504) (lf 1071947978162110502) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 900825483422728250) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 1130488178797658132) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 792708308187611144) (lf 3244363) (lf 3244363))) (node (node (lf 12013838499) (lf 8043555121041219354652) (lf 8781541999571487998020) (lf 12013838499)) (node (lf 119310502125765) (lf 12885524544) (lf 119310502125765) (lf 119310502125765)) (node (lf 974899) (lf 1130514567882424352) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 738667311682322444) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 7113736203) (lf 8191264172823892541452) (lf 1138821)) (node (lf 125355869642884) (lf 7822320292945868685340) (lf 1071975465952804952) (lf 125355869642884)) (node (lf 981897982089117834) (lf 9372062987713613070400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 134701181108260) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 1105978) (lf 6494001593950499291158) (lf 1400971)) (node (lf 4228259887) (lf 109956263641128) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 139646433312844) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555360443547838) (lf 1103492972131467326) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013723795) (lf 1106026) (lf 999887085186564128) (lf 12013723795)) (node (lf 1107989973884518550) (lf 7822320301741961707564) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967062734) (lf 1103469878763061256) (lf 14967062734) (lf 14967062734)) (node (lf 3309867) (lf 8191029983444245594120) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 125351037075480) (lf 909828291610361904) (lf 121506572230805)) (node (lf 46734143692805) (lf 116553870311482) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282128667113555558440) (lf 1130534358286712852) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277151) (lf 999873891047030792) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 7305604288900155785236) (lf 872488965)) (node (lf 57727112241161) (lf 9371900838335818137628) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695943) (lf 9150539933640156676168) (lf 1695943) (lf 1695943)) (node (lf 2040055) (lf 134701315325990) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 105558888153099) (lf 8191246163922941165590) (lf 253969)) (node (lf 16040452263) (lf 136347495530536) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 9150611997831264501844) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227913) (lf 1130514570432561222) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747794) (lf 1144040758518464614) (lf 7453277329477995986980) (lf 116558702747794)) (node (lf 69823350956063) (lf 1144008871808434220) (lf 69823350956063) (lf 69823350956063)) (node (lf 59930430971973) (lf 1130514566271811592) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 6125057697579801018376) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1026940568519524376) (lf 999903583229689918) (lf 6375612447)) (node (lf 1630279) (lf 14630469690) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 1130491477735243802) (lf 7315742765) (lf 7315742765)) (node (lf 3441003) (lf 666609717644263436) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 126452897726504) (lf 7969732111551181389844) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1035913683316555804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 1007723) (lf 138000118644778) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 9329000524) (lf 738675008263716890) (lf 1433735)) (node (lf 11879686289) (lf 1117012562409111592) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 14630600794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227925) (lf 134706147213416) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233365) (lf 126450682626072) (lf 828759099599880230) (lf 48930482233365)) (node (lf 106115691389105) (lf 11543593004) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130500272888872972) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 7969741112153366380552) (lf 3195205) (lf 3195205))) (node (node (lf 10805805200) (lf 900805692213231644) (lf 122058139566174) (lf 10805805200)) (node (lf 40136939708425) (lf 136347495776314) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 1130494776672829472) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 8781343810401557757964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 1026915282369413164) (lf 8781541973183208931348) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 109955995090984) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200348022960848916) (lf 139646433149004) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1941693) (lf 1130534360165761072) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 14630469643) (lf 7305703374689027883040) (lf 11879456905)) (node (lf 12819308711) (lf 900814488306401324) (lf 12819308711) (lf 12819308711)) (node (lf 6241820749) (lf 139653412798566) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 6124985639985762959368) (lf 3178785) (lf 3178785))) (node (node (lf 119857237680266) (lf 7114014744) (lf 792726999885283370) (lf 119857237680266)) (node (lf 6644392003) (lf 12885426234) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846534) (lf 1130493676355878932) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 101164197412872) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 7969903275824812474438) (lf 15235080355)) (node (lf 119310502125705) (lf 116561118134336) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 1130534359092019232) (lf 811091) (lf 811091)) (node (lf 3408255) (lf 7969759128750899150860) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 85771235328024) (lf 792710507210866700) (lf 155653)) (node (lf 3020234789) (lf 981870486714007580) (lf 972886378143219782) (lf 3020234789)) (node (lf 972888033719779464) (lf 8412697187890150195264) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056437) (lf 1130500274499485732) (lf 2056437) (lf 2056437))) (node (node (lf 900799099506311300) (lf 1144008871808172043) (lf 1071938082557460500) (lf 900799099506311300)) (node (lf 103915460010125) (lf 125351036928040) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 1117012562409111628) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975227967) (lf 134704671424600) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1204243) (lf 119856096428122) (lf 7305766425083811184672) (lf 1204243)) (node (lf 12819259559) (lf 1035922479140782124) (lf 12819259559) (lf 12819259559)) (node (lf 14832803997) (lf 1117018059967381604) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7969660047360073564168) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 105560230330392) (lf 7305766430581369323562) (lf 18143888236557)) (node (lf 13624729795) (lf 1144019866924613690) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 134702523645972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 7305793433487435923464) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 864776899690758172) (lf 8781623033578455236620) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9371846795140289593372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1026930672914759752) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 125353654517818) (lf 7453250300183650320406) (lf 42334217805837)) (node (lf 4228243495) (lf 1035937872303685672) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038389123694614) (lf 116555346788436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 134702925938750) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 16643981323) (lf 747687705076613156) (lf 1220629)) (node (lf 32439015923739) (lf 8486403088396713525292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 1103475376321282056) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 7010456377123196321800) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638221) (lf 1026937269984591896) (lf 7969885249331675054128) (lf 103914654638221)) (node (lf 125907571876035) (lf 136347495530554) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 1130496975025029142) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 6051198665889813790732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 3892641799) (lf 6125039689778361270292) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 119857237147676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 66528440295513) (lf 1130500274902138922) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 253959) (lf 1035933476740448320) (lf 8781559988681230073878) (lf 253959)) (node (lf 26941055115281) (lf 1035944469373550632) (lf 26941055115281) (lf 26941055115281)) (node (lf 136354006204616) (lf 1144034160575987798) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195149) (lf 1130534361642156102) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 85767007469592) (lf 101166076461092) (lf 10256524826167014998022)) (node (lf 11732696719070832476190) (lf 9150539918246993887276) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134568226422340206628) (lf 137997836943368) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3522875) (lf 7969732104954111623176) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 868376) (lf 909835988728627270) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1144034160575987770) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 134702523695130) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 7305586270103599759372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 139646432772107) (lf 747678908983590932) (lf 188423)) (node (lf 94569476931722) (lf 864785690750451752) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 1117002666804592712) (lf 14295916691) (lf 14295916691)) (node (lf 1007725) (lf 1103489672657010736) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 1026937272601968724) (lf 101165405372442) (lf 1140957193)) (node (lf 417827) (lf 16643981352) (lf 417827) (lf 417827)) (node (lf 122610245066907) (lf 9150612001129799385178) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 5903588682303826657288) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 954857684640038936) (lf 101166210678822) (lf 50029725442067)) (node (lf 106115557105825) (lf 9150611975841031946284) (lf 106115557105825) (lf 106115557105825)) (node (lf 56631493189671) (lf 1130512367516958732) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 828755799051681800) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 1026906483658653724) (lf 7453376422963449479230) (lf 2617548835)) (node (lf 48933166948361) (lf 8412616123096857378880) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958125) (lf 101165808181280) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 7453205258689818394636) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 116557561364504) (lf 7305766414088694906892) (lf 286731)) (node (lf 125905692565667) (lf 1116978477548388380) (lf 1071965570348154950) (lf 125905692565667)) (node (lf 58829979623499) (lf 126456722931776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1103489671851704356) (lf 2056439) (lf 2056439))) (node (node (lf 1138699) (lf 5100748811) (lf 720658410730946582) (lf 1138699)) (node (lf 8707655931444491223180) (lf 139646432919592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307415701) (lf 16643981388) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 16443179112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 1144034160575987723) (lf 7453376406470775062560) (lf 3422773267)) (node (lf 16577454247) (lf 105564659515436) (lf 16577454247) (lf 16577454247)) (node (lf 69825364451407) (lf 1144050653250650218) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 6124994647185017716744) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875818004) (lf 13422362648) (lf 7969903260431649685546) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 981894675969933370) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 1130512368053829652) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 891787499989942280) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 85771235803164) (lf 828744804740546580) (lf 1335435)) (node (lf 15503581351) (lf 85769021128732) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 1144024264971223112) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1130511269750145062) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 7114014731) (lf 7969786155846221561878) (lf 95118293082253)) (node (lf 11879702695) (lf 116553870311464) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 9371927890719907987540) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 1130514570298343492) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 1035953267949748324) (lf 7305676355290286866468) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 954857684640301100) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 828750301493461000) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939732) (lf 1144030862041055256) (lf 8781560002974881234992) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 116555346772026) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 138001058545686) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 828743704692031500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 105562444922920) (lf 7231844334202947633172) (lf 10000343173)) (node (lf 58827026571307) (lf 9371927859933582409756) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695945) (lf 125357748158536) (lf 1695945) (lf 1695945)) (node (lf 206716307046488) (lf 1103489672254357546) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 81605370723245044590002182) (lf 981894679258415176) (lf 6125039693076896153626) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 125351037157416) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 16643981398) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162383) (lf 1130534361910591562) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 85769020735512) (lf 8781541981979301953572) (lf 18143619768341)) (node (lf 17114325167) (lf 119858310889516) (lf 17114325167) (lf 17114325167)) (node (lf 125909316706469) (lf 1130488178260787212) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 6272640657369000624136) (lf 3309887) (lf 3309887))) (node (node (lf 35736342700049) (lf 125351439925272) (lf 972888582535184458) (lf 35736342700049)) (node (lf 8486430125394151096454) (lf 16643981370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 1130512368456482842) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 864785690750451723) (lf 7969786154746709934100) (lf 1237127)) (node (lf 26941055131661) (lf 981879282806915112) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 14227767372) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 1130514568956166192) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 119855827861590) (lf 6493992592248802672672) (lf 3288473609)) (node (lf 20669939748) (lf 1144039658134208552) (lf 20669939748) (lf 20669939748)) (node (lf 9224371956933029609626) (lf 9372063002007264231514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 6493884492663606050824) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 94565113888792) (lf 8191327237512327004198) (lf 85231410240267290920763402)) (node (lf 869299194305052832) (lf 1116987273641803820) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214755541699262988326) (lf 1130534357749841932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 7010555456314998652936) (lf 3490121) (lf 3490121))) (node (node (lf 6644129827) (lf 774704901707366428) (lf 7453376426261984362564) (lf 6644129827)) (node (lf 12101532535098123534344) (lf 9371846814931498893376) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1007735) (lf 1103489671583268896) (lf 1007735) (lf 1007735)) (node (lf 3416479) (lf 828752500785184780) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 125353654517784) (lf 7969885229540465754124) (lf 548899)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 999910174930747466) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1026926275271098432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 614411) (lf 119855827861562) (lf 7453223278585886048278) (lf 614411)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1144039658134208588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773386943) (lf 1103489673596534846) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 15436144742) (lf 909815092638990368) (lf 12013707411)) (node (lf 1107989974287270038) (lf 9150449846254446313516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12913288357382309134366) (lf 1130485978969063432) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195179) (lf 7231799291609604079624) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 116553870311448) (lf 8781623050071129653290) (lf 121506840682651)) (node (lf 46734412161093) (lf 109958276907066) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738601) (lf 1130525562193559572) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 909801898499457032) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 1026906486276390940) (lf 6125012668180596998164) (lf 1597603)) (node (lf 57727112241189) (lf 8486457122796149047324) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 8412670170690432434248) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 1103500667102363686) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 139646432919563) (lf 7453367393773962166294) (lf 774698310208405636)) (node (lf 12819226795) (lf 125351037075496) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 136353669906516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 134703328591940) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 1117019160754192486) (lf 828759099465662500) (lf 117108525670533)) (node (lf 105565801250972) (lf 1035922479140929580) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007331) (lf 1103489669972656136) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 7969714090555602108424) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 136347495612440) (lf 1071953475720249392) (lf 2214846491)) (node (lf 1026930679425286276) (lf 704570) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1130525562327777302) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 7453151215494289850380) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074117765) (lf 327691) (lf 720657311219318804) (lf 11074117765)) (node (lf 58827831861283) (lf 136349911810076) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 139651399532616) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 1130514568553513002) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695889) (lf 1105996) (lf 7453205266386399789082) (lf 1695889)) (node (lf 12953460911) (lf 14630469672) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 1144050653250650198) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 134705073422430) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 5771690008) (lf 8781623046772594769956) (lf 48930482233367)) (node (lf 175926223028272) (lf 9150566939844758159404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 1130494775330652172) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 7231871349203642138632) (lf 3440961) (lf 3440961))) (node (node (lf 10625612834976808763408) (lf 136347495776280) (lf 999917876880851032) (lf 10625612834976808763408)) (node (lf 1646665) (lf 126450951569466) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 1130534358689366042) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 11543830572) (lf 855765300040679444) (lf 22541666230281)) (node (lf 11068532859376786292772) (lf 94565113888808) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544200349672429731908) (lf 1117009263874179148) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007261) (lf 134701986414640) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 136348770959446) (lf 8191102054232423186464) (lf 11879456909)) (node (lf 12819308723) (lf 139646433312808) (lf 12819308723) (lf 12819308723)) (node (lf 6241869909) (lf 139653278580836) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 5534689829625983565832) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 475160) (lf 828759099868315690) (lf 120407060603027)) (node (lf 5033730115) (lf 105558217064506) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 720657312494387220) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 8781442887394336833544) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 94568469331996) (lf 972885278631592004) (lf 15235063971)) (node (lf 110514274869385) (lf 1035933474257207360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007715) (lf 1103503965234642976) (lf 1007715) (lf 1007715)) (node (lf 3539325) (lf 7453232280287582666764) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 9329000472) (lf 909804097522712588) (lf 1204357)) (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 954873077803089992) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 1103512761596231716) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 475147) (lf 7969741119849947774998) (lf 1663115)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1144050653250650188) (lf 48934106488855) (lf 48934106488855)) (node (lf 9408965512754617893054) (lf 1130514569895690302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161207443) (lf 868363) (lf 1071944679627227168) (lf 14161207443)) (node (lf 16711688377) (lf 900814489246040108) (lf 16711688377) (lf 16711688377)) (node (lf 17047478490) (lf 1130491476527284232) (lf 17047478490) (lf 17047478490)) (node (lf 3326251) (lf 675614717875765256) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186381) (lf 126450682920984) (lf 972878686393663536) (lf 103914386186381)) (node (lf 55531042086981) (lf 5771984954) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751456828358694338600) (lf 1130488178931875862) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 1071931485487693832) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 94560953106439) (lf 7453178241490100633620) (lf 1409359877)) (node (lf 26940786647049) (lf 10469687324) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827023) (lf 981894675970048072) (lf 1827023) (lf 1827023)) (node (lf 17114783975) (lf 137999850209318) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 12885426183) (lf 8781541974282720559126) (lf 385041)) (node (lf 16040583343) (lf 139646433067048) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 9371981933915436531796) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260681) (lf 1103500669249847366) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 136348770959466) (lf 7969786163542802956324) (lf 116558232961156)) (node (lf 69823216705583) (lf 954857684774584364) (lf 69823216705583) (lf 69823216705583)) (node (lf 59930430971941) (lf 1103500665089097736) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391803) (lf 6272631650169745866760) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 119853881704472) (lf 104465953521726) (lf 2080595991)) (node (lf 56630687899719) (lf 1026940568519524410) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 8781316788803793485836) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 126450682626059) (lf 738671709728833556) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9150620974244193681436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 9371972920119112007752) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 1130534359763107882) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 136348770959436) (lf 7453250302382673575962) (lf 1695879)) (node (lf 12953460881) (lf 1144034160575987752) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 136354072559706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 138004682096744) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 7113867288) (lf 7969786164642314584102) (lf 48929945329673)) (node (lf 106115691389089) (lf 136350985551916) (lf 106115691389089) (lf 106115691389089)) (node (lf 65428391796839) (lf 134702523580428) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162439) (lf 8191102041038283653128) (lf 3162439) (lf 3162439))) (node (node (lf 12886220956) (lf 85767007567900) (lf 1071978769453793374) (lf 12886220956)) (node (lf 57730333745223) (lf 139646433312826) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 1130496975696117792) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 6125039685380314759180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 1035922481624170540) (lf 7969903248337021779988) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 5100748840) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429617172) (lf 14630469708) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1810621) (lf 134703329247300) (lf 1810621) (lf 1810621))) (node (node (lf 1187977) (lf 14630871130) (lf 792721502327144480) (lf 1187977)) (node (lf 12819308695) (lf 94563100737580) (lf 12819308695) (lf 12819308695)) (node (lf 6241820701) (lf 16643981418) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 6272559592575707807752) (lf 3244321) (lf 3244321))) (node (node (lf 981870491076804746) (lf 139646432919576) (lf 891813892698193962) (lf 981870491076804746)) (node (lf 13356277955) (lf 1026926274868150330) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 1071957875511640072) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 864776894657544220) (lf 8191264204709729747014) (lf 12013887651)) (node (lf 14564270277) (lf 9150539929242110165056) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 1103473179177041956) (lf 811059) (lf 811059)) (node (lf 3441023) (lf 765688909446594572) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 9060024344) (lf 891813890684928012) (lf 286725)) (node (lf 55528357437477) (lf 10469457948) (lf 8781623065464292442182) (lf 55528357437477)) (node (lf 1663051) (lf 981890278997311552) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 134702523777060) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 105557411708939) (lf 6493974572352735019030) (lf 900799099506311300)) (node (lf 130303739076749) (lf 126450682773544) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 15301640268) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975096895) (lf 118759604838488) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 855771897110446112) (lf 1543675923)) (node (lf 12819259543) (lf 94565114003500) (lf 12819259543) (lf 12819259543)) (node (lf 121510666338460) (lf 1144039658134257764) (lf 121510666338460) (lf 121510666338460)) (node (lf 3260711) (lf 666607518621007880) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 1116998268757737496) (lf 7453376411968333201450) (lf 15944730714125)) (node (lf 14161600707) (lf 109956263641146) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 138001058529300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 7969876220142187741192) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 900805696709787676) (lf 1071933684510949388) (lf 1335431)) (node (lf 10847144907794660253702) (lf 10469605404) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132458688525) (lf 1035937872303718472) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007253) (lf 138001058676774) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 126453166161978) (lf 7969759134248457289750) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 109958276907048) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1117009263874195540) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 138001460822078) (lf 3252619) (lf 3252619))) (node (node (lf 1946361877) (lf 16644137080) (lf 8781397866791225835556) (lf 1946361877)) (node (lf 11585104751532957909034) (lf 900814490588217388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 1130496974085505032) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7305604282303086018568) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 1035944469373550616) (lf 891809490222497840) (lf 121506840682637)) (node (lf 125908377182403) (lf 139646433067066) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 1103478675795738646) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 6124985642184786214924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 9060171816) (lf 6272613642368306118676) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 8486484144393913319452) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972615) (lf 8486484168583169130568) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264484952) (lf 134702523826218) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 385055) (lf 1116998270033264704) (lf 972859989864153110) (lf 385055)) (node (lf 35737416572945) (lf 1117009263874179112) (lf 35737416572945) (lf 35737416572945)) (node (lf 16644776136) (lf 15301640278) (lf 16644776136) (lf 16644776136)) (node (lf 3244301) (lf 1130525565817438282) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 10469212184) (lf 7305766427282834440228) (lf 84023517438318590189256710)) (node (lf 12953575599) (lf 11543429164) (lf 12953575599) (lf 12953575599)) (node (lf 13134550210374361710628) (lf 1130534357481406472) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211583) (lf 8191093033839028895752) (lf 3211583) (lf 3211583))) (node (node (lf 6375858207) (lf 16643981336) (lf 972886383511928902) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 15301640250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 138001058578458) (lf 15906676909) (lf 15906676909)) (node (lf 3309935) (lf 7453160222693544607756) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 139647305891880) (lf 6494019607249497178132) (lf 319495)) (node (lf 95668988559498) (lf 900814488306286632) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 1144024264971468872) (lf 14698569923) (lf 14698569923)) (node (lf 1007709) (lf 1103490772168654896) (lf 1007709) (lf 1007709))) (node (node (lf 2214731789) (lf 116557561544788) (lf 7453376403172240179226) (lf 2214731789)) (node (lf 417811) (lf 17046683688) (lf 417811) (lf 417811)) (node (lf 122610245001371) (lf 1035947768177016922) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 6051162634893771505672) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 981879282806915096) (lf 1071957877524906022) (lf 50031738724379)) (node (lf 106115288670369) (lf 9371972904725949218860) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 1130514566540247052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7010528434717234380808) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 1035913683047612444) (lf 891817186803892286) (lf 2885984291)) (node (lf 57729259970569) (lf 8486403099391829803072) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 138001058627616) (lf 16040960177) (lf 16040960177)) (node (lf 3219847) (lf 7969714092754625363980) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 1105944) (lf 7453340366678639755276) (lf 548875)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 8191327257303536304202) (lf 125905692565637)) (node (lf 58829979639883) (lf 12885770304) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 1103490771363348516) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 9328754746) (lf 6272631657866327261206) (lf 106507)) (node (lf 8707709976289488486540) (lf 900825483422728232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 17046683724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902398014) (lf 16845832296) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570256915) (lf 1144034161448697946) (lf 891800694129475616) (lf 5570256915)) (node (lf 16577454231) (lf 8412580083304722071596) (lf 16577454231) (lf 16577454231)) (node (lf 69825364451359) (lf 1103458883646619656) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457321) (lf 6493929528659879837704) (lf 3457321) (lf 3457321))) (node (node (lf 10478164980977407000588) (lf 1026930672914726936) (lf 909820590197129258) (lf 10478164980977407000588)) (node (lf 1613893) (lf 13422362682) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1130514567077117972) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 8781541966586139164680) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 7969669061156398088212) (lf 1597579)) (node (lf 1035923583015338118) (lf 1116978477548535836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 954873077937373256) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 1103490771497566246) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 9329000506) (lf 792716004769005590) (lf 95118293049477)) (node (lf 12819243183) (lf 5771984936) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882121) (lf 125358553464916) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 1103500669115629636) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 1117018061242564708) (lf 7453250307880231714852) (lf 5704491029)) (node (lf 12953559213) (lf 981879282807177260) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 138001058430984) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 7010483398720960593928) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615939724) (lf 704536) (lf 8191327243009885143088) (lf 8117414157133615939724)) (node (lf 125908377182341) (lf 1117009263874179130) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176133265261609002) (lf 1130507970141470742) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 7010429357724455305228) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074084997) (lf 109960223064104) (lf 7305631310497920057364) (lf 11074084997)) (node (lf 58826892337187) (lf 125354795368476) (lf 58826892337187) (lf 58826892337187)) (node (lf 1646737) (lf 126457259802696) (lf 1646737) (lf 1646737)) (node (lf 136905708437720) (lf 1130511270018580522) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187979) (lf 13422878792) (lf 6272613645666841002010) (lf 1187979)) (node (lf 11215908654132681310224) (lf 7114244136) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52233044189211) (lf 17046683734) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 1103503968992739416) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1144000075715018776) (lf 7969903257133114802212) (lf 13745439023113)) (node (lf 139650863194286) (lf 8412697176895033917484) (lf 139650863194286) (lf 139650863194286)) (node (lf 130307497435301) (lf 1103469879031496716) (lf 130307497435301) (lf 130307497435301)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 1144039658134208536) (lf 999910180299456586) (lf 87045020344130017658339344)) (node (lf 1035937878814244998) (lf 17046683706) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 1130514567479771162) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 7010456379322219577356) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 792714905257377812) (lf 1368199)) (node (lf 24741897609229) (lf 11543085096) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 1026937269984591948) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056413) (lf 1103500667773452336) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 1106006) (lf 738678306798600224) (lf 3288604689)) (node (lf 20669939732) (lf 1117019159478976552) (lf 20669939732) (lf 20669939732)) (node (lf 9224362949183415074970) (lf 126459138850916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 7010393326728413020168) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 109955995090968) (lf 972868785957175334) (lf 85232590831888008332066826)) (node (lf 869298094524989600) (lf 1144008871808679980) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526599) (lf 1103464382010146836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 7305703361494888349704) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 774704902915325980) (lf 7969885260326791331908) (lf 11208532131)) (node (lf 12101532535098123517960) (lf 105558888251456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 974947) (lf 1130512368859136032) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 7453223273088327909388) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161944) (lf 8781541968785162420236) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 9371810766343270563868) (lf 1071967769371410506) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1035933474525855808) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 1103500666968145956) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 119856096297018) (lf 7969732112650693017622) (lf 1155211)) (node (lf 3288719403) (lf 105560230330408) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 1144040757645852748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678942) (lf 1130511271360757822) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161191059) (lf 15435874315) (lf 972865487422292000) (lf 14161191059)) (node (lf 1107986675349635222) (lf 9371810775139363586092) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105785658223678075989245982) (lf 1103466580228128776) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 7453160220494521352200) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 5771984920) (lf 999892582744703018) (lf 86322065875085)) (node (lf 55530505183301) (lf 1117002666804314170) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139051561) (lf 134700107366420) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539291) (lf 8191327221019652587528) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 1035913685531148316) (lf 6272586620770541846548) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 954848890023739420) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 8486457146985404858440) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 1130522264866586662) (lf 17114800375) (lf 17114800375))) (node (node (lf 774704907479523466) (lf 139647305891898) (lf 7453376400973216923670) (lf 774704907479523466)) (node (lf 16040452267) (lf 126450682921000) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 139652204838996) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 1144040758250029158) (lf 7010555471708161441828) (lf 85771907383428)) (node (lf 1564735) (lf 94565114150956) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130511267736879112) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506485) (lf 8191075019440519381000) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 139646433148952) (lf 909831590682116158) (lf 2214846487)) (node (lf 1026937276495052932) (lf 7114244154) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742821) (lf 134700241584150) (lf 7315742821) (lf 7315742821)) (node (lf 3359083) (lf 7969660049559096819724) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 1138728) (lf 6272631656766815633428) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 139648446742556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 1130525563669954602) (lf 2056315) (lf 2056315))) (node (node (lf 1433739) (lf 1138764) (lf 7969714100451206758426) (lf 1433739)) (node (lf 106114751766673) (lf 1035947767908483112) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961290) (lf 125358956118106) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 138003608305758) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 327704) (lf 999889284209819684) (lf 48929945346057)) (node (lf 175926223028256) (lf 125355869110316) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 1130496974353940492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 7305658325498614562824) (lf 3522881) (lf 3522881))) (node (node (lf 106113677893777) (lf 139646433312792) (lf 118759604682840) (lf 106113677893777)) (node (lf 48933166964805) (lf 1117019159478976570) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 1103472079396962336) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375481) (lf 7969687071156861091852) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926016521) (lf 11543085067) (lf 7969876226739257507860) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 1116987273641295912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429731860) (lf 704588) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007229) (lf 96765278486576) (lf 2007229) (lf 2007229))) (node (node (lf 1187981) (lf 139646433148939) (lf 747685506053357600) (lf 1187981)) (node (lf 12416606375) (lf 1144050653250650152) (lf 12416606375) (lf 12416606375)) (node (lf 6241869901) (lf 15435907174) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 5682263782215928414216) (lf 3440925) (lf 3440925))) (node (node (lf 85772310036618) (lf 125351036928024) (lf 7305703380186586021930) (lf 85772310036618)) (node (lf 5033746499) (lf 105558888153146) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130491477332590612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 909828288926007304) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 8486276978811053899804) (lf 999906876395864132) (lf 11476983971)) (node (lf 14564270279) (lf 105560230428736) (lf 14564270279) (lf 14564270279)) (node (lf 1007699) (lf 1130525562998865952) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 828755799320117260) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 85771235426332) (lf 8781559983183671934988) (lf 1335429)) (node (lf 56627600613411) (lf 109961632350236) (lf 56627600613411) (lf 56627600613411)) (node (lf 119860593516682) (lf 109956934762568) (lf 119860593516682) (lf 119860593516682)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1138746) (lf 8781397859094644441110) (lf 1155085)) (node (lf 3154468903) (lf 981894675969933352) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 14227783764) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 1103500668712976446) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1138794) (lf 6494001601647080685604) (lf 12013756563)) (node (lf 16644571321) (lf 8043681230626878980140) (lf 16644571321) (lf 16644571321)) (node (lf 139652943790286) (lf 1103472077786349576) (lf 139652943790286) (lf 139652943790286)) (node (lf 3391789) (lf 5903651732698609958920) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 7114162200) (lf 101166881767472) (lf 121506572230797)) (node (lf 55531042021381) (lf 119852807847994) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282196222757367775272) (lf 1130491477466808342) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 94567060045864) (lf 7969687075554907602964) (lf 2483101701)) (node (lf 57727649128485) (lf 1035913683047989276) (lf 57727649128485) (lf 57727649128485)) (node (lf 1958095) (lf 13422477384) (lf 1958095) (lf 1958095)) (node (lf 2089207) (lf 1103512761730449446) (lf 2089207) (lf 2089207))) (node (node (lf 647185) (lf 12886007872) (lf 7969903249436533407766) (lf 647185)) (node (lf 8781505959783715651750) (lf 116554004594728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136354006204616) (lf 9372062998708729348180) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293449) (lf 1130525565549002822) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 1144050654123114616) (lf 792723701350400036) (lf 954848892909928580)) (node (lf 69823216705567) (lf 116559775957036) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1130522262853320712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 6493992579054663139336) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 1144034160575987736) (lf 909834889216999492) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1035947767908483130) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613)) (node (lf 3539307) (lf 6051207673089068548108) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7231862348606289805445) (lf 126453166161960) (lf 6272640663966070390804) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 1116978477548781596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586579) (lf 1035937872572366920) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 138001058758704) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 139646433067019) (lf 7305703371390492999706) (lf 1695919)) (node (lf 864788446912544912) (lf 15301640232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 139652607492186) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 5460866824533992112136) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233353) (lf 94561892663320) (lf 792724800862027814) (lf 48930482233353)) (node (lf 106115691323553) (lf 139649520484396) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 138001058463756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 747672311913824264) (lf 3211591) (lf 3211591))) (node (node (lf 105563922071696) (lf 954848888546983964) (lf 130854232637544) (lf 105563922071696)) (node (lf 48933166964745) (lf 1144050653250650170) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718415) (lf 1103478676466827296) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 6272613637970259607564) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 94565113888779) (lf 909808495569223700) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 5771837480) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1026940568519524428) (lf 121510599237843) (lf 121510599237843)) (node (lf 1126034063100707004) (lf 138001998348358) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 11879587985) (lf 1035947770123173978) (lf 891813892027105312) (lf 11879587985)) (node (lf 12416508055) (lf 981879282807029804) (lf 12416508055) (lf 12416508055)) (node (lf 6241755165) (lf 17046683754) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 6493920521460625080328) (lf 3277089) (lf 3277089))) (node (node (lf 119857170497674) (lf 981890277923356696) (lf 972878685991010346) (lf 119857170497674)) (node (lf 13624713411) (lf 1035933474257109050) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 1130496974890811412) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 7231979435594699227144) (lf 3424597) (lf 3424597))) (node (node (lf 15235113123) (lf 900805692213379100) (lf 909835983359918150) (lf 15235113123)) (node (lf 13490495625) (lf 12885606464) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 1130494776941264932) (lf 679987) (lf 679987)) (node (lf 3473791) (lf 828759097855049740) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 9328607256) (lf 972878683977744396) (lf 548869)) (node (lf 6778331173) (lf 1026906483658801180) (lf 999907975907491910) (lf 6778331173)) (node (lf 58829174317131) (lf 9371927879724791709760) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 138001058660388) (lf 2007251) (lf 2007251))) (node (node (lf 109960357789828) (lf 105562444922938) (lf 828750302432985110) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 7114014760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237829) (lf 15435874380) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 138003206307928) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 1144034160575987719) (lf 7305793446681575456800) (lf 1812111379)) (node (lf 12013854871) (lf 1116987273641410604) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 1117019159479009382) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 5682272789415183171592) (lf 3309863) (lf 3309863))) (node (node (lf 51129237069837) (lf 109956263641112) (lf 7969885246033140170794) (lf 51129237069837)) (node (lf 15235342531) (lf 954873077803057210) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 1103486372243030036) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 882780300735184904) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597575) (lf 85771235721244) (lf 6124994653782087483412) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1026906483658948636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601153092) (lf 109958276939848) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023543) (lf 1130507971215212582) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 7114014727) (lf 7305703369191469744150) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 1117002666804314152) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 119860995244116) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 1130534361105285182) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 17046757502) (lf 6494019616045590200356) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 9150485875051465343020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 1103478674856214536) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 6125039683181291503624) (lf 3244337) (lf 3244337))) (node (node (lf 6936696433977169445004) (lf 116555346771992) (lf 8781541988576371720240) (lf 6936696433977169445004)) (node (lf 125908377215173) (lf 14227767354) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1130500273559961622) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 6272559594774731063308) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 9328607272) (lf 6493974571253223391252) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 981870487788011548) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 981894677043822664) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 138001058709546) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647199) (lf 1144019866924613639) (lf 8781623039076013375510) (lf 647199)) (node (lf 91880723694654925561987088) (lf 119852807929896) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354006204616) (lf 15435874390) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 138002266128458) (lf 3260685) (lf 3260685))) (node (node (lf 10256777031044682629126) (lf 1026906483658555416) (lf 7969885242734605287460) (lf 10256777031044682629126)) (node (lf 17114341567) (lf 1035922479141011500) (lf 17114341567) (lf 17114341567)) (node (lf 13134568224772871192612) (lf 1103463281961631756) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244351) (lf 738665112659066888) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 17046683672) (lf 108864000032838) (lf 1318945)) (node (lf 127007486189767) (lf 15435874362) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1130507970409906202) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 7969669056758351577100) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 94561892663303) (lf 7969759133148945661972) (lf 581639)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 9372062992111659581512) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 1130512369932877872) (lf 893021) (lf 893021))) (node (node (lf 3288473613) (lf 1117009265149542484) (lf 972862188887408666) (lf 3288473613)) (node (lf 1466531) (lf 1035953265466703912) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 9371981937213971415130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 6124949611188743929864) (lf 3408153) (lf 3408153))) (node (node (lf 50031738740763) (lf 11543085080) (lf 8781541983078813581350) (lf 50031738740763)) (node (lf 869299194305118384) (lf 1035922479409578028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798918) (lf 1130525561656688652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424585) (lf 7305676339897124077576) (lf 3424585) (lf 3424585))) (node (node (lf 2886000675) (lf 85769020833820) (lf 8781541996272953114686) (lf 2886000675)) (node (lf 57730333745161) (lf 900825485704495168) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958065) (lf 1103486373048336416) (lf 1958065) (lf 1958065)) (node (lf 3375485) (lf 720652913172807692) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 196619) (lf 7453367388276404027404) (lf 286739)) (node (lf 94569074278532) (lf 105563585773596) (lf 972888577166475338) (lf 94569074278532)) (node (lf 58829979607107) (lf 136352327729216) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1130512369127571492) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 116557561364538) (lf 6493992586751244533782) (lf 221195)) (node (lf 8707709974640019669132) (lf 981890277923356712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 125351439925324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544365527102) (lf 134706147819630) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 15301927012) (lf 8781541979780278698016) (lf 10134659219)) (node (lf 855785096216887446) (lf 8486367059599694495788) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825364418591) (lf 1130480481410842632) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522857) (lf 828744803935240200) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397525) (lf 1035937872303685656) (lf 8191327239711350259754) (lf 88521223397525)) (node (lf 46734143692867) (lf 1026930672914726970) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273269289) (lf 1103500665894404116) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 7969903241739952013320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 10469212171) (lf 675621314945531924) (lf 1335443)) (node (lf 26940786663461) (lf 116558702215196) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 8043735289215570313288) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 1130512369261789222) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 136348770959418) (lf 972878684648833046) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 119852807847976) (lf 16040468655) (lf 16040468655)) (node (lf 48934106505241) (lf 126458065109076) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 1103503967650562116) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 1144039658134208523) (lf 7969759141945038684196) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 11543347244) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1103486371437723656) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 7231844327605877866504) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 125351037157400) (lf 972874283515314224) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 1144030862041055290) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288167125515646877738) (lf 1130512368188047382) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 7231790286609372577804) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221568645) (lf 119856096297000) (lf 7453205263087864905748) (lf 13221568645)) (node (lf 58827831877675) (lf 126454307012636) (lf 58827831877675) (lf 58827831877675)) (node (lf 13826064528) (lf 13422641224) (lf 13826064528) (lf 13826064528)) (node (lf 136905708437688) (lf 1103490771766001706) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 7231844337501482516506) (lf 1187975)) (node (lf 106114751783085) (lf 136347495612456) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133398212635) (lf 1117018059967332438) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 134704670769240) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 94560953106456) (lf 8191327236412815376420) (lf 48929945346069)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1130491476795719692) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375425) (lf 828753600028393480) (lf 3375425) (lf 3375425))) (node (node (lf 10625473221738958618640) (lf 126450951569432) (lf 111063023288394) (lf 10625473221738958618640)) (node (lf 1035941177416278150) (lf 125351439925306) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324271) (lf 1130525562596212762) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473779) (lf 7231817308207136849932) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 900814492802809900) (lf 972878684514615316) (lf 1630343)) (node (lf 59926403964965) (lf 1026915279751708712) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 1035944469373550668) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056381) (lf 1103503966308384816) (lf 2056381) (lf 2056381))) (node (node (lf 9731940489) (lf 704523) (lf 6494001599448057430048) (lf 9731940489)) (node (lf 169328146415636) (lf 1144040757645852712) (lf 169328146415636) (lf 169328146415636)) (node (lf 9224371956382669815962) (lf 15301689444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 7305541231908302716936) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 5100748824) (lf 8781623047872106397734) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 9372062976718496792620) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 1130485979774369812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 7969786148149640167432) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 891820485338775620) (lf 11476967587)) (node (lf 13490512069) (lf 981890277923455040) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 1103492970118201376) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 7969732107153134878732) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 7113736199) (lf 7969903243938975268876) (lf 1106053)) (node (lf 1026915284114751620) (lf 900805692481929244) (lf 999917871512141912) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1144019866924957760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 1130525563267301412) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 475143) (lf 738672809240461334) (lf 1269899)) (node (lf 3288719399) (lf 1116998268757737512) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 136347495776332) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148555360443678910) (lf 1130512370872401982) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10403111059) (lf 15436177510) (lf 8781623044573571514400) (lf 10403111059)) (node (lf 1107989974287171734) (lf 900814488574951468) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699612367) (lf 1130488177992351752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 7969669054559328321544) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 622616) (lf 891813893100847152) (lf 103914386186389)) (node (lf 55531042054213) (lf 1144024264971190330) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500509225) (lf 137998642249748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244383) (lf 972852293282758664) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1089541) (lf 85771235967004) (lf 7231817312605183361044) (lf 1089541)) (node (lf 57727649128487) (lf 9150539909450900865052) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695947) (lf 954873079279550536) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 900825487650652224) (lf 7969885235038023893014) (lf 774704907278172292)) (node (lf 12819226791) (lf 7114162216) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 8486529211176512684116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 1103492972668338246) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 1144040757645852683) (lf 7305703376888051138596) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1116987273641558060) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130512367248523272) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 720650714149552136) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 14630469656) (lf 972881985465417790) (lf 4228128799)) (node (lf 1026937276696404100) (lf 136347495612474) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742797) (lf 1130534358420930582) (lf 7315742797) (lf 7315742797)) (node (lf 3391851) (lf 8191020978444014092300) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 125353654517800) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1026906484061798428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 1026930673317609544) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 134701583761450) (lf 1040507) (lf 1040507))) (node (node (lf 1695883) (lf 126453166161996) (lf 6493992588950267789338) (lf 1695883)) (node (lf 12953460909) (lf 119853881704488) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 126458467762266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 1130534363252768862) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 125351036780568) (lf 1071946878650482724) (lf 18143619751945)) (node (lf 175926222913568) (lf 126455380754476) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820014244) (lf 1103478675124649996) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 7453232278088559411208) (lf 3547567) (lf 3547567))) (node (node (lf 105563922071696) (lf 774704900767809564) (lf 1071975470918910040) (lf 105563922071696)) (node (lf 57729259987013) (lf 1144040757645852730) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 1130493677161185312) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 8191048000041778364428) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 11543863340) (lf 882786897804951572) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 1144008871808172072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544182333624451366932) (lf 136347495612492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 138000521297968) (lf 1941725) (lf 1941725))) (node (node (lf 10805715081) (lf 14630838362) (lf 7305676353091263610912) (lf 10805715081)) (node (lf 12416606359) (lf 864785690750566444) (lf 12416606359) (lf 12416606359)) (node (lf 6241869853) (lf 136354877866086) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 5903624711100845686792) (lf 3490077) (lf 3490077))) (node (node (lf 981870491076804746) (lf 126450682773528) (lf 7969786166841337839658) (lf 981870491076804746)) (node (lf 5570650179) (lf 981890277923356730) (lf 5570650179) (lf 5570650179)) (node (lf 135805189808295) (lf 1103472078591655956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440973) (lf 972878683709308936) (lf 3440973) (lf 3440973))) (node (node (lf 12013854883) (lf 774704904928591900) (lf 1071964470836527172) (lf 12013854883)) (node (lf 13490512009) (lf 1116998268757835840) (lf 13490512009) (lf 13490512009)) (node (lf 1007667) (lf 134700912672800) (lf 1007667) (lf 1007667)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 774704907143184412) (lf 8191327223218675843084) (lf 1597573)) (node (lf 56628003282983) (lf 8486403079600620503068) (lf 56628003282983) (lf 56628003282983)) (node (lf 119860392116362) (lf 981894675969966152) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224480056518695862450) (lf 1130496976098770982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42333143965709) (lf 125351036928007) (lf 6494019608349008805910) (lf 42333143965709)) (node (lf 4228243499) (lf 13422362664) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 1026937269984608340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 1103503967247908926) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 16643981319) (lf 828753601907441700) (lf 14161240211)) (node (lf 34638576115739) (lf 109962706092076) (lf 34638576115739) (lf 34638576115739)) (node (lf 17047478478) (lf 1130493675550572552) (lf 17047478478) (lf 17047478478)) (node (lf 3457325) (lf 6051225685288554807304) (lf 3457325) (lf 3457325))) (node (node (lf 88521223348365) (lf 139646433067032) (lf 7305766433879904206896) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 622650) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 1130493676490096662) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375461) (lf 5682263784414951669772) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 94560953106443) (lf 693635713455046676) (lf 4630585349)) (node (lf 57727112224777) (lf 85769021210652) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 1026930672914841672) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 1130534359494672422) (lf 2023655) (lf 2023655))) (node (node (lf 253963) (lf 12885426187) (lf 8191264178321450680342) (lf 253963)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (node (lf 14564360392) (lf 14630469718) (lf 14564360392) (lf 14564360392)) (node (lf 3326217) (lf 134703462809670) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747780) (lf 774704900767711256) (lf 8781442902787499622436) (lf 116558702747780)) (node (lf 11732417495893935505438) (lf 8486457131592242069548) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 59930162274341) (lf 1130525561388253192) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473723) (lf 7010501413119470108680) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 15301640216) (lf 972885284000301124) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 119853881704506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 1130496975293464602) (lf 7315497005) (lf 7315497005)) (node (lf 3162479) (lf 6272568601973985820684) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1105927) (lf 9329000488) (lf 6494001592850987663380) (lf 1105927)) (node (lf 783720904639398026) (lf 9372062967922403770396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 1103486374122078256) (lf 2089211) (lf 2089211))) (node (node (lf 927837190414745734) (lf 14228185172) (lf 891813891624452122) (lf 927837190414745734)) (node (lf 1466419) (lf 15435874344) (lf 1466419) (lf 1466419)) (node (lf 122610379350227) (lf 8486529214475047567450) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227927) (lf 5534653800828964536328) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 864785690750451736) (lf 891813892429758502) (lf 10330573015638421438472)) (node (lf 106115557171377) (lf 8486529189186280128556) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 8781397851398063046664) (lf 3227975) (lf 3227975))) (node (node (lf 12886220944) (lf 85767678656540) (lf 7305793463174249873470) (lf 12886220944)) (node (lf 57729259986953) (lf 900825483691229248) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 1130500274231050272) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 7231844329804901122060) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869320014209030) (lf 94567328989228) (lf 972858890352525332) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 119852807700520) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 1035947767908483148) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 134703731900490) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 1035947770391609434) (lf 909828290536620064) (lf 1319057)) (node (lf 16577405095) (lf 11543199788) (lf 16577405095) (lf 16577405095)) (node (lf 14832853205) (lf 139654620758136) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 12885426200) (lf 999900283755282474) (lf 1286173)) (node (lf 14161584323) (lf 105560230330426) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 1103478675661520916) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 7305766411889671651336) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 85767007715356) (lf 8781560015069509140550) (lf 1351717)) (node (lf 119310502109321) (lf 105560230510656) (lf 119310502109321) (lf 119310502109321)) (node (lf 13651140118577370775602) (lf 1130496975964553252) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3539327) (lf 7453277316283856453644) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p35390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0c9605329a642014c98e8080a64f0b1c93a8220a64b1f8c37f46a9838e4c8410c82811cf209f472d8053263a19bc32f834d06da1aa49278d44a5e70ab432f92f306994c8e3f286eca643086498f82ad0cbe0d3410c92f3263f19bc335828d052202641599318a63b0864337866b0cbe0334068834d05aa03d4146931b85224c660f78264a62f1104290475b8fc61d6a98ac7e50d994c4e32f82ad06ba0d3210cc2191d214c46337866d012a025c0d68837049e2082987c65f069a037c1a78429039a032c97086f8a61b1984985c09702f14b7e96f8183012a35aa97fc6170c1601ac036831484331a8472d865f043200840118069019e03649648d45069a4c046e983591bf24b7c3548e788433197c97f9301043239e4984c35906994c1e34e86b500f14c0632f835b069908663508e5b043209a470e826b1ad6025414a92ff0cc237e497893071a8a1aa40bf817905f60be46e98db71c7e04240f393008d530a5432f834d05f60be41a78db71c7e0544354530780a64c1607780808d5308d407692f1039a1bf4354872905994bfe06880d50d42396c10c82ad1cf209a470e826b1ad6014c05782b71c7e079c14982fb25fe36da981c06504421bfc34e86b501d64bc49808151000601e297fc053041e00bc9648dd30376042497f819f1bf24c040408d44a60301940a8823502860884382c6e10f861c1297fcdd3021206ec032866f0cda36640d592511a8a053401d823501d64bf60a1807925f71b6c326c7e30d69086697d8e9106b239e410c864d0422387411782f91c7d4bee32f834d0432193415b82ad1c7e39e411782111c394bde6fc835b1d214bce1ac8e908d430264350525d8136497241ec6ab0e0d08665398a6110821a8472d825104a619345aa85b50a4e20ec41e883f0cc229ac32f8a7704320cd4979834d01a20adc1568e3f1cf2088438186a50d9e4bdc06580e701d635ac6a292f98092020297bc65525b6103434785ab25eb1fe43dbc7eb0f6d4bce748834f14e6298442086a11cb6094441d883f0cc229ac10c835b06b237e473c80ed25ca10a4206841d1d954ba638380cb0d561b4a973c66125cd1a86159826084331a846e981bb25810846108801d04311a869788df9017e02e43268b550cc2025c0bc817d031e05fc0c8801b005e36646b58041014a1b0c350872525d2084c1038e1ca5d34bc46fc80c50172197c974834d069e0d741638e78a5e319840d981b51ba636dc977c09725cd030e06280c325db079c11052e98cc2197c06a80dd25d24bae2908ed6a5834b046db52e98cc2070c0df8db71ba64b9e08b817ca5cb0b1c971c0cb0e464b863f186caa5bf05fc0c081831b3235ac96ec051015d4b6e3308431085a4b66761927b1d954b3653b8a6b0a1229a2961c069010d4906245813a9da30db41a64b478cd6184c301804d009e1552592d2250c891936326866b0cc2184c30185510a9e2d1c1fd9249163a2c94765840b162d2d1e02d92411db6184c30583df1d86491c961857a8c9b19ac309860b0c063b445a392cd0aa2153c3268edb00b62c9c1f39241a482351296bc06f06f60f3296ac01f25a700cc10752d1809e4902967c7f50d661f9e3f38668a59b19ac33086130c16180c2a7864d07462dac5a98881166e107c2058eca968f4b045a352cb81ee0202964c661258f025c0be4b47a5863b44309860b1b6e3b6c2bd86610cbe2d1c24c849b1dae3b0c962c4450a412d1e5a3858d14d1489e3149226a5870be474852c185f63a4295fc65f257b0aec1a652bb8bae1a5a94ed29d0e7107de0fb81f90c3d4ae631084bb0c991ac635887dea56f05940c552b58c524a8294cd2990e714ace17692b18fae4abe3f5872e8d5f1f64357875306a54ab615f8352a55703fc0ee52a98c72188418d864ea54f18cc1dd849e8ca318e4310831b0ca14a969308034a5471acc3a752a18cae1a32398c73106aa1abc3a9529f8fea4a763fb872ca4c70bb433492630e611df63ed877ca537197c31a86968f271cd40af86e98d621ba23a0c7930f3a1d023c5c7f70f154a663fb87d4a52f19e41b552958c4219323c2c7f70f094a4e946861e8deb1bd4948c7db0e614a3e16d82d301bd4a3601780310a694a2e0fe82b504bd4a26197867c84bb0acc12e52878c46153c33b848ca50b129c941c45308e54a0600d8031076149fe034927d81f2020293dc09b087e0e0c2105279821e04d293bc2c924eb1bfc3f18722a4e7034c28c5271865a19f2937c0d303b149b603783c8a4d71d84934c7c30dc1499e06b80db0069499633487a324c71f6c3f6526183e207cc30f525f80de10fc1e4525d8882108292dc6350a35496603480ff0802020a92bc44901bd495621d85188ca718dc329525381ee0762928c0f7249f01a4040524d80d203e4042524b9a72134469f524981360df420c5247887201bc1f7837b0795491621d851ca48701a421c83f70795490603480fb07fa020a20cc437083148fe21c83f7079148f633483530fd21fac3a8523b89ea196c20585b72473135491bc6690f1648d63fb87e6a4670ad413052318c8e150c917c7d70f431fac3d0522d8cb613d42df922b84e619a438f87c90fdd137632d850b09ba10bc34452298cb613d420584daa44f191c34592258faa488e3fb87f4a44318b42588648a43f11842318034a43b192490dc5f105d5) (ReplayFast.packedGroup 6 0x10a42f0855924ee4dfa998c031005200bc9f982bb26024eec06182970436019435086610cbe0d341a7820f27c229ac539883f25ca10a420685e1084215649ca8e5281874fcc15d9301052e1a84337866d0cc2197c05c93f7069a0bec1a793b3012e4b240bc802f0046006c08881b1041e4c149f0933101854fee6f881b51b614f2617093c8a7f308d411b8d42a7674ecc6cd81b31b394fde6ed81b3036a36fc9738da2a7eb160c93d9394a7e70afc9d853df828604240828d708e231f8c3884d51a7be35446aa53f18cc2394c93d8e50a7df019414d93548d4b1a9438192eca7db0264159826503c24cb29f5c1e70aca089a9aac0cb26aa4bb29f4c7d30e054f9e6d18d7d1a4a4f960a68142a7c703ac0738d0e8d5315ec35453e1845e08d468f53df84e209ac6ff53dd8cde19b400d8049009a012c964931f1a9e06b46eb8d751b720614138822f13ad4f4637d93cd8fa61ae29e0c6611a7249ec69b53af80ca08d49d7537785f63b449bb93cd0cc2197c6d093c103864f429bbc08b011e02446de93771c3d4f3607080eb1a4201a49e653c19da23684031821927aa0a6c06586cf0d4a1b7c3af93c11bb24c041ad93db81a2077a9e0c06327aa4f040a8814b02a634846bd8e3500d2012c04383f907fe493c7178e2b01a638ec1b893cb0aba0f129e0d3c127b3018c0a153d782a207329eac661085e10cc9e9ce3124f638ba9e8d2451c6d4f3e03180cb26ae051a9e6c0eb01ce348497c8d52a783040c08493c0a797198432f849d0a4238da9e4c2eb253a0c9a9e3c7f70e714f1607f81dea78703ac07393451a1d4f069648dbca77f19849dec09b08394eee07680eb1a354ee617593b7a562191a9dac09501654ece0da81bb1b714d8e389936305914ec633585e89aa309a46a853af807601e29d6c6170c164c0418a53ab9c62159475c53a98fca1b0a971d2e305914e9e3308dbd1b9a159493d8dcaa46b17fc33492350f954b3e967868c8d671acc3fa92a0a74b03d4057c053015d4e76049939d00ca4e5c72a93a3837e4e869d080caa73b01ac07080eb01ce34949ce8d54a7431b3c352870304494e7e3f28712a73b01249cdc3f701054d569aa8702a73301949bf5397888a4de29cace311a724dfc0759276a72706cc0c193918196029c9c7c6cb0fc61b029bec66f0cda012402581aea68b10dc9be46ad885e10cc75c46ab8eca032c35686d48d3b1bfc383869d0d561ad43b19344a71b1b3c065538b81961b2c367869d0d4a1ad43af9345a68a01f29c4c7d30ebd4e1e383879b0ec54e1603280671c5d4e0e0f08264a7030bec744537f83ce088a9bec0950cc210729bdc375093a0f129bcc6610cbe14829bbd2c905664dd60178264a6e70acc1325371a606377a9b7c661085e10cc9b6ce6b24f6399a973c09725cd4c8693d8ebc9da34c8498f86a105f23b447235367820604249648dbe9da30be415b866f0cbe4d9c768536b9b9649ec6e653679cba086499082f9263e0adc32f834d06124d9c6ae536980f2000c0a153679b5609ac150809100da4d9c0dd806301ce09ac1a782a101224da407f80df08524d3a9b4c09b10fe169c7405367869e01b46e292c9261a006c017817f03aa02041078e0701ce010c99a9365814a0b1c36193638fca1c9272ec2f91cb94d860258080a6bf026c21b80dea6430be4990535da6a2032a9adc7d30dbd4d660368080a6af1b7c9aac7d30d9d4d46368926902854cde9a88d2ca6430adc990933703da025403680df045a4d4e309860b087215e29a8c2411d194d3e06586d3269b0b2c9a5c6ab0e554d269a38dcf0386366a9a3c1bb037e36ca9a2c007077d4d0604780911b7d4cde15b8095265e01b410c866f0cd6197c144834d069e0be4184932106da037c98193372682391c6d58e5d1b8a0a840dd808f0852025403192e501d64cfc69653439b7e06ec6d153419cba4d0470352dd812a067c96e534184d2391a99cc7e30db54cde17c933900924cda99fc04901654b8603c80cb25c21ad299ec49d028d4cee3e186f0a6730adc03682f92642020499bce07266b397411d8d2ca64319bc32f80f11da14bce32f824f1516172454246a98cbe29cc53b85c914e10866337866b04324c8404a86a91d220adc9798289265f07d4132531d87de0eca978c20719893a463548e1d26424c7471f8e9104624cba748c6a91c3a38fc0f180650432099c337866b0cbe3a4405c80c525e237e49898e7905120acc1a69333869e4c9a998d275058d3a463548e1d1c7e078c0329321012a4c7410c865f1d2239e4156827b1cb6024414e9331069a0d6411087030fa64bfc36780df0852032a998d3211d2239e49898df9263a03a4997cd450092493a748c6a91c3a38fc0f19321012a0864337866b057e0a241598265005e4b246e9808f265e4cb40768df926023a42997c2b3264202541328025263a10a406f532d852e0194995c0cb26531b3c352870304411aa699086a902fe014c98e92f7812a02c2326c64d0dfd4b060dd81428d534c8410c82811cf24b046a280eb00c21aa46fc827d1cb60a5498e865f25ee0d340eb82b7033e38fc6cc823525da00ec37f869d0d6a01e4748814d05f636da97bc6a925ed4c0e0c8930ca5831aa46fc932100a64942354c6a901b24b049948d44a5831aa415b8e3f264208641408e79046a09f472d81e7052a)) (q (ReplayFast.packedGroup 6 0x206c6d3836b04760cd49e4481b810e4b9c6ce80970cc205e40bf834f15c2185c3058359283e0c646d68d9f055606dc19d820104064cbc0e68da3285e1bf239cc7c30e2d180e346808725ce025c337866d0cc20db441d8179283e06c404e860314d235bc0ab8d9c8c07185c305808725ce0c4c5708603066a195432f89d512f20b8419387390fee1f5440d864f13a5206ea12823f1c0d1a360438ae10166206c4c1868d06a608ec4e7468d92f2197c4ea86550ea21d543f587570e761ffc19385f128321a32059d2e7012e19846b8815702a202cc6b74d71a5ce025c3308d9d029a35d4059c11102f9021e570866f01663704a138db9010e345c11a8dc51b7a0be417e8dc706d6366c0a8881a810f021c9968d70a84f021c6b894271a2e01a402592caa84f02cc6e0942715c150f6a12943585c24aca059c0871ae202cca0dc069009649f2059cd172836502ca0d80871ae22b8430b860b0cbe02cc6cd831306320c6c1b28db902a227544bc89d305c20bb439b87570fc2509411f8dbb00ae07b416b820e8167506c0438d71021e2b84337866d0c2e182ca1e83111b7a0d941188dbb00ae04d40d6809501e602caa0dcae1286a506ca1ec2fd1b8950d6a1c94351b3605446dc943b81fa077aa1cc65f286f0ab41a654359b8e206e32f881a879301bc21c837b079150ce38c879b0d9150c6079828105b950be3e1871704ad02be04a80f3050202ba4d3d3131b81205e3ec8752810f205c6e2831d134e021c68b49a7934e205c57089cf029a366c17e941b9b7a08e46e849cf8caa197c4ea897913060cdc9e449a7902e2b8432f8dc5063a021c68b82311b7a0be417e8dc71b36053440dc9d512f20cdc4c14087824619b4301861500d2206c4a5848f092612ec0278086903701a4337866d035e4df49824817939e345c6e2812315c2205c092881b1b76081c4d38dc127bf08f46e849a780d219bc336836501f206ac0408b4714ad206e4e78d171b8a048ca0d89a6902f273c68b865512f2205c6de881b1b764f2419a89a6903701a45708207045e272c6e08b4724f9205e40c89791036205c32f89d5139e345c6e2812315c20bf417c8d9b1b8e07049ef833b0dc21f0c38b89a71b76080410182571b7e28d60fa82b104c9269e33789a724a249fc1b549cf9b8a0c6c0918ae10cbe28d44ea89791032274ca1787eb0fae50942c68241047e08e44e78dc11b7636f411482d7134e083aa17c2e100c22b8432a872f0e760bac193832b0402080c118833b067a095c6de871505fa1f4c6cd86df27bd28d60a681571b3636e417e83651b7a08d46e049a7824619bc33686030c2a016c0298493035e252e4a58125025628d24a5c9a7025a252a059c281016550b6323942b8cd21f5c3f587e88e1b1f24386417b803601240d8817aa8531f0c368542784823742358c6b10f0150963148646a8474c4c9649303005e006c98f820ea83f025c330817d02f219bc336802f00360444a0f820ea8431264664541f850206c29bbd3771c4550763fc87eb0f19506e6b8835b1b72052c17d8d9aa833198432f89d5137614244d854178b8e17a23ecc7db0fb1505636980ca9b5b371c9738daca8274c4c98f54119b56503e9738dc48ef71fac3bd540d85c20bb2a05c3591b894a8e1a992a30e71502612d86a50e29501e17082eaa80b3a6c2178ea6a807025c1319401805e4b229ffc3e5007e01f29fec24906ca4c0c6a88d5904da380a0cac0970cc204440ca817aa5bb03c496e4a6982a205346ba93031a911aa63fb87f52569030e15f86130c1629a410c8ed101861aa29eecdbf0b4e3732061c2bf14d23b440618e25045e08d47038d2d27a701349fc524ba496345a286c1670a1a373a534c2bb0cbe0d3406192ff14d210f42f04a698cde0afc1b6933d14d24cdc2ec80f701be4d9e00c93f8a67b198432f924494d31984535865f14ee29a42848e88a66310f406f49d7852a0a5c70f494f88921472347c0631caa39449b381c32679030e15f80c326ee1a3c4a789d705f24cb469082411c754cb602593f89bb310c421693d293af0aec17d930105f219bc33681ab1b4237646de8d7b0296060449f494fa59200bc00d82f927f23484107883f847637f2347c2bf01864ddc15d9301129e1a3c41f92c925ce006c17c93f91b4237640a88d20907f19845358a61260219bc33681ab13ae059441f468f81860afc9bb866114d6298415d93010cde19b441d868f00a220fc0d6816513ad20fe17c8dbc90770444964468f857e030c9bb82bb26024fe49dd8123107620fc3308a6b14c2197c53b85c7066a195417082ed0e6e1cb43ab87f70ffe1ce41928327052a059c971850b0d1d25964b2932d1a9206046a5532d8312060c6b849659aea36e40c28d4e81874cc406193f305764c0435082bf0cde19b4301861527f2006c024804b009a013c9ee92c905f606b424980ed12ca4ff49a0822f26594ff66bc814b1b3d4cb6350932d13ae299c0938d7c92cb253c1178964a7f301a407d808092cb25743308965009a4df46dd8165127d4cc606193f305764c04350866f0cda4eec998801b25924d0417d93fd265a08d49f08d1b1a26014c02b81ad1a1e34440c4814b127d4cc617d86a126624b249a093f305764c049dd80c327fa4fe499653fd9a4a376c6d1823502a2253a996c2bb052e019432f81e7265a) (q (ReplayFast.packedGroup 6 0x9940128168a91302546b2828d04d621a2a3dce6b1ca60cd4337866b01fe03d46f8836b1aca0a349c0c26b28f505a6337866b0132098413280df03de52f2010c16502d24e04a44802101b20aeca5f8ea0804336cc32f80211d420d341a794811bea4c047444021864252fc72a802500420992a4dc02701bd522633094b3291213449c0816902ca197ca518e9b05760d341a794811be24c04740548989a21984190949b004a008401380d901b60994a44538180d652e4a5f93811d4152fe337866b0642395404c82b504c209940f7843d297d52e6268806b29361984a598e9b05f63a02a4dc4d10cde19ac19094b92936026415a826104ca07bca5d8eb9087252fe06f85e7297b03d414854bb81320ad413280330cc2110c21054b98642134433083b9087a52dc9de8e52a96f10f4309860b0cbe026451a82b5296b15fc2f054b38136110c20e54b18d9e4f3403e54afa88e179c73354ad9dae12746db54ab9caa355426893451ca52ec624e8bb0a953179c72154a59b6e529475354a79b5e394474b94a582120c840b84407880e2e72a22c68728894b7e6fc8ea725be0c841338171001e095236ac6870a21104e36a80ca84b313dc19086550cbe169c269840f03d32f6c12c825b08261a0c0f454a39b6613446d854a19dae134496c549fa7e210bc72d5499a87e526296cc66125b152763308e971d4249ec2688e9aa9374fc42688e54a93339241508ea6a92f1a1c1a15495891612faa49c14d028951aea358e54a7fb018406586d10f861d2436787d30ebe1b343f2871307b20dc41df8559045a078412a93fd067d52466d98d931ace04240c2816aa91f02eca46d3dd1ba5522e2d384169497198432f868709a2292aa1fc29f287d52262108e5283d70be474441e983d607a42df9234a88f197ca23440f853e0c84008801302e2103c12d548784820f7c9c5c061271552161348b08a90749ec762548182a229a2a3fc1510e751ab63568ec308563b2aa3ec6cb019551ee1a8832115ed51e6a2582991c9151de06592e30d961f8c391942f1c9209a47045475a68236fc0f39464a6d71984216843126d551ce1908bb8a8e3198421684311d3651be93d8e96a8db51b415282a71c4d51b671f82a31d4d4c869908ec4a8bf1ad4a2f546b8d0e134428854698cc2197c7248e530d0e134467354678b4e2efaa32d2e90445518e2d38e48a4eb49d4166546185ae1a82a2fc3cb07a601f23e6c7eb0f9a17fa5bac50916e9517611a945b847239da37dc05702691ae635c87d30df6074aa2cc061046200f403c545785ae0daaa2ac321067d514e9e68726a8a3198428d544f82a203a411a829725f9513672d887d1c3923be048809327e21274477544b853e0a547305449893a2ecaa23c5750bc151162d38ec4a88700e401d8d53032a35eaa20c061007e0f9403d4dd98cc23762a1fc2a71cb550be1a882cca5fb01849b4879b0e0e0884007800525f94da603086bd0dc64da296dc43525b5509e3e18748a83308e4752541381961b2c3f1872305994ff61a7826705b94c5600a80cb262a1a7a6d5c6d304aa1c663cd87189b0b055c0a88d8526a636aa9c7ce031c864c6604c931890fb07bc43e4dff837a023c6ff535380d6043c0a4533583de0a32997c2a91c3d4cb603581488ecb1d343b252a3812a09ec1304dff867e05ac3a58dd78f361bca6cfd4251af34ac4a034d75a71e032a6b8c05304fa35be0f7820e9abb1b3406549d386ca0c724e7ce43064239824dcc09914690d5e40b8356815f05fc0c180af1ab921f604c827904c5206e9e881cc903305944dc478d80c2038c3c647f5829a36123c6c0a500f64f34362473b8212050a397c32104a91b6e07e92c9004600bc97380970c2e182c98986db0631080604882548177021c100940101764b9c04b866f0c2e182c33592c92606008ca098319146a0a3407e86db85561a8e06f822d0c0717649a94179812e19bc336866105560b74079817906774b2408881b084030cec1008e07010e4b9c100833b1b3e02ec04b866102f2063c6bc814d010e500c6ff896b27fa273a19dc0870676500410744dd85820d5a19dc0970cc2006c0be4201810e025c570865f03fe080405d92c9260600bc346820316d9080610080ba84df0cdc1a9420195c2080c043809703fe4c0c964802f0d1a1984570823f04de50943ea87f70fea1f5c3f5878d0e7618a401e80610caa2d4443e8b0504020b84193832b067a0cec12b84dd00e625aa137cae103fe021c973809700e2195432f80bb25924c0c017860304061a345b68b0516d609bc18d8b108d1b19bc3358291051e0aa413246038c2e182c1899313266909be19b826e89bb1c5438987d30fca1a8c36680cb09ba116c22e801484df0b849e4832704764a8a05dc68d0c060c6c1a7806100e2021c973809715c2198430b860b0caa197c0bc92c902fe040c08880b313aa25e440c89bb13a60b8440d8a691aea1b6c0a186e104de1f0c05d93bb0e2e377c1ac941f0632375c155820104064cbc12b8dda8db7070c0e092b5064e1fe436bc7eb0e7509be01d82e100c21b6c37087e30f861ad436b871700f604bc2cb84f3284a1f5c3f587e90e5e1cec33482eb064e0cac13782010676095a534c06101d206d40e6814326b61bea40dc68d0c06021c059881912f2197c4ea92e715c219bc32a8d9d01d2) (ReplayFast.packedGroup 6 0x168c2d4868509fa04340859234a9b71d74a6cc7e50edd535e04c82a901bd5356330865f1d7a3b0c3438bc312120c8472894d185525342a69c06101961b2c3f186b500fa0014a3254d181320984a67c2d901bd533601086610cbe3af47178ec30d0e2f0c1908e5110fa383c1188adaa997387c2868d52a99338fc2b08edaa98f357c2868e48a93700c420f414581964d5c0a240218042198432f949b0a415316309860b0cbe0a4ca5a54c382c206cc9d983091bd1530615693aaa97f1984a59c09b084152a697f80dea93710ec010549785360a94711545d80da0aac06f544d9cb614346b54e358c26182c32f8e3483d31bb4389876f03d14fbe15c9446a48301842ac945d28c907a6190829f037a023c32a865f09a6133c20785a703d138d615794b4883b026c3308441083938ae04c86cd0fca1a7c36587e30d6a023c0308265003a00bc0f081ef1bfa00f411d801500fa041c1ee83d91af638d49208e2aa54701842b2823128c93aae36787d30e06396c04c8a351c7e0cd4a368061289a08c40f1822092f70ee421594b71ca522c614c82a31c4522a615a816883d7198432f894e80434efc01041639dae07ac1508433011e01840f3897b0aca519411a8e70804300844588ed70c26182c762816301c203a407580e31bea39c46b39313012a3a842868e550b4e0c844548eab0556037c21c8ebd0af23b542ae8bd29d573b5c71b8eab0abe3b52755c6130c1615ec5e94e179c6e3b5c309860b1d7a160c579c56517a5143615492a282c700844588ed71d8a10bc0b18ea104b239542d3850d03d707ac71b450d804222c476b82591caa023c0b0865f12f639c411a8af327de1434543497b8cbe0ab4755834c84b3023c030865f013228d415986a11c6e09941a68267054a07840f7834f1c2e08c411087070dfe1e6c3f186d30e46032c16381b31ce24c4c6fa4163804222c476b842f011e01840de82a701961b343f286ed0e261dbc0b189b91caa169c190825904b6003c0b54163804222c476b842f011e06f403082a701961b343f287131c6e058c72a85a70642079c12d4163916238dc0108ed7085e023c0de8061054e032c0b18e71046a0264153840981961b3c3e9870325c6099c13181e10441058e04c86cd0fca1a7c36587e30d8222c4047806105524a8c13082651ace099c0f0803912f602942048163002951ee2ae8e3aa813026c21b841ca6ef4ddc71248b191624efe21b93bea757198404d84370202526c2104ea784323a9a763c6df0d1e368c17d8e469d6314dc109497b807202a2458c4d100424b6c0df808f1d9622c47588e5312f63a6c15b82ad1d0252ca4bdc4d11d62394c458829300423b2c96d81bf011e0184190868712f60aac73580eb1d8e032a4bdc02109a23b2c3438eb11ca60c84458829325b606fc04780611c62079c9d580cb00c2197c1a187470fa625ec381807304414eae3438321037e3b1e36887c30e920d0a758c02125b6023c0df88b10526018426882a91cd603ac06a8a351c623b2c1598e9b0d0e2f5c2af8ec697af032c369879b0f8a1752458c02109a23b2c96d81bf011e01847588e5305422f5c4588e9b1d02032c36786d10fa61f0c36f87030e924eaca044e8181d203aca548df09163394c32f83210d0e22d445880df020251ea5ebc02109a23b2c7588e5305424b6c0df808f00c23a0406580e901d637c473593131d360c8434384391d72197c3018ec70aba2f5a740c02109a23b2c7588e53054206fc030865f0d9e1f4c36f8703268e3a6c1a68e811c624eaea4b8ed0a68f1b443e18749268e3b2a994cecb0c26182c32f93aa9d6300842688ecb25b606fc04794bf1d624ca2a5fc0eb01c639ac9518d64a96738c473594a3846a4fba9d5c58327562f5aa4bc3092626528ca3f8df0a8bf197c5e654098542197c71893471d363a041a65347854206fc1909496a653018404c8a3504ca38c4012803303c207bc1528e13019608c401e86cb28ca1f8c2ac945f27553a0603092ed046a3a041ac8e6a9d63035c01084d11d964b6c0df808f00c228d41328e3103c207bc1528e13019608c499440218cc252cc010472b88864efa010c72b0042023c0308ec5268e0a4c15782b905760ad47388e371d42395407581e7046a06f4a5f8ebd1d621034a044eb180c2032ca3286cb0ab21f8c92386b51d624ffc76a54bf885651942b08ed4a68f10f43958ec50042023c2f38e7102d23b541208e55297e4d1c0d9806b1bea03fc42380dea97f0a5412080eb0cbe17842ac8061297a3af4a238e3703ce4dfca328703081a1f4c38a825aa97b03ac2159486a4eb08d493a92ec9d570d64744472b8e56037406a84d1037e023c330841d1d5552e607580e31ab13aae15a82b9055e0a4c0308e531cd638c407581e7046a176c76394b11d72491c755803f07ca01f435a87e30dfe0882a58c0eb08621584a435489a962032a995c1e7046a4caa395c4d1037e023c030865f291210f42f085e70ab205a49df8e9b1ca639ac763834d01d60a54120834f059a1c9c39587d30f361c0c369937f019638c421894471d7152ae947835925fd52a69898e6aa9131344010865f087a17842f3855902d252a49df8845887a179c0b48e6b28f63b1c1209489108a037aa44ce6b0cde19aca4454a989a206fc04793f1295652a472c843101c60a64a4341698132)))) (q (q (ReplayFast.packedGroup 6 0x954133826b04d237f66a993a51bf939f636787d30e0601844e7c23525d91b961dc80af087a52dca628e49037a1b941ef8e58815f00440108661015e273c73c8ed11c4639747338ded1cef10e40b48e430b4e516c56b4169856605a272eced11c4639e433786610c26182c33583b90aca160c6728bbd15aa08c472e82490b4e093c7358b4f268a0a3272ece4305664e3a4e7c0af0022023c030865f087a0aec73b81690bc2390c2ac89cf295e388c9bc8239053a4e8c73849cf857610f432f85e10c26182c1dc8e5d0afd02be00893b1002239840de89cf137202ba4e7c011087a39840de8021011e018433086550cbe22c406586cd0fca1bb4389876f1cfa37b445493791c86273ca6f8e709cfb004473081bd077252dc057c0af1c8537b6330936c9bcb08d49bb4d85a72e39c2449c6870aca339a057c08f00c20044a2580cb0d9a1f943768249004219844e7889302e2040c08480ae8dcb023c03080cb0d9e1f4c38186cb0fc61ad470f823500fa0014110468f877239547298da306ea1a3c24e86e50eca0ef2661ce610b9e39e2660d46d292e3a42481c0dd01ae099413081e104ce4c9a36ac9d7053a388a057c1491b4d004601086610cbe0afc057806d13720aac00884290daa52bc6608ea70202037c48685cd1205330696d80211c4a29a69cb92dc8dab0aac1dc93ab0bce1ab2008c0af002206f4a6193130b534cf41bb4011815e0aac4dc806d057e00840b0866f0cda198432f80110b524c4c1a6834f06121b54a57821914d204049d580df012a240c0d685a7105a37c40c18d6494d3376c6d1810102a2042406f8a69012a060c6aa46d5811e018408581630542032c36787d30dbe10e46c245a9802202bc15589b900da0afc0108685295e330473e85a90da93306753810127563af406f45a98cc216a236ac6610cbe396c72486870202243406f4685887610f408581630d0a173c712468588723a5a2e7c6610cbe0c843438bc282c710f421c8ec2821710e47284011815e26e401086610cbe004434285e70432173c085852102c51a1600880af1372008421e82190b9e042c21d81628b9f004405782ab061226e4010808f00c2368c9d582a11b62032c34094d90d99042e04786610cbe042424e8cc11986173c9e74011815e0aac4dc8021011e018400885e72932032c36687e50ede042c6f6808f00c202bc4dc82ab0022179ca4c80cb00da008433086d50b530c8444a810d8202037a008c0af1372023c0308011087a526406586cd0fca1dbc21e80af137210ec6f24011815e0aac4dc8021011e018421e949901961b343f2876f0022042e7248ea727561a0474d4011811e018406586cd0fca1dbc38986ed01a602bc155806d0042198432a865f0daa0c845df8bc327fa05c40b786870d0a3ad4008800f021a042c9248255268e16e42d4944508211b5636887c30f32008436a8eaa9d7b4e0c74d4e7d93720084330865f0a4238963308ebd1caa3b5c93d832128ce3b126f6c6cd0fca1dbc05789b90cc2197c2908de58042023c76b8e55277e1a047624d859b5e51fc6f6468186ea522a0b1c1631ca90dde0de81bf1d4102be1bb80af0bce0ab410c92db085e4eac35693971d8902be0578377055a197c1a680210cc223eca5540af86ee4c4c057843b0d0102be1bb82ad0cbe0d341ac80af087239f212cc2591ca9242632f82ad069a0d649898de4815f10f41bb8219055a197c1a683591c4a197c1bb82ad069a0d641a79313011e0184152856501964e8436582310fc6379470386f91b0a02bc0e64681837e06cc6fa4415853a4bb21bbc0210cc2242408083770852179ca02932f28dd0dde48486610cbe0ddc1bcd2451d410dde48481011c4e008404780610cc2195432f81bf25b2179ca368ea701961b343f286ed0e261dbc9978e9700de49ec74d938301be0aa472481e70b4e522c5df8ce904ae1054008837706f20c8c34085bf02da511627e9234a707198404c946312054cbe7538e270cc2184c30583b90aca160c47e88ff19ca2ef406f82a91c920b441278b4ea5b32424713808f00c210dc21c843d1d363a5ca368ea706ea159406586cf0fa61d7c1df83df1d49242601086610cbe2424214852125b14b763308429277a1ab296cc4290cc2179c96d8ed7086610bca4194d492134cf401086610cbe4e0c2f392d91c6e38fc34381011786242448680df06424cba96cc1bd011e01849c185e728da032c36887c30f320084330865f25ba0ee493d92d929c60c845df94451785538e03792df037a008436a54e18306292a96cc1bd011e018406586cd0fca1dbc38986ed0042198475592d902020c840f3840f082222540b78255014605fc13380b51ad54b76a3680210cc2184c305865f0b06535496e856511fa2ef4673832128f71a1c96fd4d11ca94b7636687e50e261bb40de8021011e198432a865f1dae3aac080832103ce2efc5e1816f02e209545de868525be041c086810b04ce16e42b192351b32061c96e8d6aa70710f4a369383087253329c1c0210cc2184c305865f0772160c9c18e371c7e1a1ca3d8ce6a70706f4047806101961b3c3e9870301ba035c01086610cbe53842b28bbd19ce0c843438e552706089aa70c1bd011e018406586cd0fca1dbc38986ed0042198432a865f1dae3aac21b93470642537e2078bbf29bb2f0c0b781710822) (ReplayFast.packedGroup 6 0x1b444dd80ca926f00446e58e5900de534249ac1630cc2197c290860b0bce184c1dc858328da058c00880610cc2197c0108935080a026c210803106de0df49648dc91ba6373c9d383d908661a1c1df89370ebe1f4c36780cb01c64d146a549358c16179c0b186171cba24d24ddc0e901c626ea49ac60b0c260ee42c180110cbe374c6de8dcf1cb20404343856501320aa449a80de91fb19bc336866111f93966008948e82c7004405d80dd1cb226e473b8e7d02c539de06e80db0bce26e473b866101ae05f4017822d0c26182c1dc85789d57368ca408dda9cef004405d8dd327564f7272cc0110876037406b80bb0cc239640b18e7702fa00bc1328e7d8216169c9d584391d7139de21c8dca9cb303749d580110042179ca3686170c16396472ed2e70631396621480dd01ae004405d8dd31b7a37349ee809310fa14341328dbb1a96078407192a2998710a400880bb00c2330c04880cb0d9e1f4c36f8de50b4e36c49f28d8c9bcb01846db93e51b31330e21480dd01ae018403881690126032c9ab93e695af4b9c30b860b06312b560e08db71b6228d62d38da2937737e49818d6a92f7396c2b28e1e92e31274a49490d8546387a484c5611ba123f604b930d02fa008c08880df01e603f40d8484f8eb61ad2347c0110cc2371c72480af812e02ba0b4c0110cc2373472980afa6ea05f2010c1c1038a36cc9738dce80231984010801101c203a407580af02d252e46ef8095268a3a0412c82191da239747118e771ccd096615d843d260252a20b4c0af002203a448440af802203ac010816904b202bc99e8cc31ce102be12c802102d2198434782ab275602bc7538e9b0b4e2b5c010801104b205a40578ea70d1e0aac9d58e9b0b4e198403989ba8d1f0964010801101c605a433080af1abe3a9c71393451d36169ca0c8ad6880f389c75386610c26182c2c18e970aca3392057c661004202bc12cc021002203ac0b486610cbe0964a5c933d1cc239e472180951ce228d43438e2315b60044075945a84b3008400880e302d2198432f944d267a531c12c89b91caa1a1c4de807315b5096600880e329964cf40b4944d00420384330865f04b2101ca6a806f25be1a1c48680df05522b6c11c8e58880f1984309860b0cbe0ee42b2858311fa51ec6734259804205a433086130c16197c21c8583299a159467382590d0e0f7c76a42598cc2112c6224169887a179c00880eb0cc2008412c8e61015f0c8453f80110042198403989708023008400880af08520324203868f04323b446b4843327aa05a4a4f823515a91a3e20380af0852004401080710cde198432f82bb069a0d3c347872b12f601b417c836d01fe491406f841d266e213a4bdc0c908524de420e86e51bb238da20ece6b085a39c2203c0af0042198432f897b080e4b6c20e8321177e2f0c2e68de4908b0d445bb441d815e101c330940524f64b72203c97b015e10a420e93ef05721cac2038e9708563a6a203c72b004219841908845080e2efa20ec0af0852198432f841d28e236162908ea0883b198432f92451b0a1984010897b0642107471b823514fd3616057841d1bb208d44bd83210042198453f4a6984d62bf220ec011015e10747338ded085a361220ec0af002210ac2188e6b083a39c24bdc0af12f64b6c6fe8433085e29a4715c661264137f6330865f1bcb491476b4d69a6de39e24bdc0af00221a3e2d4868f27e210b40f58e548d1f10c44bd841d1ca916a621488a884b322a472140af8022008405785a90d1e08647688cc104b2379456ac06100e21984309860b0cbe29fc56d8ad70b92093c2d393f515a9096600885a90d1e3b446608219015e0084047816100c21984309860b0cbe09640b48e1f046a2b6c56b85c915aa160c1dc93f1273a4d0c9d042598b5200443478ed1198208640478061087635a406581bf04b135a632f85a901ba0d341a780af087210ec008868f1da2330436787d31d8e240c6fe8e2e9207018411a89028d1f16a40578011004201c433786610cbe0aec1a6843d0d1e01b417c836d266e213c07f80de8d1f197c2d482bb015e1a3c14a8d69087a0d341a7808f00c24de471d8e37048206fca094d69815e1a3c14a865f0b52358e15d834d069e1b9603092748d1f16a415d801100c210f439581691cb21b94a23830926f239441ef868e8dcb02bc00885a9057610f40b48e590482197c2f085590e56394c047816100c2184c3058e1f26f215fc4eb93a1273a4d222d4ce2b0b52023c03080af00221b944dc947901961b343f287130dda197c15c8e7d1ac610f42f093ef0ab23a5ca438ea49ac70ae40368021011e198432f8321112a05c4007825504d610f439585e101be21142ac80f51ad24fbca5e8d629cfb0ae44dc865f087a17849f785591ca2521c72c46e58dca38ae00893b09bfb037421b8e2b06ea38c2372c5a9015e004404780610dca39f4a2580cb0d961f8c35a8dfd1d2e389c11a81e72482491c74a93ff1d4937f6047806101961b343f287130dda02bc0108661064222540b8816f001e05fc12a826704d609a46fe8061265539f621e80111cfa22a47244e7d8b5210f40578011011e018414c80cb0d961f8c39188a91c3e08d4166942f069e4f146ed46e58dca0044a2580af0042023c030866101961b343f286ed0e2639f47138321112a05c40b7800f02fe)) (q (ReplayFast.packedGroup 6 0x184038865f0d1e08646c98433085e4f542e585cd27e208d4545824f27291a3e20c84290cc20de404b817d00464c340b1883b05763af220cc37902c6102415984190122024c7294419802202ec1b7816306f2102415982bb1b26086403080cb0d961f8c35a868f0b4e528c71844098cc2025c0be8103005e4c340bf92e702c6018432f834d275a09941a780b31d56024406586cb0d9e1f8c3e986f90dbe07340a18d9c86f30dbc0088dc11b9a36f41bc8429085a4de46e74379846a00446e6809302c6018406593ed0d9e1a946df436f82c6004430b860b0cbe0ab41a68359281e0c520b1c0110cc20dbc6e3809702fa00c420c801106de36b46e38661012e05f40888d89029a040c0b18e770176197c04984091c4e26e472489350b4e3a9c35686ff03860de237fc0610dc2032a356c42908564fbc74b440980220dbc6d6840903864cf4750440982c60dbc73080111b5a371c330809702fa04446c4814d1cee4ebc35a87e30d960a5c04980610cbe032c214842d1b090dbe0b180110cc2197c20486ad00da26e449a872b0dfe198493d809b00220dbc49b8dca86df198404d890906de24dea4d817c86df004403086610cbe37046cd93411ba603ac21980cb0d9e1f4c3af8437297e0dbc1be8dc907b20ef424e85211b9d242621b94bf00620522356c6610812004432f86ad0dff4c5c01046ad82c622c4330840924f6026c20280110d5a37b46e58e2f01d64b9c0be82350222362a356c1630812185c3058e5d11621074202801100c2374c6e08dbd274e10cc0758235086e52fc1be8dc907b2534c34e800b04451076330927b0022018422194bb297e00c41be92c91b9237046e58dbd1b7e00fc1ec80eb046a01f435a87e30dfe24249bf4409802202ec20e8409137239649738ad5083a10244dc8e590cc2025c0be81110206058c73b92e7287e018432f86ad1b623634729814d01221b84065842925b620fe2908ec48dc301849a846ad883a10244dc8e590cc2025c0be81110206058c73b92e7002202ec6c9943f00c2197c04986ad019610a4216842f25d51ab600880bb137228d403080710d9e1f4c36f86ad0b4e4f9a356c6cb0fc61ad40308d990076053403c82411db51026356841d02c60044330865f28da102497386e1038200849628dae8dc3058c20e86ad28da1024330809702fa044473b92e70dc23ae46f646e1883a51b40b186ad0812025c9738e770cc205f401781030222273c370883f085a10bc6fe483fa806099c0498661012e05f40888103261a05fc73b92e700c2032c36586cf0fc61f4c36086b50dbe24dc4b894431b4235ec052814d1aa601e413e883e92e3024c661493780c2369c9f28d808dc31b849bc89ba881300446e98e591b8237346e58dbd012610bc20493970041102611a80eb0132018420446ad883a058c00880bb126e26e472c92e71cee2b54a1f933d1cb2198404b817d0222040c97383b90d5a004405d80611bb2024c06586cf0fa61b7c51a89710b4e52b4a498d9892e301846be89711ca928d651a8db69bb301847298db11b1a3b14048814d093a05126c9ce6b1c86169c73c4937883a058c56b89369987099c11a806125c5273e06e8265198524de1dc860b0c26160c0088dd31b7a15940088dc1046a197c99e8dcf0d0e2bba20ec0110cc210f449b841d00da0ae49f78dcb012e4c340be80df0222273a20ec43d1cfa10f4330865f0a421072454ca6314c20cdc53b441d82c610f4454809725ce4c3473b866102fa008c0888ebd056a22c4030841d1c46387ca218da11af638dc048814d1bb2032c71d86cb04824c1a20ec163087a24dc454809725ce4c3473b866102fa008c0888ebd056a00c4458841d046a37946c583d11b2636c475a8d8c9b1736bc75a8d8a9b27079c04880610ab249049bf842d0e0e36cc6c9879b029a4da220ec1631cd6399c049841d07a13af606f89cf8cde19b44e74de59afa3ad46d1441d9c8610740f39240915322c400886610cbe37346de8521002222a46df80931b8208d407580610042373c9b59354926f10f4337866d0cc2379404b930d02fa008c08889370572037c4e7c0ff01ea06c249bc43d1bca4b9c73e81631cee198404b817d022222c449b82b5139e39ac75cce311b62363411a8eb5829a4bf273ec0110cc2197c29080209cef03a407593712971273e1ba842b012622c4330809702fa044408192e700c2032c36586cd0d9e1f8c3f287d30d6a1a7c36f87030d1e273c6d08d7b2796524a4e7c661012e05f4088810300c2079c00a803b139e3602347c661012e05f408892e71c8635f46d1868f1c3d379621e81630022198432f8dc11b9a0a640498de5057217842ac8dd1297a49140104de582c600446e086610cbe14840088dbd01260a640108dcf2962374249bc3b90c26182c32f94b4926b512ca3c8e428d1f05349d74163802202ec33085e702c6371c753809702fa00c434785a70833106474d468f82c61a3c1548e4882c7179c3308163126a26e415588fd277a396249ac1630022198449a8937013649ec2108dcb006205f249bc9350bce058c30b860b1cba24da370c661012e05f4088810325ce004405d8061012610bc2d38d7d1b4605340a186e10f861b4406580e901c6376c9818d54937700440108661012e05f4088810325ce018472d8ed71bca024496d86e10f86) (q (ReplayFast.packedGroup 6 0x134450145cd8cc2390c6aa8ddb1caa060c1a884d11419169600886611a4a34a468d924b064221122d0c04924a1143602480692609134e337866b051a19846ac8d6709a22bf46a884cf809a494220ec04d24fd106633084190642107471285cf14061a146fc441d89a252846fa8d670b4e060c50444199cb635546ed94e11ca90c7e008866f0cda35149258d3f1a36173c692850d035a0966a708d0e817702ec00882591a6102ee05d809905520994012831f0813040421c80de84b302ec04c82a904b20992203c45924750c7e05d80990552099401285e7063e03e40b3431f863e0de6080836f8876037a12cc0f904b10c7e30586130b060044330865f1a42351469b924b112634fa12cc02502cf007404040a99aea02a205dc6130c1602ec12c8421037a0ddc74d8e271c923a9c9cb85a70b063a5c203856502ce2f4a12cc31f1b8e0964010431f86ee09669cb816883d30ee4a4e8258829317340eb410b863e134c26786830b4a168491a40bb8c2e182c18c810b0bce10841b781490216179c210840906f24e5c1dc836f017607a474d949d1d4e169c12cc66119b107a69cb83b908424d04190841903d2107471541e986424e5c330842f0b4e229c5df84d103d237d43f286cd019603946b383f704b110669cb83b929421062342c1831ad50de630586130b060dbc07c806b06f23a6c7138e971d4e4cbc2b285a717a6059452c85cda6fa02021bcc6610cbe0c841bc8ecb26521a1c41f43798cc2197c29083210cbe0de42d38bdb0d0e385a1bcc60b0c26160c7618ed709a20de2210d48d010d102608585e7087610e4204441d8d0e517a20cc66128e510262048e9b1d8a3b2c1908687265110262048ea11dae0c842d38e168813182c309858309a21a141bc84070b4e3a9a1bcc6610642173ca648bbc86df004433086130c1634846988d391a8a0c842d38bbf24964e5c2c18af31a6d0526035814900364b2a1b6c76f0e261bb426880110cc2195432f8d211a62079c190840f29ba096a125c40b11a9042e08580111a4a01ac965937d24a5042e72985e71cb610bc70f80650022349407c8dbf00d602ec9a08ddb0216092c06580e525f2355212cc04901f201ac042424b8cc2197c29086d10f861e6472d842f28d63922085ce5b0c26182c085843b087225ec72a858328d1058e06f8029029103160249304817702ec14f829d1c4d02ee4868e488167134474440118cbe058c0598011056e0d341a783090176031498993b304b2110447e40c5817600441bc81628177058c008865f056e0be41a689b90cde02ec062836d26064c7c12580c328463542125c01102c6031476880bb012e0adc036930d0cbe0d3433782f906da075406f8449061202cc6d381c31ce1031605d81630022197c15b8309069a0d3c4dc931311fa106412c8449043102ee0b185cd0023058c330865f0496026c00892e702fa00c421080dd08820d349d6834f04b10046125809b06de02cc05c80c502c60044330865f1b7a370405d8dbf05660d34132834f0066240c21040bb86de00446e08dbd046a1984125927b080a058c05d86130c16102410c8583274e4bcc5389345263d102605980b9018a058c32f8d628497058c330824b012e05f401793730cc2092c04b817d003600bc973836f02c6004405d84090432364c20c9303263e030c1078d50883302cc00880bb27ee169c9fd440982c64b9c330865f05760d349d6834f129e0966330809702fa040c986817f25ce02cc12c9481038637d212ccd9d037236ca125c36f016602e406281630022018432f8dbd1b8208d412580990d420acc1328267069a0784999424b802202cc05c80c502c6197c72c8d631b7d05a62248e348167058c059824b02d209641bcc72b1da109660b180b3049605a432f82b706120d341a789b9013619849898259261a05f435288fd02fe040c2218eab0542086212cc0b302c6092c2e681688497058c20c94c11ced05a6059809b0cc20dbc0b4817d0062108406e842908863304204416981660dbc330927b02c6004403086130c1636f46e58dc1046a0a5c20e82190b0610cc2b2947510b64fb2059c163002202ec330865f06f226e415b834d069e0c240598e810832025c986817d1cee05fc08193130bce3aac2d382188167058c1bc865f056e0c2417c834d137219bc0b4868f012e4c340598ed106da075412c40b38cc21a3c04b817d02064c340bf81630cbe0d341a7801101764c4c0598eab04a2092c16b895c8d1f058c32f834d002202ec72c8dbf052a09441258dc10d1e52ac16b88688d1f366c22484471b9e51246e5416982c60de432f82b705f20d3403680610cde19843478097261a05f441d81030d4a0db40ea80df08521b540658091012605a236ac16305f2018436787d30dbe1b543fa81428dab058c17c801128211a96330809702fa040c986817f02c6197c15b8309069a0d3c4dc806d00c24c4c47e80b31d56034c2148091261e032c3708d9c8d1f058c1bc85cd85f200446e2437982c6185c305837908324b9c73b85cba8720d6418a441981d603a40b18011134e36e21bcc1630cc2185c305865f06f20a4c1a6834f0832025c973930d02fa4eb418a817f005e040c1ac82650daa3aaa20cc1630cbe0a4c1a680111b7a0a5ca058dc086f3058c3308379012e05f4017937308320dbc0b180110176) (ReplayFast.packedGroup 6 0x34dc33082fd267a344c9258bb11a7d168606280831372106403680111a4a03dc7298e430cde19ac26780810512012c024937d009e35f46aa8d511c9a134e0c2842313d9106606280830bce042c4dc836d8022198432f8d45248a1682085c0fd055601b4085801d00321a8a18fc0330769042e07e9358818b020c4dc93410216031474d93b11cc237a407681b3002234c44dc89350cbe0ae405d86ad1d2e019c1ba80cb0d9e1f4c3af843d0bc2156475283bf07ae4b4474a40c58cde042c1b58083137203147358df11ca60d44190933d09a507ae0698520818b020c085866f06d607ac99e80fb0cde0dac4dc80c50b9907ae4dc80110cc23494694868f1a35042e32f9451021507a607c92f882cf019c421889f10ce0814707410b810626e49a0806d002219841bb810b1a623a6c7248de91d4203e421684d10bce3a9ca4c85a7120207a474b86810ede1f9436680cb01ca4be46af410b810626e40858e5306423b14330945f177214245d9410b8106179c18f80f9055626e4036866f0cda184c305810b035a10641dc857902ce08b2085c0f9018b01b497c40bb888e4fba041c083021602ec0f584210022169468b40bb8216020c6e680930176371c6de88b1018a37040088d170cde197c33584cf0b4a36ec6df8289045e09a445440c59b8e00846e080651b9e4dac0088d1700d20d3c2678dbb045e1a340628d4a8217020c6e680bb1b8e22c46e08db906da371c6de810b08564e5c6e5410b812603b40db80650215103604c923286db02ec0418dc71b7a22c46e08db901da373404981b700ca373c9b5810b81961b2c3f18723285e08dc6e840838176198432f810b1d36020c9228e271d42134473080111a62133c704822f0b4a3984704866f0cc219ac724828904d229aa041c10b01763a6c9d88e27267a020a12cc2b50bc10746034804d0109020e6f481b3002234c4034808f1d4210b407d81d101320ad4a5b826507ee007404141d1802234c407d8e6101da019414b80cb0d9e1f4c38180691c923a9411b937f28ee1584026939b1d2d042e330865f248a042c20680bb0022074469c8ecb1d8a1a1c2d280111a72133c1b641d183a2042c05d868504b1169607b80690132133c2d280808d0b1a1407881de8d0b4f6c36a45a18022349492585cf1a7d0746085840d017622c40de808f00220d3c0e88d391c6239ac7628069099e019496d8e13045e1a340628d6486db384c735866f0cbe19ac7298289064252120e8c0bb069e042c20680110cc2197c12c81d106da348471b806909a21a1c48380c50d090db60e8836d069e019434285a10022492c69f86870cc2197c56d8d7127c11a16217836d013222c40de808f0cde19ac36a80d901a21a14267829102ce098a346c27101ce4b92342c0111a7e4f8c34380cb0da21f0c3a4834083a30db41a788b1037a023c0088d451dae01a426792db03a203146b541d19c3a039c13881d086db02640088d2901ee133c1b685a5803a0124346826286db00449278d2884b302ec1b6810a83a338fc70e8065045e4b92085c66f01760dac20688b10cc2197c0858e311cd637c4032835101da1a946f88ecb037a023c330865f25b61a1c0658c0717061b2c0b287e30df20742085c0bb081a1694370933d0cde02ec1b5840d0216143400886610cbe351468d924b1a7e0d443438c06821719bc1b5866d0cbe06b436a80d901a209641a8810b0dda019446386871c6d0966337866d035a09646fc8df5149619569b089648217198432a865f06a21bb421786851ace060c50689fb142a042c50846ed8cc23b5c6b584d10306283212cc0111a8a346c12c8d3e8dc319bc1b586610cbe388c6ef8d691cf2019434292451ce11b5604c866f0cd64c6c1304685916206f404786610cbe13443438c07137a072c28880cb28521e622d2d33d0b491036335866f0176103404c82b504c209940f782910d0a03c401293308d0b103415a809904ca07bc1308267017622c40de808f0d0a38c47358e131be20194117835101da16a4972468581761034335866f01320ad4130826503de0a44012801d04ce22c40de808f002216a4342844901be03bc36a8d288d0b19bc1b588b1037a023c34293050dab00446908d1b27764f84032835125c91a16330865f1ce213446008bb9066e3372206c0bb116206f40478011081a34e47188e5300ca079c19086850b4209567298e6b0cde198432f866b051a359413580e715fa095458487130fca1b34065850b0d4b491476246859ca60c84735866f0cc2197c1b58df106a2253c269c66116ee197c5c18b751d89103605d86610cbe1a14922836d8d4a1b5420685a10642198432f9245017622c40de808f002234849258d3f00ca10b41b687e50d9a1c043a280cb09a62ddc16292ec89a706f41a79454881b0c8405d88b1037a023c33786610cd60a3437084d304d6039c57e8867160a13442068e370196079c6d546e1802219849258a691a1d1b5619080ff0cc2197c92280110cde19ac6948e7109a2225426782891c062bf4136933f1ab11a960088d2501fe07649be92508d1f0c841a88b7f16ee102c5b94685887a198432f85210b491a0e36880ca8b4b19bc05d836b0b4a14342e6c66f0cda19ac14681ad0b9a0c84341868509a237d49c08d668d0b19845bb8afd06a209ac6a746838cc2377c6ac8e710306))))) (q (q (q (ReplayFast.packedGroup 6 0x1da63f187be8eaf1f8c3b647558eae1d523a1c7570e851cde3ab87368e431d5c390470f8eae1c3a3afc79d0f011d663ce876a8def1e7437b474d8f921eea3a5c7c90f5d1d263e487688e8f1f243d246a78fee1a9a39dc7f70f691ce63a687c68e571d343d9471f8f361f12389c79b0f611c1e3e187988dfb1f0c37e469f8fca1a7a381c7e50eb119a63f986688de31fc433446ed8fd219a2375c7ef0cd11b863f686688bff1f442ff46df8f9e17fa353c7cb0bfd005635380148d3f1a7c00a42c781d2018416346db864206f414f833e882b019420a46d58212018c96046d38cbe4aea368c0992515097604c825c8ca7188432946cf80de48fa05bc095016d154631185508837026c20d441f8136107a116c06d0459099604c826484bf026412f426181320982131c09904c51a6e32f869a8d2f197c34b46958cbe1a5234cc65f0d31123e312848e89d3198427444eb8cc213aa276c66109d9139e33084e6879701bc1e5408980d2022205ac0950169153e311854e8aaf188c2ab45538c46154a2aac6230aa91256312849489231894248448d8c4a1232249c6250925021603480848c9f18843274177812e05da0bac09702e913be33084ee879b01bc1e643cf80de0f3a040c405010100860de80208d9b00449e046cb8c6e4a52361c38324bd1ab6026924c8d4b00446a246a3802234fa347c0111a791a360088d388d0b004469b4655802234d22e7c0111a5117360088d248b97004469045a58022347a2d0c0111a35134e0088d128843004468744198022345a207c0111a610f460088d4286db0aec99841cf82ba073a163c81b00f1095613a81e98e6607363e4871e839708d4a1741a9865a0a220d3c1a90cf6069a0cac195030606047d941959fc60614827418f853203b41a882c6829302440de8321029205aa0bec1bd00ca1cea058c09501e202c20b4c06f07a1052612d87390de1042e9b480cb8f361d2a062cdd70e0d02ce33d8366810f0a8c0de832125da0d0c38187d30e8d020602286170c16020497385ca81030114156865f069a51840a480f9008a0ab406292ff262619bc33680cb035a0204043936112ca20dc1bc4087a626021c337866d035a03e497f866126c225940598a4681974bfc0f44081808a182c989866f0cda198430981ad01024e5c0b48583043210842d38e1f1bb6355472881830aca29142058a288103042c337866d008a4c4c0d6814901f20ab432f80c5069a4bfc3308081019605f46fa40cb8cde19b40d680f90cc2032c0bec4d10caa20b2065ce550196359a040c045262602046ed85a70bce3a42041c74d0ee902060228149018a4bfc0408045018a4bfc0a480f90cde19b498981ad0cc219ac723936112ca280c127808313e1020615680f901be10a404984d1081638dc72a8d6700ca0a740729393006e02020a4c0c502cd032e0c182d72622207a062c045055a197c98440bb8fc61baa041c41d051d01160228083012e004433080bb02fa008c00d92cb1a7234c4049930d031e05fc98192e70022198432f8d291a264f8c6878d110532018c0e08041018a029436187e50d9a032a062c01104ce09aca018d248177020c0088195010600440628045029226e449a808301764b9c0088d292776344c68d81c106a220ec688814b00224b9c68980630126198432f930d02fe073437e87c30da2032e0658429085a148469f4195817634c2062cd39017720ec06280690cde19b498280ba828704140a58142808b020c36d8149010601140088d31018a01b493e4045829201b4041804501f20314040417980620ed2022c149055626e4036808325ce004432f8d391a36344c6928093036e018c14f85e71a8a10bc2d3817b1a7e1a1c0228179182e099c2e987c10f8a1f1c3e9879b0e9a1b7c369871b0196095c0e5800f028501162d3842f053e00449738d1300c6346c0db80930cbe01144ea80cb0296039468881951a1d05ee04b8378808b1b443e187490d9a1f9434f829f00224b9c68980631a3606dc04980970cc20d3c1a086871a7e4e5c0be941f1a6e040c0888d1f06ea34440f280450029059e0088d2c82932b5c04140c58096025c337866d0cc205ea05dc1b1261902a603180651b41020e04189b9018a373421080bb1b96019c215814902ce37046e38dc50022345c07b89b91b7e0a7c9a0806d099e02046dd80370092013c13482fd1a9637246cd80e70846070405441679b8e36e46e083510cde0dac0088d1727a637044dc8dbf0cde19ac6dd828904d24f7c5314149818a020c4dc810b8bce1082062c149010603140858e61002234c407b89b91c923a6c036866f0cd6133c0408e090512012c024937d009e09a46c48d5f09a63a52085c011021634c20a4c0c5010601b41b6816701ee05220b3c0c506da03dc2d08321010626e420c8935037a4d04036866f0cd60d3c1b384cf01020a24025804926fa059c17e94550e961e6c37982551cd636346b28d51030a27aa12ac6610cbe491419081bd292213442e794a482cf0db4041806d018a03dc20c866f06ce02045a380490096007404483d30cd626e42678289069e16841908935037a4d0415c80bb045a059c2ac82fd267a51543a3874b0e921f4c3cd87c30ebe1bcc38b9491081e384c0f28254881f06f4207842d09a20efca53436d8b420c8404189b900220db469680110176) (ReplayFast.packedGroup 6 0x236272ec40b0b55396e12785ac9cb3102c26a4e5188aa11d271ac09b012e13fc71a480b9ca20494096880a9ca3200c09588289c9b03340ec4e4988a612ac23a4e47881644b2721c527049e102c2d74e3f88ea38ee1768e378e6e1e0a508c0950052006404b8a11034d38d622f84ec9c630064015820e9c5f025404b90cb206606247e44e2b96ee0a3a713c5c305191cfe3a6873e9c4b1bac3a385409c47025404c80971f9643340c49034977b10ac5de4e1f851e387600c802b042934b669685ac9c2f19743764df18cba37c2709c2e124c51ac635884749a8b35143704e0f9aea11ca704c1851fc9380e83790e1030a401a6fec2b103ea08b26fcd2fb27b137d61558de895832b045558395153537c62dc824f0fce4f1c1924ded83f607f430f4de983da08b26f2c7e506624bda6efc2a3038a4e326edc0e701da3b8a6ecc62f0d15375e07e80de9ba3111c1e74dcf84ce3ac2354c6a90fa9372691786469b8f149c2a34dc59f6a05547ce4dc1a83a135a6dcc26b1b7136ee02b813a9b730294a1982009b6f0ab416e4db38b4e174a6d8c0990566037a6d7c10502123e7a6d6c11d258d051603181449b57016c01a4da78a62368631f861e9b3b10cc2ae83be9b1310fc6c44d9ba5221d4a6ccc5250a85364e24b84749b1b18e4327413f822205d209cc13f003604e26c5c45f091936261c183ca9b0b1db43dc4d818b8219f21dbc6210662170c33e43af875e007c1db4d7d86fa0ec26bdc6571aeb1d7c3784d6b89fe117c2474d698b6a346a6b3c77b0f4215042fc84729ac7117c2494d5f866e0ca26acc6eb0e9a16ba1bfc6190aa2153c02d837f0761354e6a7873d8e7a4a44a064d518bfa0bb26a7c08f012234826a5c3a7250d35163be84749a8718a43244d3f85660d3269ec52f0a5a00d269cc45f09cd34de16894ce9a2313cc6884d358bbe037a698c72104e934b63a686ea9a5319a42f586489a4b50ac3224d2185c20caa68fc2b503de097a68dc0930122344a68bd42b0c91344e29385ae9a23115426d4d0f80ca1d8c9c4883d271a002c1114cc3812610bc3b54cc1812a03c406f4c178036083a603c37b07e249b25e9c05525ed0d0e1908342977b0dd41ef884f877e213c03e4bb1888a138c28c4b8381fe0dba3d2c063093a1e94935814696ff010403180e516fe050c360d3390d812dfe0c480a496ef188c10a4b75807e03ac12083e500f90cfe14c8351282a032c19f4b73807e0f641df884f00f52d1e80e856520212c2608b817495fb07049ec4af380aa4ed256bc401011117962f2867c95ab0fd4522889e94d7132428c4a698876147a52cc56d0ae6187a525c67f0a3d241e1fa8906948f140c33e4a4585ee0c041c3c387070a187a326c64d044528d60d292f68a271c1c2894a1587020ec21b1c3630cf9284609d8503035927ee1fa83ce93d7177434a49d583c651643268220939f0fe404249bb83d209ca4d3c02f026925ee1af867c92e301449da471580d6037a0bec71526b605f24b2c2dd129f037422740bb86420a7c05d8711126e003c12d4937864206f40b549358662170c147490d855a0de2484c05b07610db6035836c920f4cb4018926c861b0c34182861e920711140b44901852e157c2e848fd8576495a36cc445079d1b1636c86c4918f0dec222926c9163484421a920c915303dc0ef48a785c20c9244fc43924d9224e95788678ea20d4a142c439089d0a0e14282830cf9216e01983b2800f1dac20986b50eca01f400383bc8e07188433e459b852e157c93b8222873f088c38087090e061d94395839f078212a42cd4845893a051a421c4fd0fb520fe19192349077014c97b481fa4c2085a40dc07d0c9a10523fbc04d249d1fd62b08371077d1fce21c8168833f067c97b47f185760a2e22380de850f0a2c33c82868fdf1a4c28f47eda4ca151a3e8c2950fa11fae3c584d48fd303d497b47e581ea4ed23f1c0ff03b11f6e334875506a9068e0d181a50cf90e061c0837f0c3d1f4e14a826903ca1f469b182568f8b012c9274043852e08bc073804304e21f123e7c0ff089d1f2e22a839308e51f2627a87458dc24a44a0346d582a21b52058c051033e02c218bd39f0e890c3e1878611062d1f1e9c383be8f8b02349b247c380ca51923dfc06527411eee32b92ce8f6b024ca5e47b3852e52c2372c2970dc91a76033869c82930a7c0a4408780ca021a397c0910e5d1ec614c942e8f5f024ca45468181261a023d6c06727d51e96216937a8f1b02343c647a38cae489a0a1c1b50285102603784088f3b06d4a27479b8cba4f223ccc01124951e2602b820e80fb018403e407980c201e203dc06100f501fe030807e8b6319642d845af8cb216ba2d6c6590b5916ae32c85aa89b3196c26c44d58cb613520b5c08f02d50886032822084af024412b416d811e05b20b8c08f02e10f0603383c0877f019c1df40a5811a02921dec06707790f1603383c48787019c1e1416f811e05ba113c065044d088e0328222844b0194112414780c6051a208c0930821029e04680a684b7024412d44178126105a344c6570d110c9632e832489b7196c26d44d78cb6135a195c65d06550ca632e8328864f1974193468b8cae1a2a3c0c06b26c11dd63ed87ac8edf1f6c3c447678fb61d9a3b6c7db0f451bb63f586ec8e3b1fac38e46d98fa61b623b5c7e328f9)) (q (ReplayFast.packedGroup 6 0x4f26095812d1289356632c8d58a7830cdc3cd4ec78cae1bb43eb8ec6a76704b423d93b19c6e0bc29d7c2b50bd14eb61fa857ca75718d434c53a7978e17245e652538cb216d492953a59aa211d2929c5271ab1493632b86291a2d47cea15864a801f0a6400750358b0a40d2715c6711c5547b607b8088a1e743cc9294ddf80ca377a0e7c0e9039d43561fd94948f4b070c3d24343853e0d0a2cdc2370b351b9607586e49fab16d486a4de58c5a3f526edd1f323d9374e0df924c9b9b0ab46eb472f853e1cba3d8c0ed0f611ebe21787ae8d0310ac34047ad85421eb23c6c0390f19029e02080a69b8f16d46e34dcb822e4cb26dfc0eb1bb536f607a8de4946b03c451a414380c6050a2c1c08f0cc2024c6e6927b1b9602446df89b91b7a52ec6e986130c16160a475c06900de1a1433080db0cbe23ac29086a29d6b197475a53a3a77a106c22f837d092524462b2869c8f7b246c2e185b3011a02442e088750f7a24429d0c0d101a6097c019841aa73b0ad406f45838aca160c48a4d31888a301a13ac20904e9346e3ec86468f7b346c1048d310f7939260958e48a7370d1c27153998b1208142de8d98a72f00bc00d8214a72b186c2bf539381d61a729c7d2fb00f54e1e1b2943a87830dc41e0484f81ea02d234ec84f0d3939e60f38e78a707015c09e5381a39e47742d39180a1ab0e6c6e34fd58952114c2504e099faa382486a537f8c7e14ac2bc537d87360e5c54c416b823e05aa9bdc45f09d14ade27b92b6a6f3187c1c093778a6600d2592c629164a1a229bac44109ca14729b9c5c305b94dc6155822ca6df12ac2588cb2a4e349c40eb536d8b76150281ac62b0a4a40d4323536b895223b29b4c5bb246103be2b280eea6cb13cc22a8472a6c71a249128648a6c3083c2aa53598c4a476e31084bc9fab06240c08fd4a39b059c33e517fa3b647342d3917ea6af070c9ec40a783120394053412f8082039409753558c32124a475c50701b601ac03480270046198426994bf259212743cc88eaa6a317047624f0980d601a40dc81c31e114d260c892f6a68f1cdc17853458c5a192293ed2b30c8d3e0e0758235052e1dac0a286b5000601e21f0c3db07c23e0a8f7c3d324f947b69a291ed07ce47ba9a2c3e307ca480a9a1d1f31d760f8c75451f387b20f7c1ee91f2a683079c3e1533f8b7a0824178933d9cfa152299bc29d27314cce13f878893ab08c44ea532f8d5250927c3cf8b07aa3e1a040c0810d1939462798e509d233a44a06532b8be20bb2994c5270b6a150a993c52b0aa13dc67b88f5ca6435364380531b85464bf22c0d2af05e115f62c0860d0af94c5e8bd826b232d04be0c4812e9fa33f4486881851fc13f460c481811fa136063118d80a62318a4344528b8c764a2a987d4db08214c3619b92b4a6131f5c983d2af05d53c7610394069dc750d43254ee18d8a3bdc76e81831de91b163628ee3030a3c72362c18903023b82097c0a70d8a04ba982c7312819213e0098005109d4c0e03b858f07763e2a980c5c10a9d4bfe22992a6a5f3171433e52f3825611ea5b9c37116e53dbe11782311edd4bb673e82eaa5d7514c164480d901a4b7e31c9294a5bb3ddc0a98f0ea5b7052c78752d9a5b205440ab902aa5b341240a69086a59f089c3828146a5970d4c3aa87fe9ee308bc7b852c58ac23be2406c80d24f94b0633e85030761446611b8f3c901b12ec4064f279e4e08dc79450f3847209048774f35a1e63cd411c9118a577140433e480d91be2264476880d0256503439a875f1c9213e4469506da0da3bf411c905ea54738dca06528b80de01b42eb8580a50f14ac2bf527d81b6033c2275277a53618d41ac864e9c5719d4715469d8d3a088a93ac5010361497e0f180ef854a088a024c04901dd495e22383caa4a743ec11a90f49b73034c0ef46c781a6034434985e082db041c0c2816c89c718f434b416b89c64b1a007c32104d61b1c0b58003001e36e2363c6f326761c64363872f000a0292926c4d102e136e614a8db8a49706ec0848146a48b0e2c30f5241803a04d273cc29d044d03be07780848587024c2d381e70586088c38dce790e110b0e161825784ae1c6c73cc7390ba10b0e1618e790ba148fe221838b083548ce375874d0b55489e3a68790a25b1cec39650cda65a0c62827d04f128e04ac518504f824a04b44d1416380d6058a822c06d045a00ac06f50358fae1e842a04fe58c6a4a527eec5d70c761a5276dc62b0c891fce3f984029daf012c9614ed58a4e1502768c5ef0be238fa765c63d068e1a62763c6290c8911be2fc846f0a8d25c633c8677035a25c40d54ec58a56153a6bec5510a9e016c6be4ebd87460eac01a4179803605e213bc5bd040a0b0413b4eb980aa02da326c64d00f93ad632c88ac8da718ec3694eb184e23fd2721c5b71c853aae31a864e9d4f18dc3274ea586ea4c522ffc5ff0ebe11ca750c0950052006404b813b035d3a6e104940691b316fc46c4e978b8e0cd434b487f90fe21c274ac2ed1d231cdc3f0864890ff16dc43f4e89812a006404c802b042a0a3a740c09501320a3414385c51c3939f63a387329c4f0cb404a809905ae389a73cc71f282939de82081831f4539c695794069cd7080c10488569ccf149c2a14e61849e388e04c8e231cc2060c0c290449cc3388c04a80991f4e06047ee48d98b72) (q (ReplayFast.packedGroup 6 0x12a44d6557f8bbe4a3cabed52501bd55ee1cd839718411fae3f5879e9b8318c422c85091b824a82abcc40b289d55de55884f515a555d6222857caa7754ec9d55573897e3f92ab8c161035548b610182c12459504637092630efa5042ab7c38d0a8d55b629385aca9b71964a6d556ba5da399aab4c65b0cb23382ab3c0f7036155966cd82eca44f489c2d5428b80de0a2a59ac5871b312cc65988b349fab19649328fd49c7704ac71d556380a204eaab0c54f00b6083a912c649244a1a2aaafc5c70a0e527aa8ec4412779346ea8e8d1a89af1e2c26b555d8cb6196464052d380b64b4c1d84469805e00cc23454a38256528aaadc4410835556625b94bcaa67170499354c3895231d2638d4c32a652d062e0855696572cac2df85b716812cae63885b91655555e22a9228aaab007401983b0aaa7177428c4c6187263182a99cc6b09ea329a6d0c6230a563682674c65919d134a669487372a660baaaa8d3cb2a9b55342db85b9165d553664485bf16b12a6e54d954caa9f31ac2db8cb09537162c2c68a9aaa9b30d42cb8ac2aa9714bc107554985820d4aaa3ccdb08aa32caaa2d5452952550aaa2cc9d196612b4618554398a2129c6655541a65a0c3aa9dd53b253554fe2208443293d54f6262848caa77112428c5539819a077c50844b9aa7212c425c8c3caa73262c25689acaa6f025c04a81aeaa6b077c0d64d298fc234a2a99c5f70be2345aa98c4f5165d54be06e8518aa5b1f9c3c59228aa570df420d5529aa5216dc2dc8b38aa532db42df8c98aa4f549c2db85b9166d549e5b585bf192d54960ea836aa88711442fe9442aa47170438155218c1e11fc94a52cba5961a2aa8fc20305d554762c5942527961f5491184cb89965322a8dc2292a3315fc2bd9517888e49b2a21d44309255456930820ea89f1164a274ce98cae196c67454c78cb6531a2a9c52b0aa52d9e81a8b668edf1dbc3c753d3a7a617ac2fb8e94a60f5094918d2310fae17ec98355138be24bb2a88c5c12a1f10dca3b550d9cfa3662a85c209040e29b2a84c2ab0bd1541e66d84f51915541631f85330c3d540e104820714e954062848ccaa9ff336c27b8a52a9fb323427a8cdca9f72fc427a8c00a9f3321427a8cd4a9ef164454654f589fe117c2468d6b06fa01641d94d1b8b16346c647549b8b82526aa79c62929e54f4e68b86e10be24f4aa79c62b19f13256314862b192953c61018adca9df08245ae54ed94a613f464554eb97e213f450754e989fa2782a73cc8509fa29329bcc63f26f1539664684fd14a9538e27f845f29c3016c02b8492a6c317049b054df858248f297ac5c9191e4bd46ec54cd8b6a5332357c6af0c8d37262da8dc91da9298e104820714c5537627984f918f9536e9328ed48e3f1c7c3b154d9825611d2a6ac12b28a5533e39b921a8ea71db43a954cd8a4e081c2a154cb8c56345aa64c5c90c5e1a22a63c4551c1d359e1cd8d66a98b142466254c389e613e463d54c189523332a5ec12b282552e671d847aa96f1c4c3b1547ba8f61e9aa5ac3bb0b1612b432487dd0e96159aa58c4a51fc94f9629485c927c952be73e82f0a95b07fc2a854ab8c7212fc94a54a9895212cc61e54a5a94a1bc24a0c12b1281529ea0882eea94b1d7c72454a39c763922a50c2f105da17f42f884790a7a191aa4fc6350d2948ce2e39232a8df18aca37549d80a602da922c41b07130e249225347a68e19a2a4dd36128e15266375874d191d525e10482f0966316d459853618066007c9b04c8f8a5217242d54b6182020b7259acb610b7a16ec59a4b6196c216fc647549384123f52598c5b90b6e2cc29d7c25f05524eba9b0c38b06fa4d82a48c12d2825523ea458a2f291b13f4635548b89f213ec51254878b8e0afc2f454838f4e1ea439b875f29060bbaa09ced1282552161178352a90717f423c54818b6e16d4642547f8b6e16d4648547d8b6e16d4513547b8ebe11eaa3cc33506a551dea14841aa8eb0df4933841aa8e7081c6cc5471886e106aa37c5850c8d51b639a87370ebe19a42fa8478a8d718f434c4d519aa211e2a34c4a525bd4fee2db93fa9aeb35d423d5467873616ec7075465870610fc20d5463895228eaa30c20728bf196429385b524ca150aa2dc6590a4e16d491954598b2e162c5735455839226faa29d3f70c915146958864aa89f142426a47bb8c6214243dd544d897226fa45bd1ef116d512e0b28d20a89300bc018826501ba52caa23c031003e04eaa22cdbb258e06baa21c12305d90d5e1ab8648a87f12a46624d138b6a344aa1cc31d1c0950d62fe82eaa53b4a7445354338cba384a94cc337284a4a6445347418e823442a17c75f0f4d508e22182b5284550a61c5837d0a9d07f60fe81ef0aa1508e132803329654f569ea87faa83b12cc62754198952332294fd29f0d15504e32493a58fae4abc3bd93a4a82317f423a540f9c6e11d2984d3090c954f2e32b93caa8171f5c3234d1b8c52346c3dc54058fae192a995c6ed0dc21f5c948932b0c8d500e6ba8478a7ff08bc2b453fda5220bc24a6c12d025625329fdc5291ab14fde2c087d6a7eb18d44f553f18a12331a9f7c05b04294fb600f8214a7d70b5414853e79a424a74a0346a98d5219229f2c3bb0acd4f7e29485c90b614f7606c8034a7b71cdc17653d58fb250929e9d29105d94f2e37687d72849) (ReplayFast.packedGroup 6 0x2d4657f8337244a2d44a988bc2a2ef53ec5858bf5a49a16fc2dc8bf4a2e710dca954b6b84062a025b4c249114d1ffeae68b07162629d45b48b6b066e18bc29485c90d161fe43fd87ff255e1dd43aa9407290a15a2897cbcb253a33ea758c3372a9122deac58cb2911345cc7589128909b22dc8f788891099400606695349ff3026caff496592ca2ebe2e08bae9fdf3fbc8bb900104da44ea7f7cfef04d209c47fc4fef9fde09ac8974bd9a44a57845ec54a9866e0c9aa22c04d25854f8e06680d505b94efe25e91d4a70b05ccad353138a3e13aa0d0c0dd03414b4e1278324a457140c8dbc9650b822ebc9a892d3264d25960c989649bff013c9614bafab7e2e96ae485e8967731342c68a9e92cb04044b246a58b8215420d0c0d305b9064e197834f1a12170431181930a0619f433081a104ce0b5c844931f051a0834105804513720994a5d94492586101493d8437270a0a4c35292c70b9e103c366851d0866160c9f18021269d068631185c1065e140c33e86610342075404484210b4a173c0618045086e4d84a5940c38d42030c13585cc8b4b4c4c9df80448343188c197833b0cf9064e1978d090b82188c2d281930cfa19840d082d7263e0a340229449288906860d084c7174a133c34785cf08422cec13585cd03de098a5d2c6ad175d068619781ad036250043c44193abea07540c985c11749064eafa81d50b8256fcafa85a50326068428084f102fe0d941ae8ce9236e0d3c6ff51b79676550ca54922b174d37fe43e84c71bfd07c630d81f12ac137fe870917d20de37fc8db55f58b4a0cbc68485c12c060b5c10595f5051948ae0ff82bf283a2cac127922a929f03444a756038b4a305c6dd85a5182e140468495b0a2d3093c9f34c17805e305a7c7d1691f1e08d48d455fb80b6153a2d2c32f1a12170431190892bf619f419d81d5098e022434784210b4a2cec138826d0b9e1734169826086770cec0d655ff86fa00d2afdd5fb03aa57fab00d4a9153557fe2e095ff264e58042a885572b7e14bc940835d2b825502b00c5c1264e15442ab85e90a5e4a04169835d045a5502affc5c106ca56fa259cb8d09662e9aafec41f0a5a0df42aa55fb9a1214042e085510aae14b494083b100b256c2799cf3320a23c0c0a8902ca1130b5c1484f339e663c5c0ab90889e67052c0a68f32abf30ec42968550abef0b5c14495f586d657ce1598264abe32d6c1018ae2978755349264bafaa8a1a3a5d2c2d72b7d1f2e957877b280e2ebc5e18b970f962e92af7d4bf008957b69968314aa7b140ca9e55eba43e54f2af4c6150cf9579e22f953c90db540466d484d90da2134aa488b68e631cc41754b5196a217245a74dff853e37faaf0d4250fc21d541a982692531576e15b822c9a13576c68485c12bc2014c107852f0a9d37fe1908dfeabcb0aec2f055df96fa162c5b855cfab9e2dba8d6c33706a9463eaef9548a2d73e548c791ad0dca45aaaedc0ab1a121704aed85569f130f5c7c455e3863a4752af0cd091681499e280846702e6499cad7d55b09d9499e28095af09d2106c0b99266abbf39c43a855dd8fae4abca038b78abb70a04adf529d849e4a72aecc63f2b8e187a5c8c5970b1a2e42916c20327cd33aeae78c9b18322bd49168ceaabaf117cad755d58406501aae9c3152ba3046c30f532f81a20d32592d311164a4cbaae7cd0b049e2f72357c3370d5d342668495caab9b2c9c5b4858f14e9571e17395c6ab5301b406c95a8ab9701543f255c981a2034c2f04b3b9676550aae3c2e90069571621d844e9a13342414080ab0b8256faae1cf1b093a3e2a426d1ef1099570615c822ca57f4afc02255bf889e10f42f452258c524892161c2a505854d8e31493629f0701947c14d0980aa34229d3c17309d94cbe60685c918152c96592932f25830cdc5ec521d991a102c66e4bd9a74e2f225eacbd90b922f52684c3310b82188c2a886130a5a4b02673cf79233a08d48b14adb8a06487c01a8131091d1e0e3c18af518ce163c684478395361e0c9b28adb0b1a339a3c1c7830ebe1cdc3ef921cab7333fcadc8cb4ab7b501c5d755bb981e2fe42598be0ab7312cc62955b7866e0c92653cc9d0a12329aadac9b70a1226b2ad9c0590275222619b8888822b044c08a861e9ed30ba41884f4f9e9e456411c8f68ab634b1c0d355af8a02139a94ed407066e4a72ad6c1df034d56ae428858d122556a6035834d061d569e23384e8a7ab0c74aa04f4f846e09047a75311a7aa4c42ad2c0ab05195066a0c8cb0aa87550cad24b3b967612cc2548b1a96772cec2568b18a83b507461b84ad1945569665289a9095e30e299ed33d05d54c1e104930690db47bc43655a3863a0c52ad0c5270b55567e598924cab3b18fc2bd559b8736566aa9bc019027654daa1ac7372869135e26b87e6ab370e5c61446b38a0e1acaac3d587195956664df84b11989565e678943fa87e32b26ffc1071bfd54b632c84f52a59544ea898542a6ef14c49bb5595ab2a2afaa60d4c11969565625b8954ab2712c44e355918b262b92ac6c5bd2b191aa631486a8ab1f4bb46e3558d84121b84ab7c76d25220bc417581230bf655bc2494e678b6a399aac5c4f919151c7638e8750ab1316f42da8b6aab0f13e46425585841234a2ac1c5d71fba24342f4522f8b0a164c56f4e678c8a48bc7335581896e)))) (q (q (ReplayFast.packedGroup 6 0x16ec64b48ed80c25222475c099012a0a1c42048d381320ac406f484588560dd41de46c187de231a0e7c1b9039d050e0e18844814f029c3608142919b055c0a89028917b13fc9bd48998a021c0a439c0eb00f9214610385bb0e8920362e28ec4900303a40a1803b271d0c9e17083268fff140c94446b1874e4c022b1d26526d9144e27d847a884b05340a58f36858b197417086a685074abc32e82e10d4e1bb4278944280bf214402f880d1241036e358864480bf2334489862b2b56017ca0540d9946a0a0a02fc8cd122623ac0678017004a1edc02f80d90b860b5c19688df0b8e234c48c85290b6e16b42d5824908160a2414688f716ee0a0c28092f681b3017c06d87b7119a244c43988d30b7e4e6c2e389190ffe226202fc7b7119a56ac48980d9019e01bc0368017117a017c16e88730582234c9da95a122ba469473a85bf2006171c2b186ed084a246202fc8cd2b56244c31586470fc21d543ee874b117a036c33f92af100201bc036806b00d2017c2e188ed0b8e246429485690ace087c31e8899121e0c6419a869306a60d541628235038e3e6478495c30862144c341490f8c36501c0ff82070aa2243a476c5c3119a56ac489862b0c8e1f843aa88bd0bd20afca3c84e291bf170c16b85e881b72334ad589130c56191c3ea9223124e036c06c806f00d623b448c85e10b925324864849d241523368f795a7119a164cac5928b121e237c493852b26024dac476838d11a6350c27c95a98fae1dec94155a780de01b42be928b0b8e249c3d1833500de01b4035863f061e186c18c53558b8a4d542aa55a180de01b48d991a50aca4572ac5c593121e55b62e09565874e3b12ab0c5752b810d0e0de8342aa9716d4ad055438b6a55b2a46c65f1b014e1627d948c9dab16d476a4ec38a024e1272dc5c51cb52f6632b8bd89b1713fc6c542198cc23b0c10c927b00894d76031935c867f06dc19f55358aca1f1c07742d5809a4a92167c2d5059e037aa98c4f50dc138ee72482e11c7553f602c9281026d53ee298926ca98f18d434a82bb275552ee94095b2a95b1704a54d5830da55216096940ca7d701641d852b781fe4cc237ad2b70dea50329eec2e1024a3a5269ac5dd1a69375e1578dd6a5b70d2406f52d9aaca46b2960d06f1eee053485752b585220a3c1678264a53f02ac9f5529d80aa01640d35001812e02548004f97812e026c2764f899bb63e147c48f96a457025c04a80cd2b5947363078611024146de29683a50a9d44be7fc84eca00f57e42ab4f0d89e6531a684c0d527b91f260ab814b1e191abe61884f918410c3e31f857e83271f242e0830f264e082c3579351075a0e94281833103263424a9c831d200e122cad48adaa00f0cc40d88db99b721f3a5a8c45f08c64b1a187cd0903261f2419886af061e0c745a8820b041a140ca9c95a92bd50c3e0c9830f063a56a2187c1930f920cc435795390b82342428183a51cb60eb401a8131035e06c408b831d061e03743e7430f869a08b41874e5b8a5e082c2a84c6193721e0c2bd41fd83fa09923c1c5db04c91abe3e485c10d5e4c9c105820d26a20cc40c98d090c460c7496181670cfa0cc494095b30762009c0168501225e46dc69b46af83260c743e483311a12170431186af18c2083496191cc8d5f064c18e87c9066234242e084f10a02131c91581ff041a082c961929d225e0afc6fa929f200e550c3c186291cb6580435784b2a00f472c8b090071eee47548df842304720f9454c529f883e4ef40188dbb236d4a76915820b0662170494095b3236e44bc16c844ea4570cc463051b79b7256c264ad3bd008931862e089650f9714bc3524783ab721f2c3eb86490c963254315878318c22a6a897c28d129e099272dd5bb2bba350a5a8c5c1051e0a442aa82d10a5e09924ddd1511f2e08c48b64965851e0a4416882648fff14a472d47c992ca4d448db85c1264e07fc3ff819322e62d4467484b92a4e303c4dd912f0f91463e19b929f280d45de27a8c2a9a370c0430f4ceb849e09ca60cd143201209b48c04bf5a5b23cac96d8efe8f932cdc58387c916a526ee60c8b6f15ea2f74ae782c1040626ecaea4bdb849e5754210d12d0b59030e2e780c308412d7617094a8884b10942d54aef8406463a3ffc193236e2bbc9a887ff22e6170499381ff16a22d746758b6e96bb54a4a7e8d2895df1ffc8db922b0b822f6c67f952916ba2bbc22f84930a9e155c099954a97b71ffc8db8b5d19fe54a4577917316a12f6632e865917b52bbe67494fd1a2e18ac57782031a51213632e87448fff46dc0c985c10ffe4d4499381ff22e621345a8ca692bad21364268c0f225e2d6a426c6571a8618a43eb92af109a501c53c8d17164b2ee427a8b9e94f316fc2dc8ba0909b350c3eb92af280e2bfa3ffc1930ffe21348db819324561704af38d430fae4abc5928b5117b229e42ab8b9183fe501a5a8d4fb17e92c965a88b0a909b064c42687ff8ffe303caf8912e909b46dc1d683a5032648ac2e08d430faa1f849118755109a45cc5c88e3508be575c276850702e64d8c95a80350a5e4b046a187d7255e2c94aef94ad280d2e466a187e10eaa1f5c36b92af22ee2d445ec8a79066e0d4c53fd40704d2229a53ccb91150e2a1453c8a7f0b72346a5eccd430fae4abc94e833717b2501a94ed54d17922ee45e38d1b1719) (ReplayFast.packedGroup 6 0x85479c8f4b1e423b9c7af81e504da10447a88343062e1cba208c67f05f61a4c78584111eb51e5e06a8019013200ac04b892b1266229495488c3045a217410a8207280e3c7c79d8f39255e0c8411b88668a2b05b406a8515126624e445292a9069a230c19b80d5003200ac116885d042a3d441198f3e8a2b05b477785610a2a162443080d500564aa41a6822d10ca211c4258f508a2b0354015892d1262228c954834d11820cdc1168f50882f446479c4411812e3c840dd809b1eae0dd4215802d0032127426885150f2e4e241de83d307ae0ecc7a941879e96169c7af416d8822105c0b681871e823bbc06a88b525520d3245ac09b120a24ec479849d1f22102c46d4411830e026c04b841109de183c30c857f05f2193c492416d9e82035c28f816c8ee30dd421583d708464c3c1df44179e823c92208cf4110ad05b60b68029265905b67778f1901363c541ba80971e0e10c426880951dbe15640b684170822108c45a94f11e2505b60df84310ee21dcc9c4933b078a0efc0b6849707ae3bcc78b90d51e2522d631b809b1e2a025476f802d0032108c78983b325720ed20c3cf41030e3d8a42bc0d70a3d061e31b864f2552061c45a889d1097006401582150132025c19b88c110ae212a45ac0190056085404c8097126222d44328857840e3d820c3c0190056085404b8099012a3bb47918f651e7e09b442b8187108d215e04c8f65012a3bb479f826d01aa03340148019046608f47a88f6b05fa0b749b9943b1e220a3c7968b7f066204d4780418781aa033404a809910ae212c42088eb0a760afc9b99603051e061c198881c9ec7025c04c88af125a00640158861042a081c79f8f619e3e0c8479d4f419e821b4a007c1bd0306003a7a0cf411d5624ec04d80991ec63dd42eb85a71ef536fe04a8f611dd64f146df4f6181ce03949e28f289e83175c17c857c9dd33ba479d82711ec13bbe77789249e4b035c2904eef812e3c9404a8eef01aa033400c809900564aa410a8f412c260a1c9b9943b051e3cc419881831066081c40e5613812a3bbc04c8f6704da4f8c420823d1ed955f6496858910c153c6016801911b60ed42058e3512094fde2c9820727ee50929edc5c30e054d36281832f29194bc632c85b709fa1bb28acced51b921ea42f893daa247199c6b8c59322450b3e19882ce9a5f2ee427b8a049a47283c27b8c009a3313f45024d15888e1c524d4c4e50a31254e2dd92309153542ca788b548d934bc456441918bf60baa0acc6230c4a32b41038abe825326b44a98129096e189464e412982b6056409189a9025604a445481910d91343618f82148d9319cc33a8d19036106461a786250c42188c65c8ac5040e55f46958d1d06b60d9469786c9032235c468a91591a451b2669382990c4618943108cb9158a081c68e821104ce05fc68680e7014a4d34364557d899e3862454c621063a37844548d2a935304ac4d44d198a1a3462167c2cf2af950aea15946ea95b16f4a56561187de3acab07c5251c49536e2da94da993f294c0968cb29353188431289a9024a28da4d9c4b71381254e64f89b312a5327e3108625193e32924d9c6230c422af409589b2957b164c66249538c4218944a98abd096e2b3ab06c5db256d582e2ed85e8993f188c3128c9f0b262af27cbcf970a3156d6ada89c686570b84127832a9b3f081c6cf56098b8257c42f45477aa7e51dab03c0ab0521581627d9262ac07197491e55ff8c4a291e1988a46aba70c54ae9932ca95b0824918485b803a216a8aec1650f35448e10392309baf017ca564c158b8a15425bec4491bad2c3e5878c15049e2df27b8d1231ee23d1a891d123046a08c489e5123a24608ec8ae55f9847a08bc7ae53078c5216f498355f58c4a198427f867cabe3527c486929aabd719dc33d828c924f140c49355e780a61f92580cb01040e2982af0d5ef06fa0112aefc6291b911fae27984550a4e0e6c9b6840b0fd5577602c848c9cb3116472c405180a21f92aebc5030925573604c82b5256d3f260c481811f9156ee0f0825e922310cc48855b981c601f28b1c2b504c945661908baca23f10e41e750cfa19e450c8ce822f22c5433e867823d04664562867d133046e447a7efc39526d93f3e7e7818503023f7a7e7cfcf0312433a81cd0391f6156c6ad88fa4a0a3007c042503d9f6a40f40c19050a07341340c19038ab6340cc0c1904287ab3ebc7d28fb10866078c1b883d52a69522601e9488ab5b090403f52dda5ba05740a890aeab5708b417f81f6ab533d1c1ee9148ab4f045409a55a1865e06b2ac5c151205d544e2648176a91308ec03c5479a9ea13b2a2bc2390ac21a721e4c3ef0791510e1ba842b077d502e01c807aa76b01dc782538f80364e3a3e4c8cd0f923bf29c9d34b0f613f2e048808f1f953fe62a58ff8a71f00c41d94ad781f62b5a9bdc04d042a083c92fc5c50a9d012e025813a887f10fc1c181688e57157c92f87090e5616629b5cd0f077e003600680130f851c7e6088a550392271a2e8c71f0ba106a62e181a8a46348c42f69512a46348c43235265825a13eca09502981d64bac03e4ff980b6085a784c52b2a664d4496a805b2a3208a41074e758c3213a4276838b2ab522663308898924f487c24647fd8e961ff2490c32d28ad246602d8ff8922712a4ad48d42921f0a5c9c948f79a06)) (q (ReplayFast.packedGroup 6 0x8fc1198f4c9057116424f48298b762c5a413c5bb0dd9207607c8088902735f41d7480380b2043c09d47c5803200ac3e247978b6e54b2355c52b0bae3f7431d86ab0af11e2647084a911e11cc622984a908e91bc6096960485bb025404b81a7103a2104730885e8497382481e400f8f12003c4118095012e38d439881a705b9003e00786f1003200a40bf81350f12065471a88fb049624720cac09b012a025c0ca885521a606247e9400f801e1e243cb88031d6a025404b81a7024624f444e887705c223649314803900612c441547978de238d43c4800f012a025c4098797034e20b441b88270cb616dc69494cb03fe54cc41a47978f12003c0148019024604d449e879690271e2404a80971026069c49e8123001e1e5e3cb93d29027003c419859310391bc63c4800f012a00a400c80970276069c40586f1100620a425b94128de30064014813b10721e2404a8097034e202c0078e2310aa2194409891d0cb2168c37686f124c61b843eb875f05c24a44a50888e90cb025c3c48095003200a409d81a7101640f40078641098120e641c800f0f120064014813b012a025c0d3880b123a219440184b71051219642a8e230b8219642d186f124c61b843af85fd05c24a4417881ff0aae0e3423c888e90ab026c04a8097032a40ea41cc789012a025c00c80290276069c405800f1072239446885b727a520e6a09800e902b04949e94813902612dc47148098cb6197444a4789902a1e24404882391aa13d447d4815819a077c7138796901303340ef8e270056006410788091d6a003c40a8e6b1042164c3a288a290431d1442348159d6a54cc42a800f0b1a080c3a288a49013003c42085930b1a21e4a99887a900f025404c89348f8b083ca99479791b221fa3c4ce4d0a0200a471a80cd0f12077a007c00f12491e2619795368e6338d4014801902751bee20585b7244e1352355c6c126a1075e06b809b012e4c4a007c00f01ae00b40eb8168882308e4120905e83af035c016800f03ae49b216ed385291620a20ebc1d7001d0936136826b20ad075e1fa86ca8213184430d857880730b8496c400f801e035406680950052006404c802b012e2494954863910aa08e401c81091d024dcc147864f042a50ec508813503ae227412682dd10164174ad890430642200c830815105f6409a16ec855047218e495480cd01aa00e40848e812876284400c8029026a4dcc94a802b01320254147821503ae0934943889d012e38d425d879710ce05941ef88ca849b025c8658e2f2066055c40141d781aa00ac37d822c8213215495480cd01aa0b7411f824100c2026c04a808b003202640158097041e1044899913921ae44dc7f49127045a0bf417c842b06ea0f7c0718559211e44d41df81bb053e1aaa01cc855047e090431c92a901aa033400c80990056025c327803902120b74107841121ae449c17c83212269042631c864f048208e4066833103ae042413f824d048220c400c8029026a20440e48125208d093606681d7003200a409a8095012e208c40481252b62411c17e88cc821303340eb8019005204d411f8095012e04244118809024a39dc8184109847e20c400c8029026a20440e48125208100e611f8241019a00a400c80390662221c403813503ae20840e48125208e09fc8204039847e090403080d5019a026c04a808b00320264015809705ba083c20890d7226e3fa4893913905fa0be4215837501c600e48479135115a06ec0848869053e093498a46c581ae13ae71a851888230354066801900560b7410781878472090411f911c82db10ac752400f81aa00ac0b6800f045a1b1449987c502da003c40a86c512662184457893b00560354116809b012a026404b892b10ca093c11b95f911b622047ab8411081657ac71381871ea220e448287310d2613aa362c5c100520064954863926ce4a549e286c5012a00a400c802b012e069c49e87890276122c2ab48938ac23e3240ac00f01aa0334014801911264aa431c936705ba50ec49e86c5826a1b1441a88c3102a049446046c5803200a409a802b01aa08b436289310f2d24f61988a10926302540148019012e4ae409d81a70d8a20c2496c5b72949224e457892d063a218415f800f125a231406a8931126600ac1168097127a457c86f82330642224ca03493d8aba15842f3916490730cc4a9c46c5812a025c36292c510cd1f1606680950032025c92887c5034e20e443385611c5e56c40c08939830a3f6a498c00f126600ac06a822d019a025400c8099012e24ac92887c51c46069c41c492d801e24cc49d802b01aa08b406680190132389c4578881049e493c495400f82da4dfc295830f001e1bee2f3937e801f4d9c31f862301aa033404a80290132025c2e093512a66175c0ff8e312bd6389c146834d0cde0cc4398864f0df60bd46df92711b425484007473181aa0d3404a88af127a231441c82e1066e4f0477681830e61003e4058f011dfa3b7477d8ef7001e3bd2495cf670ac23d2a460c1c91ded22d698b900490cf3f4481c48659eda15847a6485d9dd2217477282691dd52176135826d1e79212e198828c904b17042f44797903a20d42c788248a2b18449ca43179f4614f47d7416da6ce14540b68eef0f2e0c5cabe44118132025c7a583211e410c5e2ae85610cfe035404a8019013200ac04b8eab045a) (q (ReplayFast.packedGroup 6 0x3ed49688faf06e23eac2679251062e007417e8f9d09362b2cae087c31f752b2e2a98aca923b3ee4267891d1f45345615c8d148e570fdc828924287b70fdc14243c1882a1c243b2849b07810e7e7d28fb901ee0f6c7dd839f1f521074044924f1f460f4c02782330e550e7e1cf8fb11f7208dc07b8089099e0f4c1f988e59f461cae18b872a87b73e947dc80f711ca3ea41cf8fb11aee022426783f3062e2d04495439f9f7208dc56b8fb525a23ebc1b883db0ac20a5c07b924f099e00dc7d1831703c60e7a6bec3d307ca0f2c1bd8fae9aef111c07b806901324e723f8c00f0ac2157c7d887f11f75356e004800b259d3536113870524950b0e21782c299cf06d46734bfb97f63e72699c29504d20b22695c1192ba1339e7ce81b717f70c247d64b7f9f6610fc7d84b3985f63eaa58bc3d301c203fc07d83f51f423b747da8fb902ba56b2573c50f1f492ad60078fb894df01a407c80de949705fc0ba4a3381220a7c9c649ef852e0a747d494d11f4d1fbe21e87ee8d9f0e0c36749ab870236aa4b1c06d1a92351ca4480791f4600dc0f6803f006a0e047d749499f5624fe17e8f9c926b3e74499cdcb1f3d24c62b08fb892573e9c7d18fa9050e09a411e8a6e923b08f4482cfa911cb4e1c7d548e385fa3eaa3e1c55d1f5e0c5c1eb8d9d296e166212bc2a104ad143e17c8faa84bb1b0c7d841e181224d020e8c0fb03c20f4c0e841e183c203b42678fa083c33ee415284330aca23443e187c10baa1c9c07d8069057e4dac16683391f5a143c0f08fb72a6a10ec1ba8db104ba3eca468c2371f711f0e2b2843327124fa41df801301dd09767d48fa7053a097476e80eb12220f648b98fae84bb10dc7d48fa7053a079c2b282230e12171c10d809b00d203ec0268fb904ba0af406f425d8eca159421987c31f6e09747d092591f6a125c1ed83c284bb03b40dc825c8f870a540f38561046e088c3848739086610ec468450f852e08dc2af81e104461c243b2843504ba17540dc850f1f420f0c7d8859b87ee47b20f0c1e103ce57cc7d3425d8abe08dc12e809100163e9c2cd82b304ce098212ec29700ca1f0c97181e103ce099c12e8fa68d93157c00086c88c9b07140de8fb709ca3e7a000c0010016193246cc06f1f72003c2ed8b8291ab3e746e292fc91a31594466ca4b0ba9230e219923f1f7523067dc8233083a3e8a39ec73d064d228eaa48d9b2a3d225606f888f887627aa1dac659076921fe2de85bb167121ee25b8cac90f344047958155210d21de07493d690d321a413682691f8121a67de826b211d21965fd812d14251e364a689aa8d6f1adc092812b13dd1ade4b1812d127d0ed632d865d177d07e607687d2833f00cc0fc86a50769005e0cf801705b20b5c35b887707ea21a235bc5e70d6e005c302860105b20b4416b8579045a007443b419f833e0b5c3c68625009621923c0c4472ac215d401981688d6f005c16b887b0d6e0b6416b878115ae2196310831d083a228c74188951c091e3600b82d710f51ade3008609062a188416b831c814b04149ae40178c420b5c18e80a5002e067c31282d72ac6228c44a831f9d0606263108625098102964328017007a188431282d704ce062418e831f01c63a2c11f95b90d6e4ea4052817f0272228c460815b1d05062643286210c4a0b6416b8267063a0c7c3c6817f031204e445141899ab61e340bf818903ba378200bc2d7278a005a18fc621063a356a00bc2d105ae005c07480e31baa50c46a6427b80b60ed2012c0590279005e2f386050c02005c2bd857900da10e413d401790ca179c311862105a2005c0368df5045a386470d803311860f34706855d1199005e18f88650bce0b4416b888f286209e443c887f1186009400b8b7690ff0f3443f8eb31db238e472b8ebf06e21f1e21987ad0aca1f1a43fc6230c4221fc466cc5f1546164c62a48c3889609ea447c6230c4a386470d8dfb1c16157c11c8ae715860e6c55a431f90ca179c31186050c02189416883af07de15e418f822d27de386470d8e0d1bf60a9411c8910863f188c312801d063d1b26152823929a509ee311867505b2170c69b94d7012a387a0cfc62105ae0c74364888f00360b6413d80e901c637840cf8d5a84f7008c0148d3708521b240878da90222370c0dd808f111e040c33986750c4a0b6416882d703be37840a888c3027206b413d8e45069a177474782a126b9230e300860906251b2644782d70c420c744518623272e38143648e8311830b5c310831d10ca3a2c11f88c102ae4f146f048c18c46255c4a8853d07f639ea451c621063a360a364c2d70d9122560ac81288d93188c9cb86210d920564a1c488f80360b6416b887682b3188c3108159095233c41038ae28d93188c09486c91aed221e223816890ff21fc2af85611d8121fe71e855d1c5921de927887a90cb21dc43f88651d663aa41ed83df1d5a2b5c699486587a6219243fc3d305b20a1243bc62105ae0c7443b83e51d1521de16b887710f7188418e8d2a90f300cc00f8e2a90ef0f4c40e4869803e227a432c6230c4a0eba42fc2a11b6521564a4812b146520e67a78ce6906f43cc7938f36906b07c4108483381ea5712416c23304723d2220bc955152207244f0436181fe0d840ef4411a0da1044782823520c5104620882371df1061e7b8882d030e105a416cf71047a) (ReplayFast.packedGroup 6 0x7ae0628fb100e63e740118029085210cc2188fbb1f6e0ae495b837901be0ba407d81211dba119c08581ea867f143c1a18fb8819701cc7ce808f0376040c14f8063282a032c6ae9323126e0c8436d817f067e0d3c0ed8fa086873eb40b080c51f6201cc7ce80230052166415c869b068610a406f80ff13de03ec7d086b51dba4ce436a434380e603140b0859905721a6c2b78f9d0376023c7d88063053e040c018801b004600a46a48d47282a1a0c065926902863edc22483430cfe148423395d886870d0c371c9b91f4d16668e681090af21864090457782a23e82062c439006249b403983d30aee49a435d83f71dba16647d486e31b8a0fc40628fae8dc703b4ad68fb88d9f0fd41f78dc51f7251047d74221846a21cc00282208aef01cc7ce86e31f5a1b3c06381c3036a06ec2cc8fb71f423e7c7d4839f023a047c76e85771f4a08d414f80311a92351c0b4855914b208947dd87090e7223322bbc2b70aed1b3e0398f9d02061b3a371c0731f3a040c0e086cfa7b21b3c76e83f51b89000611c80010f7d1b3e1cf83f91b663e822ccc0731f3a040c0188599055e0aac15682a91f763e947d68fa724da0fd47dc855f1cf220f41fb86e31dba371457e46c98e0a39e22ccc029081115de0398f9d005e35246a381c303763edc7cf8bb1023a15dc11641cb9dba03165ba8fb881731bcc06587190dde4fa40f3872f04420b0436d4073806201cc7dd80c50e52072c0398fbb05723e9405c82b51f4e006c06882af1f5203be20a8235123902e60e580731f760ae47d28065022e3e7c15d8fad056a3e9c19082af1f5203b405c80dd011e0a7c08180310e024fa49918b7f271903160e580731f760ae47d282b51f4e079c1578fa901da0aec7d680dd022e3e7c08d8119053e35246a3855914b23ec47dc82371a9a03141114073839616647d482a905563e9c7d286c90e0201cc2ac9337118236ac76e40738d921c040e585991f520aac7d28065022e3e7c1568fad05523e9c19081e70172023c14f87171aba1b3c7d8856501de230476e807312ed1b3e0e580dd006205a2364c1171f3e072c2cc8fa9055a3eb41548fa706420aac7d281e70172037414f810300624e7c991825b02e2169c58b45998b32238c7d2459991a203b405c81cb022e3e7c047829f0b323edc21a8a6f1dba2f441cf8fa100ca03b4a0a934b03c23e9c15987b11f591b063648fb88b3303b414f8031003600bc3b98433085e1c5c7d88fb30ab2227c36086cf07a63ebc76e8fb916ea239435e934b0e260b246e785988ee7019407680b90396045c7cf808f053e50549a5883d0ee63eb45378edd073e1ec47d04a6f8172045c7cf808f053e072c06e803114de3ec42b287be94df05a4936855907a6534a3b9c0dd01a20acc7d381e701de17847d840b98396037406881171f3e0a7c01180290172031c0df81b3037a3edc7d08fad11fa0e7c6e682b71f763b747d48fa5046a17847d8891107a657122f0c7f11f7114465378fb88397072c59c8fac8397045c7cf8103005e14440e5933b0bc2112422187731f6d17860e5933b0a221a6c08b8f9f11c63e9408d8119005200bc6a48d470bc2156452c8fb11f7229bc3838d4d837a0a7c0818031064207845bfc17108562c5e26494b31f6529be11b82391f5229bc76e45e18a22045c7cf81cb284e00bc13285e11f4e19fc1a147739f66374c19087068e53221c7d841cb8062046408d85110d76045c7cf81bd011e0a7c4718fa500ca1a6c3418029004610a406f87731f6e1ca407f837901f63e847d481cb1db91dce6a48d4708623ec40808a5924ae2c5c7d4469b804600a407093308a23045c7cf81bd004600a40178fbb0d36038406f8439087610dc7d88fb71f661a1c26885110ee61a04383c2651f4d144621d8fb7086e3ecc26880bd0e0e144234dcfbb0d36045c7cf808f053e06f44718fa500ca1c5ca0a883d16fe2f462af8fb896ff238c7d2802f04ca39e47d34717886610bc5bf469b8c7e15647dd81171f3e06f419a88e31f4a0194047811b02320a7c0818031003600bc6a48d470c3e14ac1328fa703ce0c8438b872f04b6099c2d38fb31a9a1a0c0f0933b02e2084c2648fa324ba08147db869b0d0e2f426a6c0310852106a38bc08f053e040c38b939f267635740b88433085e13247d8927b1f6515de2b885770c3d27be07f810101f63e847d48edd02a20f7cad6459b805e08b20a3c14724d6211214fc9ef052600bc1328fa7053e166a4f7cfa500460a947dd843d13dd24d60e181bf1269126e9968f9c858f0a9424e85651a99042e33f8fa1036a03347d481511f560be47d6849b02163ee2001c151036a040c0018daf14960b1a499cfad03823e740de893290e708d44394d1b85d2046c68d4dd5888e0abc55a8a6e9b870abc998407b81d2057403d4dbf81f602226d9c1531f6936ae11c8fb88feb0f4c1ff8fb90fea3eba364c239054a1b226d4cded04c936762ba83f5223d03b607680eb1f420e7c76e4d8385360b326bbc433085e3ec47d983c387ea1b0a1a0c49d0785042e07483510482042c1a049018bce3ea23f8c06f001e037c6d88293056e0ab47d38fa51f52079c3f882230e121ce448085a728ca3eca565c44b28b924769278edc8f87003c24d859b8a1e3eb224dc299054e3ea47dd8101087a51721cfc91d0b363ec41cf8fb915ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c7db834112910cfe0418fbb02f63b74152831729ae3e9c0779337264a1ad419f8fb108660a7a19fc17b1dba35f40bd8edd00fe01f401f80cb1f5e37141bd83f107950c5e152800f02f63b7406e842904420a7c163c4091f610a7e1ef869c844305ec0774083801e020a0f5c17b1dba08e411f8fa51bea3e8a0e8d3870aed05ee0348fb9001e05ec7dd81eb01f607447d482af0bb2037a0e8c0fb03d615640e88fb102f63eec7dc800f00d2008c21e92d101be3ebc15c82b507ae3e947d38ad7046e3ed41e0849a83d703ec7dc822102f63eec007806903d6020c7d441eb9f4a05ec7dd8fb9001e01a49988fb9046e07447d8856102f63eec1cf8fa1056a0aec7d38fad03d64cda112c04f249d08860bd8fbb2b8200749fc41d181f605ec7dd8dd51f52111c7dc800f073e3e8403480df05260ae415a82bb1f4a3e9c7d6823703ce07442ac822303d74fa439387b082f73ee40bd85590aba3ec40e8c0fb0e5505ee7dc817b25a22b5c7da81eb1f4a07447d1823307a907460bd8fb108663ee49688faf07ae0dc41df8763107a36fc0f58fa501f601a40e88fa904423e9c46093368443112ca6b41eb83d624546df817b1f6210cc7dc92d11f5e0f5c1b883bf0eca03ec033800f073e3e846fe8fa70542339c20980ed15963ea20f5c17b1f72171c0078069004615f40f5804d03da00d4298863f0af107ae2e3817b0afa36fc96880fb00d2154c0f5844b11a507ae7dc92d1062e36fc07d800f159624aa0bdc0fb07b505ce0f18f9e82e3070c0e28bfa82a70404a2e4003828a339c7d480ed0046143c7d6835102a63eac17e82ff05ea3e744b180031bf1054e7d68fa7012e3e7c1908846828b05444a44143852e4f349f48220821b3e740e088d482170fec22740ef818a3b72065c023265903160748fa101da241205cc06d11a63e9c35e934b0d6a1da4030800f01be517415c82b71f523eec7d680ed048210bc6618d830672217a041c1011b8501ce7d08edd010601cc4804083956a020c157837880e701b403940839f423b747d480830852037c3ce8fa5021610a428f4083857201ce3ce8fa4804700c40628fb101723e7c0118429086210ac0a28fb68047020c7d280cb1f6e03147d8802301da050c7d480dd055e0aa428c8fbb1f4e159473c932103d5008e0398f9d01963edc05c8f9f004600a407781b503823e847d68b8301a2037428f8519069205cc0ee40ef818a3ec40418fa501963edc07781531f7604342248931053e020c7d280290a221efa0a9c0ef01063e940658fb701723e7c0628fb1053e008c2b281710f7e23440bd8fa881df032c7db80b91f3e00c406e80ef012605160a98fb281df05147d480d101063e940398f9d00c60a7c00d938d27d208947dd82b501de3e9a112c0c51f620a7c2b288d1044905160418fa5018a3ec40398f9d00c60a7c15782a91f763e9c2b2809125d239e2041c0cb1f6e05141588fa705723eec048829f05563ea407680731f3a018c15b8fad0382104c041952f03d702e47cf80c51f62132427286811f65078e22089a882e3032c7db80b91f3e00c40498fb30882054e27294b2828b032c7db814301723e7c0398f9d053e040c0118029170610ec7d080df036a03ec76e81510a3213947d980930dfd050e011802901c20dba065c0cb1f4a050c15b80731f3a070c0628fb1093a0a7c0818145279e02443714145805e05120a1c0cb1f4a00bc0a180ed1f520aac0a2c33f0ab208b20a1cfad018a3ec408180731f3a050c9ad80cb1f4a070c24e8063053e4f3c5198fa705620432065c0cb1f5203147d881451f7615940a980731f3a070c24e829f02060cfc6ad93ce82a703147d880731f3a040c1548fa70d92050a0a2c0cb1f5201cc7ce81c3018a3ec424e829f02060abc34d93cf021b00bc0488706819701cc7ce81c3018a3ec424e8063053e040c00d80ed01963b741cf8fa1021a3eec0b881450826054c3b28fb50fea4b0a0b8c02f0122458c7d3410d81da01cc7ce81c3018a3ec424e829f001b1594468800c819703b40398f9d038603147d8849d053e08d4498800d9a1e00341e240b9819602e40f5807302c247340628fb1021a10ac7d988c30afd043604781eb1f4a01cc7ce81bb01963ea407680b90ab20a7c46887be819705c47dd802300520abc0868171087a3eea05ccfa9017207ac7d280731f3a008c01481e31f52032c7d680ed02e23eec0398f9d0376023c0628fb1053e040c0118029279e12747db86c711f9032e05c80ed03d63e9401782c701961c1a163c0731f3a008c01481e38852037c07d80ff1dba1e747d040b981da05c47dd81eb1f4a01cc7ce81bb018a3ec414f81030062037415d82b51f5a3e9c19080b916fe032a0b8c1711f5203b40f14171868603740628fb103d63e940398f9d0376040c15482ad1f4e3eb40f38321058e1eb47db8701264629ac0b841e3818a3ec421980731f3a06ec14f808f00c6104c3b29415107a07ac7d2856502064d743df822711a2004c0f18fa9077e3e8c1e980770d5a3b721a1c0c51f6210cc0f58fa50aca01cc7ce81bb011e0a7c081802300520cfc9e787bf093a23447db83791f510cfe0628fb100e63e7408180230052038406f843b086e3edc3d28fb283d700bc19f81eb01da4dc47d441eb82c207ac1a182b1056e0aac7d38fad01963ea21a1c33f0b35) (ReplayFast.packedGroup 6 0x15d47dd8d771f6a37141f3844d12a1008e0658f9d000205ec219843101fe3eec0398fb6802705ec76e8009018a3ea2004c101000100160028fa50a1e0022002c0cb1f3a00040bd8edd004e008c0658f9d0002020c00281b5002500160358fa90046032c7ce800101c2034c0bd8edd00c21dac9c692e11f061ad49f4800500fe088c1e983bb0ab20f3c7d8408381963e7400080e102f63b7405f92fc80d7008c0658f9d000203840bd8edd01fa3e840da92fc8047000406980d1019a1442004c0cb1f3a3eb40e0800101c2033c0bd8edd004601ac7d280830122024c0048fa71f6607d405c8faf12323e8c07f81011f423ea40a893d925f6522205cc001017204047d440b98106024c7d980911f4e0004070817b1dba02e435e934b1f7209041648267274102e60bd81ca8107032c7ce81c1000203840bd8edd00c21dac9c686f926b6032c7ce81c1000205ec76e802301fe04047d08fa90daa0d447cf8a4b10ed01be0f689aa80d7032c7ce8fad03820004070817b1dba01ac6d5931a80d7032c7ce800102f63b74013c151002703fc7d0400d87a61b0a000c027001a3ec4037800100263e9414b817b1dba08d40768061087201ac7dc800f01be0ad47d3809101064e340f093cd0ab22dd49238fae810701ac0068fb100de10e47dc800f01be0aec499406b810600347d880ef00d63ecc7dd800d1f6210e40378083017602e46d88fa70b4e004c7d2802700020a5c0bd8edd046a1c6c99b40bb80d63ecc04980bb001a3ec404180ef8ab2447a05dc0270002004c7d2829702f63b7411a80ed0f7d02e67d68439038a3edc36c86d30a3d020e7dd800d1f6210e4013800100263e9414b817b1dba08d407683d302861b047dc87270f82157c3f88d830baa0ce47d6406b802600347d880011f7601ac7d680271f4a05ec76e80ed01060f4c360864d24f5020e006825c80d700347d88439004e05ec76e800100263e9411a85e0804f00347d8806f0002004c7d2829702f63b7411a80ed0852032c013810d1b8a3eb46d88fa700d6020c7dd92471f5e00fc03c86b51f724c942af9336810700347d8806f00d63eec2178fb3085200040098fa5052e03b40bd8edd046a032c013810d1f5a36c47d38559266e1b0c99286b50d9d01ae0358fb70002004c7d2829701da05ec76e82350196009c0868fad001a3ec40378ab511f901ae00080131f4a0a5c076817b1dba08d40658027021a3eb40068fb100de10d42168fbb1f660aec9af4027801a3ec40378d771f76009c7db842d1f660fd49af85db1b11009e6bb8fbb01963e740068fb102f60fd403988d91ba100360118027018e0032013c0131f4a24c40bd8edd000208d414b80ed053e3ee2006d32d0002004c7d2829702f63b7411a80ed1f3a3eac0138559001a3eec7dc829f0f6a10c47d98fb700e649540f184e106c206bc0ec400d804e15640bd8edd0002004c7d28f9d052e08d40768911086600348f781e1093a3e9c7db843b0a3e36c436940278002004c7d2829702f63b7411a80ed004e3eec2b28433122a1efa013cf9d0002004c7d2829702f63b7411a80ed1f7210f42b083df122a243c3da87b31f663edc03980271f4e4cdc99286b500fe2dd46e2810b1f5d009eae680272ab5004e035800102f63b7404180c505260ae47dd82b11f4e0adc7d680b901ba03b405d80130e461ec41668fa1069e4f12009c09101da05ec76e80610e221d5c3b4876b0ba607140de867f067a3edc7cf851d04b64dd426480130f5e3eca05dc29305723eec1588fa7056e3eb405c817b1dba03b4219842f086a3ec47d98fb707de3ee47d78b750d6a1af49a587b1059a3e841a792ab02fe02ec0b940b982f63b7407683d3012201842d38fb322e63ebc01f807d0d6a3eac17e8f9d03821dac21994651f61020e03582b11f4e0ae47dd800101da05ec76e8fb90482020c7d187d31a66169c3938fb3279a45cc5ba8fae810700040358fb902f63b74120829301ba01b4076802303da020c48c8faf16ea1af49a582c904ce4b5420d408383da00040bd8edd048201ac1588fa705723eec14980dd01aa01b40118fb30b4e02e45ba8faf00b600d41bd8fb107be2a92035c06d26be3ecc041806b1f6103161208fb8810701b421c808280d701b40358fb70876020e55a80de80d701b47dc800102f63b7400780df087a3eec2ae829b126a1ed2000cfa900023ee201ec5a704ad00060bd8edd001e00042ac81eb00d63e940a98df504423e8c01e84391f6215741ef8fbb00fa110c22486b51f663edc3ad88451f56127449f406b8002003c2af85611f763ec4157828a800305ec76e800100da3e9411c885902f63b74000806f00da3e9411c806b0a2a18fc18a806b1f3a05ec76e81d110090006007817b1dba008c6a48d47000208e411f8fa51f463eaca2e81ed05fe10a417a80c513563ebc21c8fb116e605149c38fa08003020c7dd800f02f63b7416381711f4a15f4152831729ae037c7d380ef055a024499b8fad27d24c9435a833f00fe032c7ce8dc5038235dc000433f82f63b741f283e71f5e3ed46988d771bbe3eda0b8c00f28ba10a419f8fb1086e10ec3e18fb31f6e05ec76e809307be05c4062938a867f0aac0078408858f003c19f8fa502a60aac6fa8fa304420d04163434383ee08b21a0c17b1dba0f7c01e8429177a01f47d986b50882)) (q (ReplayFast.packedGroup 6 0x37020a3c49d028d0a7e14f911281fb487c24940ed81fa03b2215c42b216a10b485c442b886210ac85f416fa64605ba461c6610c3e23062338465006921e6026924f01a237a496881ed10f215bc9bd48799182013492780d110f237a2460c04d249e03446f492d103da15c49bd487983da4dfc10a4877809a0852029c053042921ce32b865d17b921b6ae18f9890d313ec09693468887110c20d485f81d609049758b748a8b1494103854490b3531467948559af21912422c84513d216144f248458b12164c52d484384062a22126c24d000120f641e81a680f300ec074815700f120f693a92ee905b12e462847738b8a1dcc72d8ebc835f13e41cd947b035d207e22092c9006252fa40bc6110c3615ea40ad58916c616e46814805840e3c742c4950c8feb161c2928fde8fe3141c91d45458b1215123e9c5890d911f0e1988a528edf4a54252876e86ab0cdc1aa47c1943e16344ec47bf8a461f323dac31d22011ece50287af824a25ca3d6c9fd024a25b2209c2d508251e7604a828686ab0d5440b94248f1f08b46fe82ab050d1dce3b9854e8f1b25343c6812514711dde3bb85930b2e2f8a3bbd4f715251dce69e820d0aad1dbe9518e508e7f049439f47698cba47ca0a2c12509f605142fe92628ecf414c77b8241208d1d8e829842521151d6e1708757840e1b223a9c4fb025a384a39fc1c900711ce625b8c6a8e5f16d464c472ba4ca27fa394ca09025a2eaa1edc31d07b51c8e6068a510392270a38fc18123591c6e71b82ee8e33184430486170c3a36a238bc61b0c22185c30e8ded18c11c4630d86110af60c0c34b470982ea13b224fc4590a12127a287c5bb0a1d0a6e281829a839f00fc0e74707865e5492382c5b919d51bfe27a8e588df3164c6cf469d805e1a7234dc32f253d181634d86d28563181415840c3a63e030a379c1f31ff11b8e071940a83530b5c0d446838b861a0a305c4ff1a7117360468fca85ab03d45e942198c26182c2bc83f70af6197c3018661277a0114184851b0d460ee43668219137217342d383f50d1e5084269406980d20b5236dc5c32bed1b5619692b48d9f170c4b246c98b6a55aa363c5bb1fa91b0631694b48d3b006c933433b8cde0cea13ac5bd04e91a6e9459582858701941614683865a4222173c2e72a091a062c894588c9b0dec1c284928be7084410a81ef2bd5178607893488bab015c95245d3838a1a1c5eb459b8bb20f1c9bf42b18c1a186c30982b08b3304cc09893768aef0dec98e45418b0a317229ac5c32bfd14861168df50a5e154228bc5d72735144e28b89ea86f3170c16b8379211113769cc875309b9144609195708a1f13e46b34127824e036a272c62325f11386a71881e81c30cb407044db825a144a24dc61d05ce05d4897447ba06a0e34a3787d705061f52204c5431cfa1022223c5b50b7a2c42219c63d2bd9109e29982648827458c143409d813a21a47df440985c20bba203d4af1b310f6e1898315056e0d0a1eac525035d0c96192869883ef07dcae043cf840e0f0637586690e8e1cdc1e043cb8b7a08243d083c5a55e0f060c88542877f35e46a1439f96a2069a1c5d28f00110de610882150b864cd21b8c4530c5a036a1b7c4490a3d0da634984492bc90d9e30d82e905ce3af49804361828614d4946924086830b8499e432586d20d9c5be8696862f0c5c1928ab2813b0274434908d04e2427a19fc09d04d6222219ec38724d90c96560831707262a8218bd37d15810bfe42a812d024a2692164c4fb2765073e1f181cf27a201ea0b6c09302d905f60f3817d0e5d0b1e06681dc85731b842f98540855f16b439f8324854b16ec2db8d0480e70cb4039429f9fce108c884429b999a323414d829f19fe12ec629429f99fa295427f84f1094a0a7c1528cdd0816116467c82af09b605945e642b1870e0f32157c3bb0f1e1d9c57280770b1e0faa152c4a5137a56d44e884591cb21dbc953429f99fa121c27f84f10cee16dc762921d19e60e5421385270eee1db47ef859515c90a6e67e84ff14aa0a6c64695b5137a101c4da429b991a16dc27884a510290a2e554859318b5097638f81db2201096e2df85bb1699088664185bf16a507d64368cfe82e3081c0b882f083d7170c4b841e18716107a0e8c20705c24ee20e5c5bb0b6a32020e0c1c122e2455c1188f9a838320b47af823f224906be1cd936c82f707244214173866206aa0b8ce7d0a8905560929262828b13ec0938d44828700c400f813481fb4dbc07e84b7193904364d98cae800b00148018ff104d23fea085c67906cd03f69b78cca81db03b44e240efa58203bc815815b1e1d03be0aa814f1dfd03b6ac089a081c30b5c1b3406f865e05d2036c06d00dd034e96e8878819f058419084ed080a4bd2065c2e10b6a0824195824f04ea061417740c5a54611ea05fc5c50aa902ee1038a80810712a404140b98a06123c1fd95d68107114c1cd84f908e501ce2e195f480d7564467940278c36183418840238576037a009c06907fe2b6a004c32f06d50016002917904da44f2002c27104d644c2001c7e5003e51c2000c0091f52000414c8fad052e2b9a000c00500063e940658f9d000205ec76e80ff02023e843ce8fa8800700040bd8edd00263e8c07f81011f423ea411d89b90005004e00080d100463ec47dc801303da032c0bd8edd045a) (q (ReplayFast.packedGroup 6 0x2f124bbcecb08924e6a467c1310ba9233627b88cc90df501c6cd826e90a308a418744e18c4a198427047d38cae196468246c58cb22f3a25bcb39164e286a093c4b7024d156e0b08165117a31022a1c45f28f1135633b85e888df31042848c3c819712dc4bb408381964aa40414409863256ac18940838106032c31a8543081218942898c4b09aa18d432f85d70da61c4475582f908dd017e9c7805e8a87032c62584090a86135626a8b7117ca2a345318be705c21f4a26ac4d51719150e2eb8fdd0da63aac17c95750a31135654f8b1f189a1354627446f867a15f2204c65f0106170c29a8c4b08e62e342378c21189a2a7c204898a88e73f7436286048813081c2dd85250b121022237cb1b13fa285c42889d881973144625846f189611cc9cd87ff081a21bc50e8b8d163e156c62785250b0a0824065854290df4e6c2ef85dd068e020c312865f0a060cbc2f2800911b2296c108800f000a21ba3ffd39b0bbe0d1c7658e27119e24823dac6250ffd11ce23987b51321261e222833c8fd711bc3f58c2288f71494315847a8f6b11cc4c687b50b76261a3dacd7112a1190e2c68c5488e711cc5f081c902fe076c41684c50f6911ce2398b1b0106312c3218c508e37093caa146438cbe14d44168b1f171a1c6c3eb86428e374abc74d4473943a197c04185350e3611cc5a88b208e3720b40418c4b0cbe14d44fe86ed0fae3144910871a96a316fc6114409824a102259cc4f709fa307a593c4f5142d2c761278d129637287427e8c209633458c14647f18fe21a6258bc38d12312bf64fe8c23187e310c62b84f5246e1bfa532c20914c92506a7a860a828f070c082814681e704b44a040b581e602d207ec58928e5017e02f80fc91cb017c47248c380be230a460c05f1181175602f85d48ee7017c3b9459980be166224dc05f09350c9602f832486cf017c1b34aed80be4dda1c5c05f07152b9e02f935e9357017c4d5402380be008a44ac05f11290b3e02f82ce95b7017caec4acb80be34f2560c05f2be12ad602f9608924f017c4934aa980be5832553c05f2b992a9602f92da9547017c69a4a9d80be2b6a535c05f2b8d296e02f957e9497017c9bc4a3980be3af24f7c05f29ad243602f8db0920b017c69b48d980be3302467c05f1705232e02f890c9193017c94740df80be037a01ac05f006920fe02f921e9053170c30247f1aaa61a5a3f5c5b718ad1df62de877c8f234ec4724477f8736261a3bec20910d11db625f86ca810755cc041471bab0a2c6a321d3451879020e61880831896190caa2957b08de27f470785ef1a2e3142237c5bb0b6a309a041cc4b01061abcaa2957b08dd020e0418c4b0a02197c2e183310cfa0ebcaa284bd2af63ab2237cb1f0b7a27f43708e0f1aea1db4104846e8dbf072409293048c8713ec50e450f896e143a313cf1d1cfa4e6222ac4f308aa04ac38d94d88ab7145c626454184ca458c159869688e716f441440838106307c5c28c1b1846309c54c85b509e611ca26ad399040a0b0446c87a888e727f437092911e39020e0418473185e30cc61b84d50fe2102c27a86df293d11ce02f808309f215041cd855b0c4e232c6238643188a1b2ca5486d3094a170c19a8b1d0efa11cc2fe8df08efb1dfc3a394928c87189c623839b09f22a742c494da8c4f0e6c2dd8a4a8ab72e2c5358b928a83310c22a85411fba141c91d8c568a83310c22a84f918aa315c29485410fe2527a2a0c40b0b6e27f491940838106306c60f84f3184630a461385b514b628e42c98a9889ab116461643238b261614551408393fa0c8c6218c2f189216ec27c86e10efa020c61d432393de13d441f85bb064630dc4648c390816149c6ac824f16322a942e1860518690c8e1918fdd0a0e11541cd85bb09ea27f42a0840b0c86135446787910c0a1d342e18e43164d1506631941d1e190c8e22a89fd0c4e15046318c5f0a4e102c2dd84f51ab2516c3cb83230ab648d236fc5c728b515062dd89fd0c861502313c455073616ec27a89fd154e102c29387eb1daa2414283879f0e8e171c34a878b0e76189caab85af06461b7a553c9fd2c1e3172482c40b12092a964fe942a907f13d44f789fd1866316422a8c570b6e102c3cb923b0a0e3f7462a862b0a5220fc9fd4a6f80be18f4271890d0d2927be5c78b9517162e1c1cd85bb13de3c32535c40b09ea0e6c22a8fe5094a4d943bf87790e9a1e2caa5955f09a9296e3168c1c8c87149c2058455073613e470794db0f2e494c321883e8a1f143ca024a3993fa28e46924a4ba9623c3251cc4a9183928ce315942c943f30e4acd8c5893fb196462749ef971212a45c349e58cb648e24dec2292b3926ce695932c81b717ac2fa80da935316ec49a497782563a424b8c5b71cb925b625b949092c70d1c18c494d89fe358a0d5c5c52bfd069e0d58dbd034d25261988288927f16dca1649358cb654c2499c52502e1158e2dd85250ac51c8611d8f5881971e7c3d493c70e421cdc0654931926224cc680859518bd24ce2c7858918b124c65538ae90b0e2bb2495c2b30e312476a3682ed0bee17f4a0149198a061252488c60d0c1e12ec6a5490f8a5e07b42a849059daa3614aa5490199de093c5e248fd948628ec2848a5491cb025c06f48e3819a021246cc7210e09235694b85e891a709a47f548d1811a024c7e948cd82ca) (ReplayFast.packedGroup 6 0x2b2c4d593008a3b3ddc8378157220112dea228dff0aad0ec61d8858d0b2e263a1d8c9510b162562084c311045a570416981088613170448795c111be083a183c52f063257046fa85e88607183409b42ff863a076c09c906f22020bfc2c6841684bb07c42a84137862a04dc18941478b2e162c56f4137921e576a070c641006e1704007863f26a254cc295805b098a12e407091b72a3208a443c868f1281038632080370b82064c9a8953309721314070805b0a5618fc40983b106fe4a04961837b026e1a3c943937f1b42171c17a830704ba47148e58f7720de42bc9b183df028d03869a8953300b614ac31f85590b82003c07091b72a3229ac11488790f2e250401a851b2492180caf0868d02061a8c93683090d0a1e9426940e1a6a254cc02d863f0b820ec41bf84bd2a8a0dec94388790d1e368418182f501c207c224ac3370f7511062db840b293110de1d08a9c842700cc00f821286f310f422688e4864713f46364037806e0c8a1b0c65d0d890c8e9178ced0b1a2b72065c0cb19590c5e42c8cd4857b22f422080c285430d84ad3428b821a16342c2887b12ad042e34083230d02190c5504109821617a2061c45f09fe02ce384811109d900de08482bd01662cc428b828b006e3b5c5ec86410eee131425c8d430fb2030ca2383af062e227c7c440c382120af431f8b310a2e0a2c5ec8037001e030c2cc8133054215e44de8577124d0af6225844d057a170c02e43178d5e1b82150c5c70bb2176c91288c901be0cd438340c3818604fc27f854280bb003c464960b01bd00de02e80370212145c31f864101da0c5c0598a6917b21ddc1458b3106f2003c24a850105421f3c5548439086e15e430c84e6892b08445b988a9229d0a8659883af0542012407a8285249a3e243574379a91e345a15ec00f14960af41bc431782120c5c24a82bd801e292c225863f0b4e2324554822b057a15ec2998262892b04240078a4b06f3112c00785a71192176c46a4317801e292c46f8aa912410a861979274817313e4558405d8c82130401bc05d021200dc059c31705ae0cb42e1801d06f203d4adf4037806e253459881090a2e017414586290cae02cc48c84b9018501be1968378806f042402e851705164e3c01b843b0a0e003c28e87cf1192117c27f8d6b094a1aa48b9833509da01bc1b5403780ba216c08485170ab20a8405983170422572c01b8503097202e201bd2491bfe003c24783c916e612e441f9201203e453c9068f95006e2dfa18bc2d711be0cb42e1878300a502ce02e80b28173042428b80b905150a868b9860a8187345c25b85970b22278c4ab93dd150502e65988317249902ce32084c480bb042428b805d0166253428d40b380ba042428b83fb1ad6146a035d4e915610176084800f1fba1134525805d1ad633a405c8495123213c44c38b3101661254278924d00d502e60078109149601746b59409008a0e841d483ef01720c3c11489408173003c1d4805d1ad63f7467481090c3202e424782d50cf613c41bc8b31054202ce06188a909621d144b9405d801e042452586250c7e0fd420083fb129a502402289d90af20c3c2f185e704521ed4059847d107e19f4196805c81671894249861f05ea02ca4ecc3fb1fba129400781091496113430c80b9092613c44ec829a94970d142d349d98212567c4c3c1d912410a867ee877719d22cc41508d16902f0d2c2d342a18542539a3cbc6250cc2117c30f40c3957a2b22040c08101851c460b287968543164cabb41098212176c388410982120a84320831d102e08ac2e840b98c32166405c48178c7e15ec2be88170c320c54996810f275a0fbc24849418c4a20fc56d47118212174600785a7889615c202ec84f04220172150c10908960a841158109001e15c622680de85430a8431f8641001e147c2eb86050e2214642bd86771cea372cad1456f8696037a150c10908960a82161c6790bd10a867ee864101da130418e91d3021211341e9800f054225041614531994e32aa161c44d0c7e003c2bd85db01bd0a862ac861b0a6251c48e5842d058626e42b8856f22fa47148eb82a10b4e1744a2142c38c7e1564188831522c2372c1b690e1286e34fc8eb81bf23360b0c8be49418456037a3bbc6290c5a33442c98ad0862f539c2c88b1a821304242eb85d90a3e250416f81090bae0a2c31485d90b8e0c5c3bb84a526c62dcc30584ff1d2a048c9d149418212175c14585c71496141c25c93628eef04242eb85c7062e0a2c4a08b7326c627643f58b2715f9042618b86250eee261c40b810906060bd436186d30e2e2a1c575c4450a3d2a1e145860b16e646e48bf83371726165c5434987862e18fc3208a4b098a1894320800f063a12e45758e871706261c2bc4b838a0618642cc848e96fb16ec5e24a4b9fba0c5c3128641001e0c7426284b916fa2bac7438b730a063b0c22f8d8b1672292a5bfc0e3047e2ef25bec641063a131425c91d296e70a2c23785970b222b725a8c57d0af61114a7d40538512014c14643178c825514261831695d7076c88084170b26165c625428b8516165c2c88aea951b3b5c0b34317875e190418e91bf062e164c2cb898d18462a346194b39abba123a593c593153d2c8659886ec951b13e4aac4a1b8baa124a50bd5931999138622f84e093b31644a26433d88720cf2065c9bf0196)))) (q (q (ReplayFast.packedGroup 6 0x32a2191c3db064512469f88cd686470c8c518443393b616dc4f344138b82188c94443db89f613e451343b1886a174a1bdcbb3096225ca1a4c3490b4d00de01b8490853713d466b41f18b0a0a220a3caa52bc90426a46819281e303c4146406980d256fa070c0c31ad5034e51184fd185501a607a828c806f13ec20940098012034c03480090c7a197c01b86230c82003c0a380e10b8a396c10691b7026e29ac01a883f0c3e14d443d854b07b6043c4a68108826f14ac00791b70a9e5464114829a81c3051c00480370b8201a431e8641182e07c41bd81090b8218f432f8623001e4d34281831d01c201b42194109801e002401b8dd7076201a42e094450c7a190426284b902120c740ed86a9026d04262e081090bba0c1e28c8eca828f01a4004865f006e003c2e081090bba051c29a890501b1051e01b8069060e17042bb86410c460024352861b0c3214bc08495c107b6043c6e585dd16820eb48db800f098a12e46b58a9d028e146405b87c11d960c74701449b8c46152c321437b89fe1e5c2a580e086cf197432c8b04861b221c481869485ff18f486642cf8a564a1c1bd951881a7003c3244069801200dc00784d100d2034c40b86230cbe18f42a5800f06ce187c1a58dd7059e046c99642cf9bd20c620f0c5dd0af5034e268806900b600dc2a580090b8204242ee800f1bae18f432f86230c820dfc50a81e10d320c341798aa301f61f3c25e80d307610786004863d00d200dc311865f09a2016c50a9555041e1704940834b0e3204242ee800f1546241428c80f52bd6212c24d4069801200dc2e081090bba003c2bd8037001213442e08109059e01a434985788213003c53785e880d30024268800f006e375c54d96010b820dfc31e8695154627ac1a581fd26020ac432084bd05fe01a460b890501f603d47c4828d066249943e04069801e002401b8dd726020ac4296861b0cbe188c31e92610a8601a41068f8903c204242984579801e002401b8dd726020d2c3208578821304242db85bf0b1a29ca167c34b001e375c2e0863d0cbe188c4bb834706fe498443d82cf0d5e187c96a8719065a248416b828d03460c22167c00f0c36433460b82cf0d030c2449044d18012003c2688649889615ee1a585708af30c7440944d1806e00245a0864125024cb4268453193fa532c62644d18b82003c6eb86a50a5e21ec30d86190c460f6e31e865f12c60f6a1a5c34b0bbe138a14dc3a50535124655584fd13b9104e27c89da877f080c1df43078a5618fc00785510aa619ac1d683a52a36250214dc52b075a25020f0ca990b1a3092084cc5d0b722c8a070d1b70c46003c2a786190c26183450d40d99cb6104c2ab405d801e28e4565854e8013038401b85c10c46003c08481e100120e9c35891b70c32184c30688cf2bad002602e81e103fe042401b80e1001253cc42c86410c921f5c95784c1063a3a1417f800f01b21dcc018869d0a3612448e995bd29aa56d206cc29b2a52345a004c109065e078407080370b82188c007830711be0b5c3b98e5b041a458c525844b001200c414695ef01b10c1e02e94f305fe2164183429b8536493459583bf025629e44ae449190b20efc540858d178d0c1e5ec954d1a2d0bfe2bd80b909f21634643429b8c52514a0f0c10900ba190401b80e1001e0d9c2e086230aae15441d383a30c32184c306885b0d3a078442c851b05360f6c18e84c1021e045c83790e123a6472cada84d1025614c214dc5c10aae0e8c1d3885b0d3a154429786130756188c226887b0982493c225834f0a36003c52588c9071617a40c381a3154e1a0c7f792cd22d5042602e80e1006e1704320800f05fe0e9c35891b716821864309860d0a5e0c1c34084910926129414d887b02120c740138335244a4cb42e38c1709aa0b442d3410985fe038401b83a70d6218642e0864100ba46dc5a086130c1a0c1c340849109260a6c27884a5089a04242bc81d912422f0a183c00f06ce188c18383da85ff0384225805d0c82038400784c105fe113436a86c50f4a237c16b832d06da07641b547a5982e4cb2362c05d0c82130417f86d5006e0384226883b0272003c1b385c10d8a237c16b832d0ee6396c3d28a4b051a0c6415a88e523991b1602e864109820bfc36a803701c2216496a83070c1a4c041c6948f0d890bfe42c864105fd1b5601b85c101c2155c1c687cb00ba2164a47844d17a61b54362487b845a5704a84485b8b82003c2ab87cb14710c1e0078a4b060d21662bd84a9198e163456448138a5e08b401347a59bd237f4ae08df501a20b0c2c246c5a9e619243eb877b17b2345ca948b2b09b6244c362858d13bd15ee657858d157d042600783670b82153c306852f1496042202ec03701c21704762863f2a660fcc1d5852b2ada003c1b386230c82017418e81671b42574c26080ed045201b446181150236146c07795b523a501762e0859b089a0172115c63f0bb608ac2bd43f387e621e49434783a8c628ba3bbca4f039227023a2ca4f09fa321a362c9f50b7e28a2357c5c1260224242a8464388fe187a070c0e10c851aa628e8681821e04d402b85768c87051c59d458590760a32184d26f0f9d0c1e00783072602016c535830906310c1e2e0861b060d15e619a8359282e4892181c61b060515de00785570aa20eb4565425d8c3609722a1c623001e) (ReplayFast.packedGroup 6 0x2d412581a30c7a0d1c19785c12a661f2c16d887b05a62d04352836515e652ec30d883d0631092e05a8641032502d6a9981a305ae02d40d180090c46170416d80890496197c1a3863d12ee2d0435282ab075a186c013831906ca25ec93c8aa1090e26ec16e420184021aa2125c009034602d4125864104c713148ea4201aa5218a4100424b8b82188c1ac835f2bea502467480450cfa13c412586291271092e6928201a8a2080205ac1a305ae2d0432081a32aaa098c16984c729fa0e3416d8dff03b202d4004824a85a70d1c9cd95c10d35098e940955529fa0e340d186411bfe131c1b28359016a0024169822d0612092ea4783bf04962c2479994f30c8a1f5c95782011d8e271a100c20104c50efe5ec948f021a136c41d8813077e54a234dc0270d490c2617f861b0d490c0eaaa8992834754cc32081a316fe0c0c2e2832d05220c2436d82d513250c0e0d1864129360c0c76589770d361462181c7072936068c0048641109e1a6c1814707929e098234dc4c501c10c0e26294f31fde2f644b0942d04c720ec40993dd11c9080640985b90b7e575455b41a38c82080419782630b8a0a442e2869b0c46022426387cb0d1e068a131c2010c82131c3e5819304c60d2c1a3863d045a1c1c44a80890e41080610085c5065a0c0c14447259ed25502181c7cb0db626f413242cb86061542100c5c10c82131c1a787cb04c6080475c8556840304e40048fef0d6e000482c906720d6079414a80e705961c949cf8ee3040125be4ff812512dd0c961a3863d0649136e01b864b15161f5c3bd84da96ff0cbc08440bf8a0602fc4439354965f24d459741098a06161408441a383461b6a5b9c659127d2d962268bd316812cee0968ed1274a19124fbc00923e520ee41d89f6964f04b499540f981f20a42591c14301852a2e9e591f30cba2a2a57ec7d9126a1f5c9788a4289ef557427b86ec94cf27f458d91f289b7199c533928309b6277a533ca670b7e2aaa53cc271200924e6a9491f291cb23944b54813902629e449c4ad19a322e7a086c10d23e528ce04c80cd01aa035c822924f146523ae24d894c8e43025439088ea9187026451948479596230a16ec2dd108d23ae7f788ea9467003c04a8ad0821b28cc0864ad1800a061c475471d95a22d6a20ec50d083a0a32139c2730e3a552254cca991a05201e2e1880691ef51fc47b4afb8cbe37b42a040d18b86034416882b303e1158e1cd856281b7002432e865901b62eaa568c96709622d1255ecac909622552554d59515c52a96080844e95432a8c46484d4953726f41b54a999a0e16245784a87999212c44e14a7399660e6c64549918776264250fc9f1143d1a8620686a10d2d29be3e490471e5205348424a5b829a0002514c24d20a921fe43f8a2894b313e45d3418b8392062a4f9c1c913e5292e0e48a52946316ec3344925924a294a514cc930b7e2d92511c25b18f926164c289251425286e27c94668afb26e42be4763813a053442e44258ec610947824a159f0244140ab9072827f04fc50a8f7d07be477a50ac3e507ae3dfa3bfc9890efe26321c2c38514b128265ea8bdc93eb198495d49f193e232e41c98397192127c61ca839718e527b6440824f115d26aea3884ee924b072460747898cb619745e044d38f1224920dac4b118e906ce0d981b508324b9c26947638ec6055cac543e19f12376c1f089aa93d3163c4f4418390ce3b841ec8fcf000227b40c1903693db412c1ec904c93c7140c1d74425884a3c6a4eed3e10b95264e2e0852f0aa920b641684b91325157e2af8f550aba3d7a449c1a922c6237a390c7211ede3d0c11a913a8e43456c39091208abf157c44949d9801247524dec0d103b111be2378c5283a703a40e949ab9bb63e1a4c9c9c5095e332a4c7c6d91ba2527a18ad5db06291c2e385824689cb198428084e485370a6c643497992f2261e27a84fd148525e651284f789ee31ea4b1cbdf27ca2fca4b0c96109fa13d44f8496193da13dc596495d88be240c1be84ec8b1b16344f049599b4e2bb456d471f96ba1c7ca064957996213e464442b98c8e1f5c3ec87a1057125462fc8478851f026404a828e9283170c7444807900e2414b0380de925718448b1892b0d2d24e62db8afa926338d4411490989f22cba481c45f2b5e22f2472c5b90b6e258246ac5b72795234609282f10476057a467c08900923b5cab34887826604c4565485b8b86034416c87190511216611d9028909702ac06f483f8cbe14d241dc5b713d9204e53c8b048e2f2934a2a8c088217042c498449f8c62127a0f6c6090e2d067e0f6819e8f8314cc4de469d80621a7219dc66d06751e9604788d0800f019c00346fb8cb234b22c9c32f14b505b6033816c83a3164c0e84013809e004a36dc32d0db514861ef945685570aac290433f857e0cfa0cfc01d033d1b1e27a86fa857b13e4363413fa3ca3e041ec91e08187030c20d813f057915f68b1857c8dab0e5c1ca89928d8b187c1c0848527d51abe1c68ed488db149c6e4846d0d4d1aa65ec91f28d2713048ea4127801219742f585f50cb228245d5812712f1190e52884fd1911174e27c94c2817302e455f458d89fa13dc5574585874e2d0201ec42f007915ee2e185e88af3520467745618b86003c4828aa30bd114c6433856109a356c47e4893921950f6ea6e8c6d09ea)) (q (ReplayFast.packedGroup 6 0x8440654277840e279a0ebc8df042101ae0eb806b016a539c00482770c5a0d84a164277816a01ac66241d7816a01ac2bc40e1873611e2035c1d701c209dc6b8806b1ae2002415c83a1071a048c4a6955d001250b43168aac84ef03842da8c8883af0384004948f191219642da94db23e635c41d084711555068e09682f10a7e3542051c0a304ed038600481a303ae2b444c3864301c212943258ee30fae048c3d083fc83af068c2dd80091ae20e8415c8123071a25341da942d0bde18b45668a7d13be1c4456341a3a91e00242dd8d7105720e6c0d181d685730ae42f685eb1c490ff6357894c877f26644d1839313190ec636a877e87434cac2f585f724f90df6095879083f707ec495437189fe25721afc4ff12050d7632f87b486af244495c43098cb2110209bd565026d03662e280d885ff0a9c1d842dd8bba164a152c34705fd004e1d0801284c70064519424b8362044496341d7ab2a47ca065c0cb0012075c19789770696201c05a80cb0012075c4bb939b068e103413193bd0496164c1da8b31104635c442082091041092e05a824a84c70cbc28085931c6a3a82125c8a916aa321466a8cef1202391a0ebc1d701961a0c1a389770696236449041d783ae02d45988d71295a29b20ebc0cb016a145c56e94e716620d84a1686690be218ac39b951f16bd032e00480ca8353129458b40cb81962b9405a8cf31ae20a9439740cb8352075c2e182d7019614d40399409008a0cd4a0b87a28197032ca1287d70f42195c125826305a72e7c37c8ab084c713e4413424b9962533455f40cb83ae06a405a80cb04962b72065c0b50c52032a0d4d4250fae1b5c0eb80b50352092413182d300e60d5c2dd83090df225bc9fb42d385a60b72131c26300e62934a1287d70dae4abc5e2940d1a42049440c4357a79635c4035430994f6276ca258aae85bb50943eb92af05ba0c24540948513c10c2637c8b9e85bb2e6437c8aaa85a716ec6b880372795098e191904f287a25d4503896d1751092e16b81a90d0614d44dc850d13ba173a0ebc0b503ae092c43f8009295a35c453b424b83ae00249838a6d00124c1ca1287d70f421be410393291609075e05a8cf3016a2d5405a8009284a1f5c9578add2baa2f12093d1232b0d0426103820914e1036e19884e4817f198471a845f15b502d6a99802781b6009c08480b50662049c1d39539017d049e32080ed004e0024320831d0d2502d60848585168202d408480270f96170443d864927c6092a05ac1090756036c00486a50f96186c306812718e202d2093c6230d3a14040eb8846821b0e941d68e3514d61a745658796821312e43208027063a002413140db81b6049c08480db004e00243208585021a1314070410981b60424093c58509710426004864b0fbe1ba43eb92af0b66042431e865f01b6009c31186410b0a0d2c262812719120c7407095fd2396168c8be871904ca37f429795d2821b0b4c325810d0fad0b4e3258afd03b61904321872323e60c746f141278b6e33d4315872314a230344e1835711a22b82084c0db0b0a12e4004810929e653946468b7319f9042600494f30c8a1f843aa87dd0e961f5c36b92af01b61614013830902120b741694109a7960424278812729d50c26013800929e619143eb87e10eaa1f743a586d7255e036c2c285c10aaa0e9418482d32796042427894eb15a2240c0b08b5c85a732241698b9f0e3e2892184c027001253cc32287dd0e96036c2c282dd2796299c321874509fa4f9451d42dd8fc21d543eb86d7255e16dc16e8bc90e3e294216ec5b718190b4e2db896305a5049e73a816116ba2b42086c4f7144904264bc8ec681b7523c08681a30012036c09381088347197432c8baa824f049c31686470fae1e0ca0c92f118d5049e63485b71945036e00481270212197432c872901b5049eaa7810da916002408684a90612042432e865917690436004810d024e18b432287d70ef61cc48f9865d0cb21ca2093c769024d043608685c50012068c32587d70faa1dec16e862d08a64a0c1c685550a460b12184d4c3095216dc66442dd85ba16dc63a42dd967628fa169cbff0b6e2fb2165c4530589068e09383710e5216dc395412796762802086c0090c82523c26080ed024e043409c865912963642093c6671656049ca5e8b3b1285049e2db85bf297a25aa084d42d0c5a18ac51e8b27194102d6a79954d17b250b2013d533016a161401340438c32221caeb4027804e1f2c449402782120cbc05a802700860d641ae8a11065e17042268b410f960b2c5798a39021e20f2013c043021202d419785c10d4a11345a087cb004e21ec30d860d15e60d9418c88031079010e084817f016a002432084c101da0d3c2e0844d16821f2c43d91af22da454457980432041042605a81090aa60e9ca4793270b66049c1a38bd90a5630544fb80090345042605a8585024e0b4c1ac8345016a00242e08b6505ae07f408442d3824e02d41a285c116821f2c43d85a704970ff44614127816a161409382018c8203b20d1d48f2aa25302093d48f03464c9c2d9812713ed068e05a81a312ee18f42e086a5089a1f2c1a5861b10f6058c18c41a3a91e02d40048b650d060802013c5c10d4a1f2c43d8026821304e460c86b720e102d625c80b481c303846b58d8b06fa030a05ac641016a0cbc08481a305ae) (q (ReplayFast.packedGroup 6 0x4c035453f938600244d6862d094a19143eb87a126523b5429f847b12e5206613f85e885730ae4334461d8b1e1872401c45f06fd1ff6096891c88231044216843523fd10468fd842f241103ce07984108fbf57ec2a844618b7211823e8d10f06a2479a3e6d39b27c509ce12782728b3314a42cc47b591fe235c45284f510991e7631792ca8f2314b42aa478394422e548ae8c488eff2c1c5b7833716251da60f793ae8dcf13ec59d430b86160d0a1a4c1a113dd07a630c854b092507860f08ba713421b9c5fc81e9167a02e436f8a2f2a9e1d8a0f0cba70dce2fe419b8cb503c20d22373d2a9069332c432c8cb3001202e4aa78348855f50943eb92af055d0d26a16862d193907a61a48bf9255207a465a80b91966002437393ca83d332c44708abf03c232cc0048203174e0b840f486c9057e32b42e08dd7195e14a4a0b859883c30784ab943498ed232c20f0c8e11962078465788290da62cf41a48bf90ed32afc27e8ba683c31da465688e103c22ad23b4ccb10b6a2e9c4028abe8dcf16fc63546659b321ea439b82eb0bee0f022e9cae3181e33ec5ad84fd179508ee53a8af1151218548b441f7830e07dc2e986651f3608ec8ab4665848208f47a445d3a3663dcc11f913e8b3b47dc8128423242901ee01f807a83d707ac38145938012271227bc6e702bd104e2ac80090b39049e6cb8d950cf902e6093841309ee02e44ab84fd0ed1104e2c98c710cc2049ca4784f108261444ac34593a55222da288c00929590abe2c99406824f1da428882af0ba6049c3eb45d3916e191c325862d0ba63272093d2af116e501c0ff80b5024d11466b88a80855f002445b403591824e9c01a40cf85c20cdc27886650cce18bc2e485291bb20abc3fc86d70f9a2d7422880ce89ef13dc5f8476994b22e7a288c511291e13c41db866118e116860ab89d48463416c782823120c5129e25392fe8103011404082f902cd06ce0d985a08ec719743348743109a07fc91e88a7057e092438847458f360c9c0ff86d705121d449564739838e11c2397cc950cf90bbe17794830e6a151c395c75f12a11ca62df86e084e70cdc13940f381e6286409289888e432ae41018b368e3310ec06f47118b862522383c65f061909363b1824d14511b6e00e89a68717132428d41d58716075406f4615aa062ba41018b628bcb07fc05a45d98cd2533ca164521a55e1dec290432586360c920d1c4fb034516662dc8bda8b2707fc065452185da17f4a6c44218b72093c210940c89fb0b040f4448d8fae07fc738448580124c1a230c009279507a6101870503d25752189c01911c50ae63aa87370e861c7a14acc6717d20cdc5ca4257841a082c01a4229820a4d5a10cc6390639075e218852082232a5c544833715e903c6490832d01e1012e0d881ad0222012a0d4c777181504ce00480138c7e004a037c05b00aa2592009c01300de04cc0d4838d043219840eb42198c961f5c3d08ed50db60ae40f6c5bb1911075e312806f0b86291a0d4c06f0662170c00985030c4a57a42494133907e129448c838d142e577c543406faa1601ba098c2b9035247ca037c537166248c2009c01306620cbc320831d0a6e08444549142802704c409986250a6e1904114848500de0c74009821905ce0854a3a85592286075c0f684fc83af47748e7842f23024e040f294ad04ad004e320853704521214037831d0c4a04cc1c681230a06176c74682e70bca36a410a8013228646048ce8f7904d20794075823b22b21f42009c133249e4b0c066801280df04cc0eb85db0bb201ba114c5030a6e190414a848d0c2a08a40658535042108a6281848d08c218540998625063a164c114900115390a5629b829503ae0c4c2819000862704cc14a86410a6e12040eb831d043204c4312895905be129409192b30c95086610c8a8c83af075c0654295826614dc32085db0bb201bc18e85d70bb2176c24085030c4a14dc2cc80330952099414a932f100e4d4c2eb85370626185c2f29181228646748dd8a6329de09a419b8b00852b04cc2818625249e059c2f2953d07a63de48e091812286467401f829504d221622ccc4810a06400409986250b322b6c1a695ee80df032c70e8211109601ba37cc20714c91b6e89195768db30f341f046b78d6e0f5c1f28f30861313d418446d584064d1a363c1ff1099148607582970a410e1e2349260861b0e1c1864273858209ca35bd10707be3cba357c5e7158103e693995c48113170c28680f901111aa65378425082220dc120823702963c2a34dca1d03922f8228ec6d91ba21a520a1c82d098a076c0a1851d1389050e41684c50d36050c1e691c48d3720b426281db220226146658a4b13221dda174c2e92525183e9db82f08b27183c2c9469393da24ea085c10b00091a0e1d380430a9d1696aed95c1253503c607881f086c7170431185a506c5193629486c68c8718fc784461d8c6253243fe93e4864b0cbc19245ff85624b5c2a745f1839228ea2f7c22d08d20d0a2f6c08317d50936000824d04e241922eec1430c99168e4d9928d26590e261c4841e860f25dc18345938c321874ae9456389f2158a2a9c4530c6617fa288c9091679049e09380b889fb57cc4dc831089ef13e45fc44e581321e7221bc437124d136e1fd91d4895300cc9f644798e72265a238d40d0a220c9a220c53707fb) (ReplayFast.packedGroup 6 0x19841db4345868a037a2d6d335052109e613c95f315360992078c5c305ae03c22d5d4e10429167600d805b29c6575c0bb4597993e41222bcc925138903ce0798a9e8a63002467b87830a6227a22b5c2df1012003c05a81ff285a18ac3da454985be003c45288af115a2234315893e8a7f19a4931873705c20bc45448203160d14ce09c800f101641c2203c589080d0bbe27c82070b760e6c177427b84f61fca296c50d0fee0a4225cc66d119e1a3a258c291009a17ca1bdc01b003e106c38442018bba49b20f6c579290207b20daca870cb20dec10081b50012566405a81ff0bb212e41d384a5016a19042d985b92aca1c74358820d0a5a1fcc226924e86f72a1c004837b05c21b241038abc836b02e42528009036a35ac6c58123071a12e454383a722b256620dac533096232fc27a81b48a6726dc27a899689b3503405244b3830e10944aa42338966259a117c4d9045e43bc11e90f4845f08cc11790fa89b343ac874823721d912ce4f98b0a895b33bc2c48cf4894f01dc56944a18b8611e616885df0bd111b633487ed03231cdc0c8445d82562472193d4070149060619381812819116e34e833288a302e4376442f840e0bc40b8872b0e690fb691e884d0cd20afc0ff874316d20a22139c5b904e50fae103895487d316d457043d583b6105c1ccc6b710790e3e0a6880081c313e4070407b87c601ea089c11327050c96299885085bf24c405c42a78cb211b209bc63f026d02fe31280be84a7002454c42518662201a123c4791915090e0049424838717248c741bd80360b5c1968921146a2c620dbc1ff22b906362948970830b511404440a18b821a0c0c9409f881616dc0b286f50e7a50340db87330e5a1cd43a6878b278e1bdc91484d91a4206342fc845b08ba094412980a1013e16ac21a931481cf082429385b905c2093ca0393e72b1e1ccc3968047039a1d349e382750e0a16b42d788a701ce061421182a7085e06f49c841318e363a5c96940bb884a0bec50a40a7a106409488d90c90b3a029a052c0a501762f2c5408bb3108225cc4238207178902ee44e80090262090c5e294ad048e2bfc3eb8829255e2f3431480bb03fe0bac2fd81c2848704c405280b903c222746eb9351179a0e344898bb2826300245e3862b0c8e1f5c3d080a503c204c40ff8b9f016a0f52098c0090c8e1f5c95780a501720bac2fb942d173e16dc5e440bb814a02e400493cb173e02d45be40a5814a08a45e5813104862f1405d8247801252b457f889d28de50945e388291799090e052822917960024ab68585178e07fc315860e8263029444e8131178a20843d94131814a08a45e5813122462a02098c0a504522f2c00494ad15fe048c098853f024a281441f8bcd279616ec5cf41319ad62e7c5dc85bb0cb648c4098823583fe01aa114c6392571087ea5185f72949070e9b48b9e814b2a041f68bcb014a12cc5c6821f178e162c31586450faa1e143ee87490fae1dec0e180b903c22ecc39883bb094e4a146f2838f07320fac0828897113601dc11486dd0d3e0b8c984421f814a0fb45e584b303860784192889d1bae4d440c9838d059228120e1c1c303fe087c19285c1014a0cc43e58557200e015436741c3848607fc11a81c2848717041924235864a2e349938bc70b1e2a020e1c0a503c228140968325171a070c11a8973150212dc9da4235864a171410fcb6b15fd070e09c80a5864a0fb45e585e5171a2a041f68bcb0b2e0fa416f8bc70c5619143ee870d0386091c03b80750486087c3ea87850fae4abc17582f10bf617f4315889b17660eec95380a50d81070e1f68bcb171a2a042cb83e905be2f1c31586450fba1d2c3eb92af05d617ec0e183ed17962e34540859707d20b7c5e3862b0c8a1f743a48bb307760faa0e1c2350f5e15aa052c4a1086a070c05242df87da2f2c5c68a810b2e0fa432587d7255e0fb45e583250a5602d40ff863f171a2a042cb845105d60b7c3cb8d2f113a375c5e68b9f11aa2f22228c3ed064a22746eb819287db210419243e9864a0fa44208bca87d32e342568bb281771f5c05d85808797081c16083cb0e150c96192845117962e345e28b9f072a16ec5408595040e15243d3875907da2f1c3878651094a25cc03b83e90f5f0eec5d9470f973e16ec1ca8bcd0b2a081c2a487470cae2de43758ad1164a198438743ed8d9625cc252807707d90c962288bcb171a2f145cf83950b76227432f87af064a2de4540870f8b2a081c2a487a90e1e1cdc178897300ee04ac12381e10582140c42541af825606ba3d7ca05171a2f145cf83950b762a042ca82070a921ea439b87af05e111465cf8bc50b761142425c3b715fd21065d985c112e6212c99381ff108e0d5c4208642909725cc5d9884b06ae078405c94a30bee2f244968b9e90972f1c4b98a81176617045c684b7223e4c0a423c1e101720df2420c357171a17048db8a81041a227431c8a6b12e6511494a80771082198406d8b2311d521065cf91b717922ee420f840b1f261a342c78137178d01a619682d700d10f561ea8bc4862b0c7418a483da21a44241ec8f3682ab53fc0aa8a48907708244264827824a294a411c5270fd920862e086828a7f14fc4df88110b821a0c4d6862d094a002432287d7128a270c97889968a7f26b431684a5001219143eb87a113864ca40ff853f1382))))) (q (q (q (ReplayFast.packedGroup 6 0x1447e385e7215609ac13890a51a3e425200fc01f02a610b42188435015e039c90892050d8610c421a80e7240a10b4908834f04ce0fbc0cd810f00a2408c10c915304e209b48d880ab232508666dd8d8b24f5066e0738435069e42040cd93c5222d039e1a78431086a02f413393c501ce0f4c1fa83fb239247c401f807d0d6a4c9417d87d1234e040417e9167082a0d248c440e7802210b421884350a0e039c0f1d1d108223b2456a40e7886210d413386c301ce000c80a40e7886a10c436191c91d820d3c9e2910f01360044133819b20f2043c0738dbb0902086496a85d481cf099c8a5827104da469c0559188815f007c21a90c7086210d485d842d0786430a00fc153085a10c428385e7003e02bc85e80e7216d02be05790a7078642a2057c267015e10ac0ccc1991f8a572c85983f5218206761f28a9e8333099c138826b2126347c85140af84ce0674043c0872142347c001909104e23f0a043c26704d609a47e195e72121007e2f38011085a10c404381e3015e007c0cc9196803f099c206801e815f0d3c9e280af238639fc1fa8227223e0c141c2401f803e22d40cec383044d007e04d834f278a099c07a87e506da007c113819d21f9089e1fa951683c7471407391ca810f179c2168429010e05bc8d481e32316026415a871501fe44441a882fb23d1078e133826b04d2405c0e0d5e72299066e0ab895482df10c421680e704ce47e48d1816f202609c413591471a3e461a0b7c2670005021e2f38153069e10b421893c5010e05bc17d923f2342478c1a8910a82df0fd42b682b0810f0d3c9e28011085a066c04383f5223e1b0c17b85731bde0cf2043c34f278a10c487c81e3278a0bec21891030852099c2838dcb21a20bf40b790f121ee09ac0438fe102fe213a0cdc011085a066c0e081e385fa0c3a0cec351033a478a0e0c2fb07ea0664a8b83510d863a64522419b83360fd46e8419b85f610b4218819b23420d448f1419b85f610c40ce8dcb086243748cf84290a0e05bc0cd917482df51ac12c4087818e0c8404384150a1605bc380419d86a2099c0ce800320150676133827104d6451468f9182831f346c9964153869e10b421882670582063c0a985e7033a42ac85490a707ea36248568575047242620cec19d233646bc11c82fd22b506760088199232e44dc68f91751b960bec86e919f03370c84052419987ea1b0c8cc8e6915a9054e2168431086a054c8d891ab0786469a0a9c431086a10a49f181990472054c84e916f120e459a0ccd0c92432241c905418f80e210c421a81ff047e063c8d993e3038210a40a9418f83fe01c42f38187047e46bc6ce91a481cf0e0c22140dd8012327a060c5ad10ed024e7ae8f8b0aca3e6a048c00b01cd023ea03912d1c85022e09c81db0af2165a005c91b0116002c004808f1ad1022e48d800b0012022c047c7b90fb20302045c00b01ba022c0c78915011e0244049892f04861f5c36b8d5f1141024e29595330456002c004809301224c64a88918c831f024c048852927be17942d7408b811e024c048818f0fae1b5c3db808b122a067419a81990a5216bc2db819a833b022c48a818f0fae1edc27185c71236024c048819c8117063c3eb86d70116375c0f140dd81ba002c12189290016002406e88bf0a2e06d476d891483c7353c45040dd81ba02920cec5290b61037606e87d683370ca444541999a9e22aa0c7c00b02d70024060c1b50c95002e052800b105e354c092880e8017248c2f9800a815f46d487f8351233102369fe872880170304046800b011e024405280af1abe0cdc36b875106a6214c1608874815f023c04880af11050306005886b110a023c04880c081bb1b5c6a740c1a7ce080c42440afa45a218a055c2a916c1023604680ab001602bc00185cc815f18d4350408d8c6a002c35080ab015e078ca9f86350cbe1884046809127563fd417992448157002c31a808f0126024405586a121b502ae00580ab015f197c310819b033a1ef433e40ab8c6a024c04680910d423fda005c093011a024405585dd02d60e247fb87a50016531c057400b81ba02ac1c4808d012602447fb800b201a4cbc486400b81260e2404680ab001640740b584272031002e055808d01260e243d292bd201a03742ee92ef1f8a05ac80c82670942127424c9011202e301c80780c10016203418b40c18f4a02340498d65066237449ed83f9033256d452d8ef08017023404980911fee002c06085590aea3fcc80d853d044e3fb49f4932510fa1c9c35a8fff046e2dd40c78ef11fc6013407b89ce81bb177405583890f4a024c04680911fee03740574389888a02ac2e6808d012235542ee86211b5a18e41c4444582d61774a11949f1a7e19140b5949f0156023c0468fd71fb23f34213c687125105ae2ee80ab2a3a496c3108093011a35943d292c71b5a05ac017861f0a32023404980911fee03742248445084e24545a3822d1fe5128645c88f5066e2242055c5830c6a02ac04584a11129160e19885c31132183c2c18535011e024c32888b3121623a468887950e86353a328c3310b86226430785830a6a023c0498091117e23e405281e10e82357a307c19d0c1e0eda322d449258d183e2c194010cc2183caf98265008a03749de460f8b064b9c04980911b46394c477881f1ca917ce95489228bcb16dc46e45dd8a02) (ReplayFast.packedGroup 6 0x2d5c0598eb119f1009ea03940d03fe048c0928027149e33dc14d8639021a25320bbcad7106d05d63eb816b19ee1fe46638841149e33e406d83370c621244950411d907e0cc4a5595390c91027e004809e82331f5c0b540f3911e037c55185e9055a1a5a059c035069602cca558fe502ee169a062c0b903c2029409580c48167060c05980f301660472079c5c10c7a223c1a5811901be05d4321851d006a0d1c9cd82db060e0b7425b81392a1e1f3c1bf80f306d60f8433d92810e1104660ba801900520334718808502321a92059c63d006a1a8405981970c9106765b085e8816700d405c8009036a05ac3eb92af016a07fc90d80b2832f003c2698693232105d62e0890f02ea21ea0c1c035098105de0ba85c1005600a4718887b0aae1a941ff81198c360a9408c41758f8a375a08ec035097a55142e980092bc502ce0f186631a51010e1d28790806b170431e8101008616142f485df0d62186cab280350166305c6f4831d2bd9010e01a80b30b8246dca38804309fe117cafa84ed098a117c27f8b39091e116c0cb8134808704042e095bf01f617a42eb85c7006a18f432f862300861a9405a861903ee2b8a021c5c1020256fc07a863d111e1f3c059865f0c4620d402183ad0a961b1410c839f09060ccca4640438b8204042f485d70bbe37a460b8035016607fc31e80f90d320cd4adf80f5019a223c3e791b724da188c2a78619008608fc0bb85310ba625e41da81b5039647ca080c63d111e179c08086970d2a0ab42758718806b18f405985c1252a04740ba8557091648ac357863d252a047405985c102ea155c245922b0d4a14bc8db9477075a140c01a86a11d564ae4adf80f501fe03ec0d3953b25de0be40c3824c82eb140ca46863d2572188c0ba83ad2a4208620bac5030b82153c297804303d2033499995be823b18f494a85c108e602cc32f8623023a1c0cafa8487091211f42a785570a5e21eca4e81750bd2171c755953b05f64ae4a2281db131e0864113859d0732060c1ea82330e46293c2cc80a482eb38c4357411d81660cca061c5c1033902ce31e80b3018617041ae83a50cbe188c1218dd704460d7c2899471161205d4464860b023a17a42ef87ef081109364aa824d14d9090e71a830684470d1c3f840c3874e17044018306816717041ae822309fe117c4a680b326c2030a11fc0570431088e1a38222844f2a7c354898a8447088c34c95532735088e2e0860d0a9d086632f951483c7215440991f2839702d40ff8813280e4ac40b541c1816a06ee0b587d7255e07fc193419da88a37fc2aa419b82d61f5c00486ed2796196c66e4199842201aa0c7ca8915061444530409f8bb217ac2fb93b88017002c04f416f80160bfa003c00b000d053600588ec802b002c00a411f80161a7a08dc00b0ed50456005934e8207002c97240ef992e2cdc1278ba280bb14ac02e930080db2fd44e2405d8c7e193c1d18103001e0eac535863f0c4614ac0368325001254cc1f981671b42153402e80ef074e1302036c3c70206003c31f86230a5600241f886532a660fcc0b383a3075629ac6d080ef14721f040368311057615c2081c52b0d4a14ac08a830f238e046c08f83d30ab221e47bc843d26a20e9c1fd84db2a56194c8e794430eca1afc081809511e6239c80484ab0dc5040e08a91c707a6156408d843d26a254ac8e794430ec249a41d583a30a560c3c43c8f79064a3a34311863f1472040c56d41158a56045208dc52b26fe04561f7930081df046c08a80ef1389047e29581b523aa0fec98041039d1a040c08d811f022a42c48719071037605349ec41539a1208b208cd3e3118503861cd82070b760bbc2fd85fd0a8e50bc0704117936e072460040bdaa7619fc05583d31d560be405e86351fba175c5a840bd8cfe02ac5698207017a1ea439b8326821f012425840e79b5211a413240c9889e57149fa40c7897e0f8205ec1cb166a02f41ca8c7e817b371c59a8ce4816f12bc65f40af85e2199c399874701f902ae66e8c4111f61922043ce5b0b8207f48b182d10bd101e606587ff042101c61038a8e80a3002432387d7255e501c5018bbf25e22e72018c12b0a41007e135827122550036444833f04da44ca001c01f001a00c42f38051002210c42168071078601e41338087000602ac0c78431085a48fc03840ab9ac2393c1358e64810f0ad412f8033088501e6133919700f2347c0018a79228101e68cb826722f622d413495e7228101c6038807923860f241fa8d9d237a20e40ce91ce80f3004403c91a1265a00a400d81030232046c08b90e506023adc00882670c3e1b448c2826b202203d4ae580b706da47ac0bf91e3126e47f437793cd16e901e61fa935915a90146038842d04ce05bc8e591a9010e02ac80b805120f601e48888aa7231609a40e04079817a031c0ab86b900f1014613380ab00a2405a055c26704e209ac8a68d1f2315021e17e8f8e806300342838435086210b400880870852106c018932c810f078c458400d885a10c421a800d2186431c1e190ba801b10b400690bd04ce141c215842d0bce42a4860824103310036218800d010e179c853408784ce021a006c43f017a032413385590aea02ac01d83c3218a426c057800d00fa1ad4992933701ce0ad485240e7a66e088cadd90a4815f08e412085e7213102ae13383c3205a)) (q (ReplayFast.packedGroup 6 0x1b9a062ca570cb251f4376409f8cc6027a049c0c5012602d410581ff02d61f5c95786410c7a0d2c05386ab01b615041da89eb01aa501c2a440d5920a02fa062c16b0fae02e405281ed1c2d02fe2e183312b4a2252049c0b902d61f5c0598b2106ce14441b0408b842609ea043c65b09ad0036444800d11a63ff203cc07900d202cc03c4075865e092cad0405d91520c9a016c34b01bd002e954800a804f02e49a340118abe024a005c0110016170401382ab121e190c76295330756083a013c00b0b82009c3218ec50a56070a013c6390016170412e80110166009c60b932d06320ab46db95c90339009e31c92950022002c0d08aa50b820fec2ab4011a5be002c05985c10bd210f412e801107f6155c9a8854f182e18340f995e5265a21ec18c40118016190c00580b3175d002e2e2800b0172078405280110aa2497c0ff838d280e18e439a92950ebe129494192f3135900463069295094a002c05280110662010401640118016029c309861900d217146c08011012e54e40788504802318340059295094a14ac2918069014a078425f802700220e345a081ff280e1cb403a864900b901d631982ca80bb2ff4664811d1999004605282e10cba078405c80c50aa626b2005c3570b8a46dc31186391b1a4a54005852b26a20b3c3ef80bf08fe0bd417c841f008a187a005c5c506ae12dc034802700162b245fe8c3d135a01dc2c783d10356076c51d81c91e6d002e31c929500d2029400886130356029c03a8979010e048c02e8c0d18022fc450788bb0015021e2e28069014e01d46c686130356076c30d861906ae12dc31c91b71cb6022c9d5930b066a0bec09080d51682083412b8543010d03561d6854b159615dc043c0bb10210046034802706ae17142ff8e5b10f612dc31c9295236e154492f9495090e029c0438075076e107c00883d1257e157a043ce5b0b8a21ec31c92951b1a01a405380870cbe4eac179849a810f01d41ab85ff26160b54043408ba61612dc31c861b0a560ac443d8027010e253c1a68319265a006c3f4408783b606f41dd886713c2294447e861d14a9009e01389c080eb5444305405d894a010403a8a2500ba294203ad40d0e6a1bdc374835700ea07240af818b0dea05842ad88bd094d01d64e1899700bb16dca1940418172078422993c9281e5032016c5c5005a02944788a3b135a04940e480390dea333465f808728ee192430594aa805b01a45fe4025804a010406c8c8a804b029c03485c51fba18f4012864901e603ec0164041a9da171402e80a5109a07fc2ab8585098a010202ec0690b8a2f64645805d179602e406c86ed0cd250cc3a887370e86219438f83370f860fb202ecbd917ba05d452f8753197901066ff805d00d220b418e89d9005b0c740a14025819a035c227805d005a035c0b48e5b005200640a98069058e029c012925f0c1a186c0148019005a054c06b80d5019a058c18a93d4804b003c04d80950052026404b83a709a60094260916d240640848c890e7242e4454907907f01ca010414e81e7037e041c0b6405d814e01a42e2831d0a5618fc11581c11fba54cc9a8855900ba0b3c0c98879011601d41a691ba80eb3de403091d903ea0a54088807502de47743c091c722e60f7430593be8117059c09b808a81e326aca1484ee814f29a4043c6ab010e03e42e280a7182a0a3c144860d111e2412053c5c508f2029c04a85a71065029e053925501f2523432f81130c46137c31e861e814f171404380f9051a0b6472d887b022601a4306854b111e03cc28c8561005238d406d932d03ba00a49c1809b012e188c32f830d0bce57141e980a71062388c0ca84d101e20dd43e340f98b8a19ec198808701f230542ab86190c1a29a416a828705b205f64478f9701e503e621d851f2a22171413f81cb0a5605f43248e5b10f6044c30686190bd21fbc198867b01f213b458483188397171413f843b0bd219bc08986230396187c348851e839705f421d820d1cb6230428c417d8b8a09fc2f487ef0226396c06a88570bae1a4411680292199044e53481131bae171430881a706d2396c30d8479045a1f7c034817d14d61c948db94ab063905f62e284790b4d044e034861b0c2229a42e2888f03f6497c2a8862304ce025c066800f0a3238d406d82c7022614cc405822503960bcc17a902f207e418c8349073084a05f20e5c61b0c22185c4d941c38b3618dc3658c070afd06f654f846f13161a6c79a41a78bd2065e34b88cb0d29060e32c85b7282105d664d85b71a15047631781c281e30254163886681b316dc67d40d183e2458c00e92f70b5901a6034832d1c4e17143118e5b11be10f406c8773089a0d1406840d991be396c95487ff05ae0cb40c9817504f20362068c1bd0e5d01a61968e2701b603c406885a70b8a01a406d832d01e20344039811c81e3036c07887ff1c4e060c3b9951111be119c15a837906de13ba0c1c0db0d0105d62e28068823b57cc98c8302804f302c66380270172029471d81e0804f02946638027122e04740ba8649107e31343bb8a4f15be12bc09280770f2650320baccf9066e1b7c5278763190e16dc67a411d96ae02cc67c833715de2b7a086c83f0069009e01387350e6e4abc37487e10ea205ac67b863906ae2b7c94a8c4d00ee1294086811d0eee293c092815e823b05fc08e8174821b) (q (ReplayFast.packedGroup 6 0x14200bc01719c62f041708789138a05542dd8c82802f01a45e094ff16a62b6410182211099001e511825b0b7a2cb2001c03f0006188c33a8671000e01341088b7703de1072003c0070006100407680230006005c31186750c4219c470a86150a1a0a42011c1430006008c07b80170c4619d431086710a5a0ff418e40238c4a027c2e380230a0e012c004931100761e32025c0090076051433986750ce2049a011c0230077189400186730cea012a011c003000e051420083f7004600ec7698ecf1d7e125c094403b8c4a188406e40238c4a027c31186211b1e5654acb93f72981001e00180fb087a113a001c003000e19cc30086710c0e11340be8a68800f03b400393591a75001e001800700464d644638eac804718943118621002627c404f800315d6001e00986230c4a0ebc8ed93428007062400181210c4618941d78013022603e2001c6210c4a130400180070242100c00b86210c4a016c55480f11c02090470c40078046000c1e981430242018400b86230c4a3b347368e9d1d7603ac14c81c50862046c35a84031d9e05e412081d700fa001c719803b093a56cc17e8d6c807f005c33885e880471894225844d002e1884338807b1d9e134c01185e88007005c33885e9000600fc15d807f0ba2584203fc335002e19c42f485c70c461884312807b1d9e3b4c6da9597048e12641cd8ca5013e1e8ca60407b802e19c42f482bb0ba100fe09080170c42189401f8e5f1d3a01ec751403f802e0fbc09086210c4a00fcb088e6300f63ab201fc6230c42189401f8ecf2b2e091c1cd81e0807f0484001807f002e188c3108625007e369473684992b2e091c1cd8009194900fe090803f00fe071430086990c0e0f4c33986230c4a03ac120829916ea217c0a686bd04ce10b43898413011610fc70884e70a7a0c5a03fc625002e18847378ecd1da601ee1208aa88007005c1f7844d0286048417d80031cde3abc7698e9f01d6090414c8b750d7a4d2c16687b1069e077c6f940038242113400b86710bd201ec1f7844b00063a4c72f8de71d4603ac1208b7503b2003c35e81df03aa4d2c1a782930599000e090844d002e19c42f4807b02820f4c0e2807f007e02c47368ecf01d6090414c902900060532058c0170ce217a422681210ce619d431280b11bee39cc0ec8aa703be3a8472b834f1a2a1b9471c40b1824200fc00b86710bd211341e9800f01d237745538d1501a6390471080b101fa038c40d40e984822dd435e87130826188c3108625051629cc2cf407f87de005cb088e631bd6003c5538d1503be392c714834f0dc901ee1f783d3002e03a403d96111cc63ab4007824102ba0db403f8e9327261af203dc01700f639b47678241001e2dd41b686bd27263a7203dc0170ce619d4312867102ba01ec0e781e10d7605fc09686fd023a05146bf8351024e361c007836c828b189409c414381da0c7a090c6210c4a03b42608d3a81db188431280ec823b06e40e940e3802e03ac0718d5681fb005c11c82371a4d034e00b86211afe056c2c9405b80b6188c3128d0c802f03f406986230c4220746a08009002e084430a8d1c81fb18940698623075e03f2089c3e707c63aca07ec0d3002618843129545098603e675683e51d9d03c631186210c4a2aa40ac8207287e333a025c50d00950396065831c81a7188406989d301e20392069c0e501a603c60048e8a81a7039431083d3063a0d64004816b1bee1f5c3ee92af0e1a03c406984d881e3188418e83591d4619cc31186750ce20bf499693531c72006c9cb8127054649fc70c8d4101d21682069c2bf0c0218246da831901a60e3c10d824512a90396310862301ca005c30a40e5802e18843118625042203b42608e1481a719cc33a867102a2052c6a0941b024d020e19b87da8027034c04180e50026313400584731d4e312c6298a9f063630f41038be10c6202944379487231d034e069876d0025034e62680838026002c6258a9f0b12020c4fe87eb079d020e07c80f10106034c8bb80aa81a7020c27880e500261984381833101a5020e009800b010503c607880b3010503c607c80f1165103e607886670026002c62580f902262a7c07e82070f3e1ea4911873b0e6e0bc43d6801309e2199c1db866117262e2c2658c8e8227004c0058c4b05c22a7c088c66701fa081c97640f98026002c625866715f20b8454f86f925da03f2078c0130016312c54f93990f521cdc102826709e20394aea82f1042203c45b8831b1c0e1c0c19787ac81e316241e584dd02ae262a072c6790cee19ac00980e501f214dc0418111165203c42f68c65153e13f45cb4111953e03e437c80f1163e313c5f08273171903e633c80130cd619dc9ed40f1a552004a072d5231895036617082a68027004c6258c5102d61f5c95780b517222e32009cc5102d61f5c29b800913fa1fac37680b91636004c626847b171903561aa81c7066e11c2062c1e101b2027c52e80d5001e14dc05c80c50b66181412940d994a203547f281db0e46252c09c8d73094a0364164853910d10366103853b028a256a06ac94b0e4604e40ed9052818b1ff41cd8c96813f02e4004816b0fae4abc3bd80c503c2027c09681a30741027e04980c50172035432c8277013d035604980c502d61f5c05c86ed0b6a16ec51540c5838205ac3eb8093017203140f08009036a) (ReplayFast.packedGroup 6 0x245c0416f8012303a0b6c009166d05ae0048c7682d300245fb41678012322a0b1c0091459057e0048a5282bb00244fc415b80122b8a0acc00915e9055e004886082ab00245a1415380122d6a0a6c0091625052e0048880828b002464d414380122f720a0c00919a504ce0048cfe825f002465e412980122e8a093c0091759048600488ae823f0024509411d8012282a08dc009151104660048a5e822f002455c411580122d22089c009159d04360048a74820b0024520410380122b12065c009146d03062c380128157002447b40238012008a054c00919f5027e761800680eb117c003404980921ab4060400983820022035d5390141005e36c8012801306ec0358009002e33cc05294250fae1f5436b92230196027c60480750171027e035801719e618a43e9800903da50b2035c09f02d61f5c95781c100d620fc02e406b82d61f5c9578235064d005e00b816b0fb202a4035845f1352001a035c06b024605ac3eb92af09b101ae05580a9020601ac0b587d70f420024aeb838d1daa081c57040ab8156005a081c0170b7600240b587d70f4207fc1e240fd929a001a07cc0210a69005e07e80f9001202a400b8b9b107e18b403581b503fe399c5d040fd85a6323207cc2d301fa03e463c862d03a22aea07ec06b091a05aa07cc017107e02a2055c00912a502a60dd80ab0a6e02a429b81ec8157005c03583310155005e220801681b3139c003407596ba4c340b08507099a00e645e8006802f03e408c92af001205ac3ea801700ea144406c80fd0b6a2db458282e1280e3c7401c40fd80ea046400b8bd908a103665ec8447162a2bdc58881e10dda18a406c40758266002408c92af0f4214dc598851100ea03f41c68007129a048c26c40fd8a6e2cc40b587d9165d01d676a8b66802f05ac3ec8119255e14dc3208b31002e24d4003807509b1005e05285371662027c099800908f6005a07cc537033102a604f800702d61f6449a819b07b613cc8918aaa8123002c6764075814a048c03a8009013e05ac4a687d7071a1e8495786d7280e02445aa8cef06560584022409184123b545ac4075814a247c67d8b5b012233c2032c393002501161b8894c80430084335832f05ae0a4428680210cd60cbc16b828913720a440568267069e173c0b385cb00ca0a5c9f0804503664eec9f985a902050116330834f06b617840228419277a54749e183770852040a010c0210cda1984267850d00e900860b3834f0152103c02280210cda0cbc1b28281283e06b2010c4050d9a019c33082670b9e0a649e193bd2a3a10a40108114815319b43308267069e0d6c03a835905f20bec0d9827d0b9e02a44eb93f327761fbc3519409022a10b4346405f805e017a07bc73d281a058439686b309d1039636986990d2e33dc28385c70c9902ae2e180aa8193081c96880130b2a3d1c03b80f922a2039487680ff098a12fc23f84870191039610380130b2a03e48a892d11e8e01dc07b8537075e122c82d848708fe11ac8a180fd025e3fc407a80c901c903f60828107212e372c86c40e581ca271207cd2d10026165410383c92b5103264a795c501922b9c8aa84e72b6903de10385bb002616541ca8341014903c62e1807881cf047c3ae40a1821a0282001c00301cd03b600182a081d7000c0fb40e980060c2a071c0030e0d0376001833c81ab000c1c340d380060ba205ec0030b4502de0018342816b000c2f740b180062bea055c00313e9024e0018d1a8117000c173407f800625ea03ec003070101ee001926080f3000c33e40718006187a030c2f50a29016e048842080a34d4c99684630925012e21c8200807f0b6c5d24017a95a2cca003c01718024aa40034017802e00fc052833715de2b4a013c46b0256009a00bc05b197e012c66a8017040e2b4a00bc9b7108e001c25d8013002e140c0258cd516962b4c028859507a20eda02dcb4b009626dc0038cd5197e18e45698207108e005c2818331000e4ae41db8013016e12e2028c0170a062d2c19880070452233a01fc04b000e00fc66e404d866e0fb2025c00b000f005c66d804b19ba024c086883f009a05ac3ec80072ad253e4370404d809a012c0558cdb0c56162c32387d70f421fd400b8cdd012620fca568b2c809b005c0258cdd19b6024c41f80ab009a164409994ad169d013600b804b19ba336c049883f021a01346018b4d19be05ac36987d70fc20cd495786d70eaa0d4c53f8bba8097336c025848519b2012c2dc867f19b6005c2308051032602e4050956d0ad501460258cd900a2093c66d8009009a4a64601405199b6336402585b900b5012e052805119b605ac3eb92af280e07fc05a804a80a3005c5a5833100c2336466d816b0fae1e840048ed5071a16d429386d7255e1f5431480171c2e0a0c27880d500a1018666c8cdb0b6a016e33f8b25033501460268cdb12fa07842878bee809b336c03c8cdd00120abc052404b99b6002467094250fae31f4a7c85b71c2d00ee2dd86570fda064451840398fc21d543eb86d7235a09bc0fc95b6806b0e5c1d79074802f290c4db8017022e00d466e803b024a00e40524035806a002c01fc0bd19a900ee00b897d002e00d40058c03017a337432b8d23180a16d4506812500e24d1a01aca4319b633640b587d725e231ea011c0250069005e954801700f23374314806b03fe)))) (q (q (ReplayFast.packedGroup 6 0x2b7411780b70b4a0bd436d80e30ece413c114847f00670e64009402f8c7a006456b92948057006495493c4803b0064954863d252a4f1456b800b002e0d2c0008099137207ec2a09319030e007401780330db6038c99684170b4e12cc1d986b70025009629385b5003218f494a8017000a0d2c01285c3111e17a42e38ad7005609244dc93190df6061c128858c8057006495480a505c218f494a8017278a2b5c44784a5000a001c32d834b000200b40158035050e0b544fd839900264ae40f086f1008100d60ff8de9109a20dc2c6402d803218f400b85c30016001432f8331107e1c4406a8052805706a420b858902220f3a012c5b50c7a00640058005000e000405280970cb600945368b5705c20442012c669003f1cdc02e4019814a18f405480190012007c04b85b50002070c402810c803f005c2e185e90b8e02a400c8009000a0664a2d800500e602a200cc017000a001c05980a728d60cd400c80b3069617040fe80170c7a02fc01240199d02139409081b70345005e00280070c7a000415f8017001602cc05387ff111e070c05482d928d614a419a856f02fe04840c4835308b218cc162874e802f0014003863d0002040400c801725524a54252801f03c233bc014812b0ede0292014c0a512aa25a427e8980803f007c011cae1014a33d43138b58803f007c10380a503c20b8404b845512cd007e052809714d9005e00b8019820202e400280070cb618f400082d9111e00640e180a9001206ec03485b50ade039408b82070115006631e888f120a0014080863d0696197c00080b505b21ffc32781df1c3a24f49b3953b066a00a200bc009000a001c31e80010152025400b834727360b740e0819528be00240e18589108a063c0b281c4802f072c1a592a916c1001600b8019003e179c002401f801602cc06d8022800b005c31e865f000200d427f845f0a26001429a870906f603b49d140058c7a005c2708e35005600642e3845f0162000432f844d01fe03d407d8013223e03ac536885d000a02f44aa83df013a054400f4019802e117c31e8e35016200ac27f834b0002197c34b81a7066a170c2e084e10032113407a80fb01d2061c069864f05e601c473a816101a1006631e80171c6a065a00bc0170b820064015802d0002113407d8013223e0ebc25e83e0805b18f40169295002e006440b84be805b005c31e85e30d2d00ae31e8513005900662e085c3069618f4000802b0032033410b809525524dcc1314095815200240a580970241005e00b800b0166036c01240178c7a000400b87ff018e00ac04a894106620b1c06b85e71c3a1a5c3c7833500d2026c3278029803200a409e800f0176202c118895480d3003c09080a900d2002206bc0950132387414340d38216043200bc0c7001e025431e86a10422005c06988c3000a026c0a540d38bce1f32063c63d069600042d380f301f6004c88f83af018d005e31e834b0002197c05b887b0c7a00ac232834b0002169c079819f01f612fc00b40d1814a22a43cd40cf8016009200fcfe1003e43e204dc635252a1004189407b8cbe01ea020c0a5008228ea03dc07b0b55025e10494070e661cb43a693c705c204c2006c58902b5000636983470bae0004412857b001a00ac00c8217001e035c066809b012a026404b80010bae197c22784d505860014438814b0d964f140f583fb04660a7a006c0010da608440678ea7038200342d382b70566433c89480a9021a093c08d400d819e004c75381c1001208440008fdd2b8a253c07a91430b2a0434130800c819f1b4c31d8fdd0bae205c17c8b5080031b4c7ee8001119500f639e80a48003175c06780d124ee18ec95c800b0ab2026400c8029012a026c0078e1d027648ac405905b20fa420c834800104da079401e40d1857e1b4c19a80d105be062c05486590b6e0d1c91e817e81a31b4c4658fdc819f1b4c7ee88cb019a035c2274089824a074203cc20902d901ce003840b02cd01a63ad8156806b118c069402180920084009806900120cb40e884c72a8a061403981ab02723c0c03b8035020501ce19685c300920084aa284c7030a1a3c03c81d1002601a44f181bd1f0a01dc0ad404980e600843ff851b037201a419682d70b86012403c810f00260744262882d02b601dc7ca4049865a01a42e186a300920222045c3c1109a162408d402191be022c1968e2705ae170c225844d028e2484068832d004201e40d28aa72bd5022e22688df0bb6389c22580de808b0114099406f840e0562022c5c300d602a407c81790c620cc40b789410a0607640cc80a50cc2117c34e80cf066e070c07b863f0116048c4a6804500de05845768c610e890766054806b001203e419885c30b6a05bc32c81d7809a0292035c069004a0cc403540838fce19a404193c70e6e1ce2004c00919e1039600480e483ab00244214025801200920e9c009104d03be00480ee80db002403641d1801227120e7c0090a7d072e00485d2838f00243bf41c5801208ea0e1c00919ed07060048614837f002439041bd8012287a0ddc0092a8d06e600481f4836b002450441b3801221ca0d6c009102906ae0048c9e834700243e141a18012573a0cec0092a4d066e004950083330024a834195801253fa0c8c00929d9062e00488da83130024479417f801223120bec009176d05e60048cca82eb) (ReplayFast.packedGroup 6 0x11b4175814f008e0dcc171801527b1006601181910156005c04e801d0f7600640be401d8002008c055809d0cae00ac0c887e70f16005c00e802f0a121bfc0544023866202ac00b802b013a195c2e1809703ad005e011802b013a057c00b80a48047013c011815300560274004820900420292017c02b0002051419b8128800716ec0014023805214d200cc191000206cc0158009003204640a285bb004500660c88001036600ac00480170032058c2e181a30b760fb2015c00502dd00760a0833702f9001e003802b003a013a015c0a5005600040a2800902a60824a0387330e9a0734170806701520684293958f0d92016c58e808f04ea15743b8402b82a60024104800502de008602794070e5a488c17083372782228c0b081130c624a8428385090071001e0028001036606440048007023e05a40ba85bb05c202249314007804200042e181b303220024003811902c6068c08e85bb0099001e0c880070002002400b81450b7601bc4264007800206cc0c88009009e050c0be81290b761b843f3878b023602c400395790151008e33487430dc24a440c087da8043054c04e8657004206b40c88009009e008c08281630dd61b843f381cd25221e2c104800705d600aca2785092af20b94171842300fa052413a402b841200ea011c1670012064404e8657035a1bac0e6800502b6028c0b74021800204cc00cc019000a05bc32b8191035a537c08986570322002402787bb005601d4ac640198cae06b4002814d02da05740bd81d0800b059c0278049000a070400480a9004200640ad80a52baa0b8412787332b1e00bc3a6842316390016002804f009255b43214021809e01240ce4019809e01240a94007805601d4ab740038006583a002c021000a013c00380191c62305c02b802302690066002804f0b0a00640c885c100860f340038123000206cc0e1815b007e04540b58203011900fe022882d007e06fc2629146807f054c0ad85bf03221b52007c0451055001e02080050002013c2e081b3001e01541d383ad0d4a14bc01f93af010a001a020c005009e00040d9800f00aa0e9c1d686f31ade030c003c005009e00042e081b3001e01541d38019007e56fc1e8804f0b8246dc020802b00ea001c1b1807f161201b202ac04f0b8246dc5a080fd0ed20106054804101320e2c90980812329003e0e1804f001e008c02a8b4103fe06740e881d30165015602783a70135003603a80a0800b013c02481ad03860024002800d0385013e02a8091004202e4041804f024d020e041812b03a1020e00081b3017201540108091039d016619b86570105015604880550172078422e81d080ab05bc000805500b2049c09782e1066e029c04f8154814f00040978337012202e43b1409f9146040a02cc00100aa06cc04881cb0b860cc405c87e70e7601642e1838d00020e6c00493510aae070c36380a9036a04840c6809e80b306cc0a2804d025101561c6805503c20004099865702be054c048877d10d200240ff8b4080ab064400080910366015409781270572032a02ac0010366170c0c88091014a016402a812d066e068c1f6409f814e033c04f8773003102460488166809f013c426402fabaa080c12a4007805e556c003405580aa04ba048c5b70151020620580ee80fb196c3349435010d01660c89432803f007c1df4055825a0462027c1550406040a00dc0810016020404886370036013c28192a91d4e4ae41e4832500c208542be80552b960ecc6dc833b00f901561db87110c062a92027c081012218dc95c8081000254848b9804f14d20282027c04f271e544a027c081012218dc000838b25a245cc3cc83c91d4e006c1d9806100f9006e040801b0752013c02c805500020f24534952122e602849548db9016e544c05a8a4d00e6278205bc01b006a4a7205acee10116219a059c191268d028601580d881030e34040815b014200040588191001206cc05480ab104502c610380088143024405083fb07520fbc0078325086d0286040800900e6056a040c0912ada006416a85c125a245cc0408136813b000409940918122070c04e83a7001a002204ec0910386026e03d815a812308a4048809b01822b7a04dc00b15b9024603d8073012102660cd8132812f13d40b3409587a60ef2009c3d90025022e1ef801280ef01dc009407b8b1e004a039c595002501c61eb801280d30f940094053896a004a022c3bb00250106264841e806b1324963400789d2001a017c4ed000d00b62808006805713fc00340298cc2001a012c0910385008e00580a0803f14dc1d8401d8002011200cc0010325005e19b86df03a100569348014800b00240e08d99003e1ea2001c39500250006000801900164aa401280050006005c0628cee802f000431e801900164aa401280050006005c00e929515ae076c391888f045227ec009839905aa121c23f807b050d00160118cee800700141a5863d0cbe00b441f8002804b18f400c92952552002c00b834b000200940149319042237a401681db0e2e05dc56e40298056009400c800b15ba00d4017863d0032193c94a92a90016005c002834b0002197c0c380b71bfa0be417e82f5005a038c05a822908fe12040098399027e00a421287c90082163c1a88b0e808301dc4548f3a806b00bc31e80190c9e4a54954800b002e0d2c000865f0e2e)) (q (ReplayFast.packedGroup 6 0x2b7a014c00319d9001600280b8804b00146374023800a2692010c005167d007e0028cb6803700145614011800a32ea005c005097d001e0028007075e004c09c800b03c213ec096957b001e255400281e1025a07243f1904a8017001400383af0016001409c801100362552008c0052af604ac83b8073086600dc22e4007800a0ebc0f0904f0272001c5138065011a02448254007800a04e4827832303c2000c00380111332272400a89cb094a060a008c0050272413c1d78013039202348254007800a004c00f80530392004404680068037001405c8073001e51844a54013802601e403e801b0109004e0008003002600640108083000a010c05c81e1002a129494187790f1601f402a957900d90086002807900420782009c00500f200040f08099002600861cd807c8027001405c8012803700140f0812d01c2018a009cbd9000a078422e80128007000c00d800900f1000e00d8089000200240108cf3000a07840268005000602e401880228043002400080250042006c4a389cd139600641848998804b00940008009003633ca012c00503c204b427d8025255e1dec17685fd0051009600180238c5e1fe4012868a8043006c0108001001233ca010c01b0c5e000c0058021001202244aa804d00461a2c3fc803109f22aca011c00900fe0cdc54140218012008400d800b0046009619b80a48047000c317879d0d160b043fc87fb12d24abc3ba812b05da0bc42fd823d27fd0086004801b00b6000c02785990101006e00281e1004200040958025133e006c103858909f2008a012c0210256006c1038589000a02e432b856328be2672011c5bb0cc9008600d80210002081c20380230b12081c2c085250cc624cc00782f107220e7439687350ebe00944da84530053011c23a40258ff21eac31780030d12159c014802508a6364a014c2e508ae1a9a010c01b00460224000804d0041008e10380ae804300842c482070b02038429280230a8a0e441ce8ed105e21cd43af8e4908ea115c63c80258ff21eac00186890ace15a42188067043a039c04a40238f4e1ea43af8737294d00862c485252af605c200dc00501722554044804d00022b94558839b0b7635ec9794019805200b2009c057041211b2008c4fb03920062007c07300550036a0885f50bee38fa005c00503c1001e0349052800b000401f80050fc6001a002c00500221cb43c2808900921294006838b001636fc02c809d093e002410888a922aa022c7a24007800a0044396878501120124252800b001a001c24f83b90012003a008c00900b9001e02180071359003e6df821111520044876800f01220324047400f871600cc04f809d240e47d40098f98800b003404480050042008c05282e1001601240048025003619b433d848708fa003c44f828501ba12a442d400f81120124252865b1b7e0044019800f084a027c3c3932d0126116431887be803700246df804b00221094996938f00a100466df801b0066004404840238a0624f4198817303620024056805f0069001604480a505c2002c024800d0246122c240848909b21cb43c2802300420012011c08902461364396878500921224252800b001a0ee4025849f00b100166df80330046022402484a5000a003e04f8061013a18c4007809a804b26b4038802f1289003603a80291b7e002c0068a690072372c01e804300c60094038807710d900960318073004a01e40208da0807b00e40b080a5066e00f40918044801b1b0c575800c80b30294005850300862b2419b8aef168a0cc463a8cc909ea16dc02c402580e601ec0124061811e01046d08091012e01cc3ab4045801a45cc07e401180e6023a001c5c915c200242e485590cae171c037807b1b7e0f4400880771396081c88f89b1008a452403584f100062672008c5c70b9201842ac806f1b7e01ec88f8f8b002201140508f81066e2ed2037c0090ab200fc2568cef0172195c0f683ce80d7002410885c3103203c2030c0610b9201aa030c5c900de0184021804500f6156403b8017223e2b5c7c540618112002401f804903c2129403c807100fa14942c481ae80830184020409381260102050c2f90081008e1e880230ca9021e04381e0813f010c2f889ac805b00b4002409d8a12002a010c0211b71026e01081a881330084223409780421c8a048c0210e2d00161db8004811f008420b408d80424f12044c6390009021e25d8004810b008450740838042302a040c021182501fe0108a9280fb00845f8407980423022038c02112fd01be010898280db0084606406b80422a52031c0211521016e0108b0c80af00844af405580423042027c02116f501362528049a52a0012023d4690009010e0108bfc80833634002400b800a002c679804100e62b92020cae5014a00140058cf30eb633f201fc229000900be19b88cc805755ec217402380e21a12010d2a900090076103837c803304ac01884f6802f4b7c00240158d960012004c00b0009001e0528a3b0e7e3332002c005000e01ac0274005800a072a003c0090056027400b8019000e13d403c816d004204a2003c09d002e007428484590c62001400c80ab0056195c0038001001219a43f387bb092a279404387370f0a0ce40e381d505e2127c25181070029007600c80ab002e00240b5811502fa13d441d401580c619a439b8209292e) (q (ReplayFast.packedGroup 3 0x160058009000a07b410f4001801200046798003002e021c0008ccd000a001c00e800b802e00044e3800b0012195c0068453137e286c4cb400d801226bc4d883eb057a2652005c0870005001e00b800312aa021c0048005025600341f48adc80070024001800b0029000e001800f0046004c001800f0002004432b801f000e006c103807300ee0f2c0108019078216ec01240198032000c27a8024801f000400180292af6003c4e883eb000a00ec4cd400f805255ec003800300a604ac007801900560b84a0694b90e661cd433387470ebe11dc2fc81090a8d00ae0018a85160601cc99f400f825600a400184f3001e) (ReplayFast.packedGroup 0 0x11c0018017010e00240028cc5000a000432b800b000e081c01385b51991)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35390 : (runProg 6 (evenMask 217) (s35390,get4 s35390 0) p35390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35390 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3947 u48 48) u112 112),Z6988,(R u1 Z4 1)⟩,⟨(R u26 Z866 26),(R (R Z4970 u93 93) u107 107),Z7827,(R u26 Z866 26)⟩,⟨(R u104 Z1862 104),(R (R Z5625 u48 48) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2949 121),Z6358,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4248,Z7169,(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z1114,Z1114⟩,⟨Z2166,(R (R Z5728 u102 102) u117 117),Z2166,Z2166⟩,⟨Z3228,(R Z6548 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4633 u117 117),(R Z7449 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1377 91),(R Z5229 u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2384 126),Z5855,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,Z6739,Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z4832 u76 76),(R (R Z7650 u28 28) u116 116),Z653⟩,⟨(R u65 Z1695 65),(R Z5519 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6128,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3713,(R Z6854 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4068 u93 93),(R Z7032 u116 116),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),Z5000,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1923 u117 117),(R (R (R Z5656 u48 48) u102 102) u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6406,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z265,(R Z4399 u93 93),Z7231,Z265⟩,⟨(R u7 Z1145 7),(R Z5132 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z5756 u107 107),Z2213,Z2213⟩,⟨Z3320,Z6592,Z3320,Z3320⟩⟩,⟨⟨Z436,(R (R Z4666 u48 48) u112 112),Z7497,Z436⟩,⟨Z1461,Z5252,Z1461,Z1461⟩,⟨(R (R Z2453 u79 79) u107 107),Z5980,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3534,Z6766,Z3534,Z3534⟩⟩,⟨⟨Z691,(R (R (R Z4861 u48 48) u76 76) u112 112),Z7712,Z691⟩,⟨Z1740,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1740,Z1740⟩,⟨Z2722,Z6184,Z2722,Z2722⟩,⟨Z3776,Z6886,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4124 u84 84),Z7068,(R u1 Z40 1)⟩,⟨Z989,(R Z5027 u107 107),Z989,Z989⟩,⟨(R u71 Z2018 71),(R (R Z5680 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6450,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),Z4448,(R Z7281 u116 116),(R u7 Z309 7)⟩,⟨Z1193,(R Z5151 u84 84),Z1193,Z1193⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5792 u107 107) u117 117),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3372,Z6650,Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4739 u76 76),(R Z7524 u28 28),Z493⟩,⟨(R Z1578 u27 27),(R Z5273 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2581 u58 58),(R Z6022 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3595,Z6799,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4884 u48 48) u76 76) u112 112),(R (R Z7746 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1789,(R Z5564 u93 93),Z1789,Z1789⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6252,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3821,Z6906,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),Z7098,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5059 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6500,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4564 u48 48) u112 112),(R Z7358 u28 28),Z334⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2323,(R Z5824 u117 117),Z2323,Z2323⟩,⟨Z3427,Z6715,Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z4773 u76 76) u102 102),(R Z7593 u28 28),Z599⟩,⟨Z1644,(R Z5299 u117 117),Z1644,Z1644⟩,⟨Z2623,Z6074,Z2623,Z2623⟩,⟨Z3647,Z6818,Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z7774 u116 116),Z811⟩,⟨Z1832,(R (R Z5591 u48 48) u112 112),Z1832,Z1832⟩,⟨(R Z2877 u117 117),(R Z6310 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3864,Z6939,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4000 u76 76),(R (R Z6999 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u26 Z882 26),(R (R Z4975 u93 93) u117 117),Z7831,(R u26 Z882 26)⟩,⟨Z1876,(R (R Z5632 u48 48) u112 112),Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6368,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4374 u93 93),Z7198,(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5113 u84 84) u93 93),Z1124,Z1124⟩,⟨Z2175,(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),Z2175,Z2175⟩,⟨(R Z3232 u64 64),(R Z6560 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4646,(R Z7466 u116 116),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5234 u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2413,Z5868,Z2413,Z2413⟩,⟨Z3506,Z6749,Z3506,Z3506⟩⟩,⟨⟨Z663,(R Z4839 u76 76),Z7672,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5523 u93 93) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6136,Z2670,Z2670⟩,⟨Z3719,Z6865,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,Z7042,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R Z5007 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R Z5661 u102 102),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6418,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R (R Z4406 u93 93) u117 117),Z7242,Z270⟩,⟨(R u71 Z1158 71),(R Z5137 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z5762,Z2245,Z2245⟩,⟨Z3324,Z6602,Z3324,Z3324⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4671 u48 48) u112 112),(R Z7502 u28 28),(R u26 Z454 26)⟩,⟨(R Z1471 u30 30),Z5257,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2518 57),Z5988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z6782,Z3548,Z3548⟩⟩,⟨⟨Z700,(R Z4866 u76 76),Z7719,Z700⟩,⟨Z1753,(R Z5545 u93 93),Z1753,Z1753⟩,⟨Z2738,(R Z6194 u28 28),Z2738,Z2738⟩,⟨Z3783,Z6890,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4139 u84 84),(R Z7072 u28 28),(R u65 Z62 65)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5685,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6460,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4476,(R Z7292 u116 116),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2295,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z2295,Z2295⟩,⟨Z3378,Z6670,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4746 u76 76),(R Z7550 u116 116),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1588,(R Z5283 u107 107),Z1588,Z1588⟩,⟨(R Z2586 u58 58),Z6032,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3610,Z6805,Z3610,Z3610⟩⟩,⟨⟨Z770,(R Z4889 u76 76),(R Z7753 u28 28),Z770⟩,⟨(R Z1813 u107 107),(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2836,Z6264,Z2836,Z2836⟩,⟨Z3830,Z6919,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4200 u93 93),(R Z7116 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R Z5064 u84 84) u107 107),Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R (R Z5708 u102 102) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6510,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4587,Z7398,(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5181 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2344,(R Z5834 u117 117),Z2344,Z2344⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩,⟨⟨Z618,(R Z4778 u76 76),Z7619,Z618⟩,⟨(R Z1655 u128 128),Z5305,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2635,(R Z6096 u116 116),Z2635,Z2635⟩,⟨Z3656,(R Z6829 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z828 1),(R Z4919 u84 84),Z7783,(R u1 Z828 1)⟩,⟨Z1842,Z5596,Z1842,Z1842⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6316,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3874,Z6948,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7016,(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4987 u117 117),Z7839,(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5637 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4387 u93 93) u107 107),Z7208,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1128,Z1128⟩,⟨Z2186,(R Z5741 u102 102),Z2186,Z2186⟩,⟨Z3254,(R Z6568 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4651 u48 48) u112 112),Z7475,(R u65 Z418 65)⟩,⟨(R u91 Z1389 91),(R Z5243 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2425 u48 48),Z5960,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3517,Z6755,Z3517,Z3517⟩⟩,⟨⟨Z680,(R Z4847 u76 76),(R Z7683 u116 116),Z680⟩,⟨Z1720,(R Z5527 u93 93),Z1720,Z1720⟩,⟨Z2680,Z6155,Z2680,Z2680⟩,⟨Z3738,Z6871,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u48 48) u112 112),Z7054,(R u65 Z32 65)⟩,⟨Z973,Z5015,Z973,Z973⟩,⟨(R u7 Z1995 7),(R (R Z5665 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z6428,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4418 u93 93),(R (R Z7255 u28 28) u116 116),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,(R (R (R Z5770 u48 48) u112 112) u117 117),Z2252,Z2252⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩,⟨⟨Z473,Z4692,(R Z7510 u116 116),Z473⟩,⟨(R u126 Z1546 126),(R Z5262 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z5996,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z6786,Z3566,Z3566⟩⟩,⟨⟨Z704,(R (R (R Z4872 u76 76) u107 107) u117 117),Z7729,Z704⟩,⟨(R Z1760 u102 102),(R (R Z5551 u93 93) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2745,Z6212,Z2745,Z2745⟩,⟨Z3799,Z6894,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4162 u48 48) u84 84) u112 112),Z7078,(R u65 Z66 65)⟩,⟨Z1038,(R (R (R Z5038 u48 48) u112 112) u117 117),Z1038,Z1038⟩,⟨Z2083,(R (R Z5691 u48 48) u112 112),Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z6468,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4516 u102 102),Z7300,(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R Z5164 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,(R Z5806 u107 107),Z2310,Z2310⟩,⟨Z3386,Z6700,Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z4756 u76 76) u84 84),(R Z7562 u116 116),Z551⟩,⟨Z1614,(R Z5288 u117 117),Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z6048,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3615,Z6809,Z3615,Z3615⟩⟩,⟨⟨(R Z782 u48 48),(R Z4897 u76 76),(R Z7758 u28 28),(R Z782 u48 48)⟩,⟨(R Z1817 u107 107),(R Z5576 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2848 u56 56),(R Z6288 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3840,Z6925,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,(R Z4212 u102 102),(R (R Z7135 u28 28) u116 116),Z141⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨Z2151,(R (R Z5713 u102 102) u117 117),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z6524,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4596 u48 48) u107 107) u112 112),Z7416,(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5188 u84 84) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,(R (R Z5841 u48 48) u112 112),Z2348,Z2348⟩,⟨Z3446,Z6725,Z3446,Z3446⟩⟩,⟨⟨Z625,(R (R Z4818 u76 76) u93 93),(R Z7632 u116 116),Z625⟩,⟨(R u1 Z1663 1),(R Z5509 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z6108,Z2655,Z2655⟩,⟨Z3665,(R Z6837 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z845 65),Z4929,Z7802,(R u65 Z845 65)⟩,⟨Z1846,(R (R (R Z5601 u48 48) u102 102) u112 112),Z1846,Z1846⟩,⟨(R u57 Z2941 57),Z6328,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,(R Z6957 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4035 u76 76) u117 117),Z7024,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4992,(R Z7851 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),Z5652,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2961 121),(R Z6394 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4394 u48 48) u93 93) u112 112),Z7216,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5127 u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R (R Z5749 u102 102) u117 117),Z2196,Z2196⟩,⟨(R Z3260 u128 128),Z6578,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4658 u48 48) u112 112) u117 117),(R Z7486 u116 116),(R u65 Z427 65)⟩,⟨(R u91 Z1393 91),Z5248,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z5970,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3524,Z6761,Z3524,Z3524⟩⟩,⟨⟨Z685,(R (R Z4853 u76 76) u102 102),(R Z7691 u28 28),Z685⟩,⟨Z1727,(R (R Z5532 u93 93) u102 102),Z1727,Z1727⟩,⟨(R Z2689 u56 56),Z6168,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3754,(R Z6881 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,Z7061,(R u1 Z36 1)⟩,⟨Z980,Z5020,Z980,Z980⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5670,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6442 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),Z7275,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5146 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z5777,Z2262,Z2262⟩,⟨Z3353,Z6632,Z3353,Z3353⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4708,Z7516,(R (R Z489 u76 76) u90 90)⟩,⟨Z1563,(R Z5267 u102 102),Z1563,Z1563⟩,⟨Z2572,Z6008,Z2572,Z2572⟩,⟨Z3589,Z6793,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4877 u76 76),(R Z7738 u28 28),(R u7 Z714 7)⟩,⟨Z1765,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z6236,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3805,(R Z6899 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u84 84),Z7091,(R u65 Z70 65)⟩,⟨Z1047,(R Z5047 u117 117),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z5696,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6488 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4540 u102 102) u117 117),(R Z7318 u116 116),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z5170 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2319,(R (R (R Z5819 u48 48) u112 112) u117 117),Z2319,Z2319⟩,⟨Z3415,(R Z6710 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z559,(R (R Z4763 u76 76) u84 84),(R Z7578 u28 28),Z559⟩,⟨Z1637,(R (R (R Z5294 u48 48) u112 112) u117 117),Z1637,Z1637⟩,⟨Z2613,Z6060,Z2613,Z2613⟩,⟨Z3633,Z6814,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4909 u84 84),(R (R Z7766 u28 28) u116 116),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1822,(R (R Z5582 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u120 Z2857 120),Z6300,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3860,Z6931,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,Z4232,Z7157,Z162⟩,⟨Z1103,(R (R Z5103 u84 84) u93 93),Z1103,Z1103⟩,⟨(R Z2161 u58 58),(R (R Z5724 u102 102) u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3208 126),Z6532,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4623 u48 48) u112 112),Z7437,(R u71 Z366 71)⟩,⟨(R u91 Z1372 91),(R Z5223 u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2365 62),(R (R Z5846 u48 48) u112 112),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z6735,Z3469,Z3469⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7641 u116 116),(R (R Z649 u79 79) u93 93)⟩,⟨(R u1 Z1678 1),(R (R (R Z5514 u48 48) u93 93) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2660 u116 116),Z6116,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,(R (R Z6846 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),Z4935,Z7819,(R u65 Z853 65)⟩,⟨Z1853,(R (R Z5610 u48 48) u112 112),Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z6348,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3882,Z6978,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u76 76),(R Z6990 u116 116),(R u1 Z5 1)⟩,⟨(R u26 Z875 26),(R Z4971 u93 93),(R Z7828 u116 116),(R u26 Z875 26)⟩,⟨(R Z1868 u116 116),Z5626,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2950 121),Z6360,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z189 u76 76),Z4251,(R Z7172 u116 116),(R Z189 u76 76)⟩,⟨Z1119,(R (R Z5109 u84 84) u93 93),Z1119,Z1119⟩,⟨Z2167,(R Z5730 u102 102),Z2167,Z2167⟩,⟨Z3229,(R Z6554 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z387,(R Z4636 u117 117),Z7454,Z387⟩,⟨(R u91 Z1378 91),(R Z5230 u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2393 126),(R Z5858 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩,⟨⟨Z654,(R (R Z4834 u76 76) u117 117),Z7653,Z654⟩,⟨(R u65 Z1698 65),(R Z5520 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6130 u28 28),Z2665,Z2665⟩,⟨Z3715,Z6856,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4072,Z7033,(R u65 Z25 65)⟩,⟨Z940,Z5001,Z940,Z940⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,(R Z4400 u93 93),Z7232,Z267⟩,⟨(R u7 Z1146 7),(R Z5133 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2215,(R (R Z5757 u107 107) u117 117),Z2215,Z2215⟩,⟨Z3321,(R Z6594 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z440,(R (R Z4667 u48 48) u112 112),(R Z7499 u116 116),Z440⟩,⟨Z1464,Z5253,Z1464,Z1464⟩,⟨Z2507,Z5982,Z2507,Z2507⟩,⟨Z3545,Z6770,Z3545,Z3545⟩⟩,⟨⟨Z692,(R Z4862 u76 76),Z7714,Z692⟩,⟨Z1741,(R (R Z5540 u93 93) u102 102),Z1741,Z1741⟩,⟨Z2729,Z6188,Z2729,Z2729⟩,⟨Z3778,Z6887,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4133 u84 84) u93 93),Z7069,(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R (R Z5029 u48 48) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3079,Z6452,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z311 7),Z4452,Z7282,(R u7 Z311 7)⟩,⟨Z1194,(R Z5152 u84 84),Z1194,Z1194⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5795 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3373,Z6652,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4740 u76 76) u102 102),(R (R Z7529 u28 28) u116 116),(R Z514 u27 27)⟩,⟨(R Z1579 u27 27),Z5275,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2582 u58 58),(R Z6024 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3596,Z6802,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z7748 u28 28),(R u7 Z723 7)⟩,⟨Z1790,(R Z5565 u93 93),Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6254 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3823,Z6910,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4187 u84 84),(R Z7105 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5060 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5703 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3181 62),Z6502,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4568,(R (R Z7360 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨Z3428,Z6716,Z3428,Z3428⟩⟩,⟨⟨Z606,(R Z4774 u76 76),(R (R Z7595 u28 28) u116 116),Z606⟩,⟨Z1646,Z5301,Z1646,Z1646⟩,⟨Z2629,Z6076,Z2629,Z2629⟩,⟨Z3649,(R Z6819 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R Z4915 u84 84),Z7776,(R u1 Z814 1)⟩,⟨Z1833,Z5592,Z1833,Z1833⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6311 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3866,Z6940,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u76 76),Z7002,(R u1 Z13 1)⟩,⟨Z897,(R Z4977 u93 93),(R Z7832 u116 116),Z897⟩,⟨Z1879,(R (R Z5633 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6370,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z194,(R (R Z4379 u93 93) u102 102),(R Z7200 u116 116),Z194⟩,⟨Z1125,(R (R Z5114 u84 84) u93 93),Z1125,Z1125⟩,⟨Z2177,(R (R (R Z5736 u48 48) u102 102) u112 112),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R (R Z6562 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4647,Z7468,(R u1 Z404 1)⟩,⟨(R u91 Z1385 91),(R (R Z5240 u48 48) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R Z5871 u117 117),Z2415,Z2415⟩,⟨Z3509,Z6751,Z3509,Z3509⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4842 u48 48) u76 76) u112 112),Z7674,(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5524 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6144,Z2674,Z2674⟩,⟨Z3733,(R Z6867 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),(R Z7043 u28 28),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R (R Z5008 u102 102) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1990 7),(R Z5662 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6420,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R (R Z4407 u93 93) u117 117),Z7244,Z287⟩,⟨(R u71 Z1161 71),(R (R Z5138 u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z5767,Z2246,Z2246⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),Z4676,Z7505,(R u26 Z456 26)⟩,⟨(R Z1472 u30 30),(R Z5258 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z6783 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z701,(R Z4867 u76 76),Z7722,Z701⟩,⟨Z1754,(R (R Z5547 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2740,(R Z6196 u28 28),Z2740,Z2740⟩,⟨Z3786,(R Z6891 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4140 u84 84),Z7074,(R u65 Z63 65)⟩,⟨Z1027,Z5035,Z1027,Z1027⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5687 u48 48) u112 112),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6462,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4484,Z7294,(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R Z5159 u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2297,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2297,Z2297⟩,⟨Z3382,Z6672,Z3382,Z3382⟩⟩,⟨⟨Z547,(R (R Z4747 u76 76) u117 117),Z7551,Z547⟩,⟨(R u91 Z1597 91),(R (R Z5285 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2596,Z6040,Z2596,Z2596⟩,⟨Z3611,Z6806,Z3611,Z3611⟩⟩,⟨⟨Z775,(R (R Z4890 u76 76) u117 117),(R Z7755 u28 28),Z775⟩,⟨Z1814,(R (R (R Z5570 u48 48) u93 93) u112 112),Z1814,Z1814⟩,⟨Z2837,Z6268,Z2837,Z2837⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4203,Z7124,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5065 u84 84),Z1079,Z1079⟩,⟨Z2136,(R (R (R Z5710 u48 48) u102 102) u112 112),Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6512,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4590 u107 107),Z7400,(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5182 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2345,Z5837,Z2345,Z2345⟩,⟨Z3441,Z6720,Z3441,Z3441⟩⟩,⟨⟨Z620,(R (R Z4780 u76 76) u117 117),Z7627,Z620⟩,⟨(R Z1656 u128 128),(R Z5308 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2637,Z6100,Z2637,Z2637⟩,⟨Z3658,Z6830,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z830 1),(R Z4923 u93 93),Z7797,(R u1 Z830 1)⟩,⟨(R Z1843 u40 40),Z5597,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2938 57),Z6318,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3875,(R Z6949 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4028 u76 76),Z7018,(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z4989,(R Z7840 u116 116),(R Z913 u84 84)⟩,⟨Z1894,(R Z5639 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4390 u93 93),Z7209,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨Z2187,(R Z5742 u102 102),Z2187,Z2187⟩,⟨Z3257,Z6570,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4654 u48 48) u112 112),(R Z7477 u116 116),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),Z5245,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2426 u48 48),Z5964,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3519,Z6756,Z3519,Z3519⟩⟩,⟨⟨Z682,(R (R Z4849 u76 76) u102 102),Z7684,Z682⟩,⟨Z1723,(R (R Z5528 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2681,Z6160,Z2681,Z2681⟩,⟨Z3739,(R Z6872 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4100,Z7055,(R u65 Z33 65)⟩,⟨Z974,Z5016,Z974,Z974⟩,⟨(R u7 Z1996 7),Z5666,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6434,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4419 u93 93),Z7266,(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R (R Z5142 u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R (R Z5772 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3341,(R Z6622 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z484,Z4704,(R Z7512 u28 28),Z484⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5263 u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2548 121),Z5998,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,Z6789,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u76 76) u107 107),(R Z7732 u116 116),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),(R (R (R (R Z5552 u48 48) u93 93) u107 107) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2772,Z6224,Z2772,Z2772⟩,⟨Z3800,Z6895,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7080 u116 116),(R u65 Z67 65)⟩,⟨Z1041,(R (R Z5040 u48 48) u112 112),Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R (R Z5692 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u116 116),Z6472,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4526 u48 48) u102 102) u112 112),Z7301,(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,(R Z5816 u107 107),Z2313,Z2313⟩,⟨Z3388,(R Z6702 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z553,(R (R (R Z4759 u76 76) u84 84) u107 107),Z7563,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z6052,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3616,Z6810,Z3616,Z3616⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4899 u76 76) u117 117),(R Z7763 u28 28),(R Z783 u48 48)⟩,⟨Z1818,(R (R Z5577 u93 93) u117 117),Z1818,Z1818⟩,⟨(R Z2849 u56 56),Z6292,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3854,Z6926,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4226 u48 48) u112 112),(R Z7143 u116 116),Z158⟩,⟨(R Z1098 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2157 u58 58),(R Z5715 u102 102),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3205 126),(R Z6526 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4616 u107 107),Z7420,(R u71 Z363 71)⟩,⟨(R u91 Z1368 91),(R (R Z5189 u84 84) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2354 62),(R (R Z5842 u48 48) u112 112),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3447,Z6731,Z3447,Z3447⟩⟩,⟨⟨Z632,(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R Z7633 u28 28),Z632⟩,⟨(R u1 Z1666 1),(R (R Z5510 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6111,Z2656,Z2656⟩,⟨Z3666,Z6838,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4930 u48 48) u112 112),(R Z7813 u116 116),(R u65 Z847 65)⟩,⟨Z1848,(R Z5603 u102 102),Z1848,Z1848⟩,⟨(R u57 Z2942 57),Z6338,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3879,Z6965,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4036 u76 76) u117 117),(R Z7025 u116 116),(R u65 Z21 65)⟩,⟨Z917,Z4994,Z917,Z917⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5653 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z6398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4395 u48 48) u93 93) u112 112),Z7223,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5752 u102 102),Z2198,Z2198⟩,⟨Z3263,Z6580,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z7488 u116 116),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R Z5249 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z5972,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3525,(R Z6762 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z686,(R (R Z4854 u76 76) u102 102),(R Z7693 u28 28),Z686⟩,⟨Z1729,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1729,Z1729⟩,⟨Z2690,Z6172,Z2690,Z2690⟩,⟨Z3756,(R Z6883 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4121 u84 84),Z7062,(R u1 Z37 1)⟩,⟨Z982,(R (R (R Z5022 u48 48) u107 107) u112 112),Z982,Z982⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5672 u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3055 121),(R Z6444 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4441 u48 48) u112 112),Z7277,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5147 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z5782,Z2282,Z2282⟩,⟨Z3355,Z6638,Z3355,Z3355⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4716 u117 117),Z7518,(R (R Z490 u76 76) u90 90)⟩,⟨Z1568,(R Z5268 u107 107),Z1568,Z1568⟩,⟨Z2573,Z6014,Z2573,Z2573⟩,⟨Z3591,Z6794,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4879 u76 76) u117 117),(R (R Z7739 u28 28) u116 116),(R u7 Z716 7)⟩,⟨Z1773,(R Z5560 u93 93),Z1773,Z1773⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3806,Z6900,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4171 u84 84),(R Z7093 u116 116),(R u65 Z71 65)⟩,⟨Z1049,Z5049,Z1049,Z1049⟩,⟨(R u57 Z2100 57),Z5697,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6492,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4548 u102 102),Z7337,(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),(R Z5171 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,(R (R Z5821 u48 48) u112 112),Z2320,Z2320⟩,⟨Z3422,(R Z6712 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z561,(R (R (R Z4764 u76 76) u84 84) u117 117),Z7584,Z561⟩,⟨Z1638,(R (R Z5296 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2618,(R Z6062 u28 28),Z2618,Z2618⟩,⟨Z3642,Z6815,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R (R Z4910 u84 84) u102 102),(R Z7767 u28 28),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1826,(R (R Z5583 u93 93) u117 117),Z1826,Z1826⟩,⟨(R u120 Z2858 120),Z6304,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3861,Z6933,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,Z4236,Z7159,Z163⟩,⟨Z1105,(R (R (R Z5104 u84 84) u93 93) u102 102),Z1105,Z1105⟩,⟨(R Z2162 u58 58),(R (R (R Z5725 u48 48) u102 102) u112 112),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3209 126),(R Z6538 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4624 u48 48) u112 112),(R Z7442 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1373 91),(R (R Z5224 u93 93) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2367 62),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,Z6736,Z3471,Z3471⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4825 u76 76) u93 93),(R Z7645 u28 28),(R Z650 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5515 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6120,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,(R Z6847 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),(R Z4966 u93 93),Z7820,(R u65 Z854 65)⟩,⟨(R u104 Z1855 104),Z5615,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2946 57),Z6350,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3883,(R Z6980 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3978 u76 76) u84 84),(R Z6994 u28 28),(R u1 Z6 1)⟩,⟨Z877,(R (R (R Z4972 u48 48) u93 93) u112 112),Z7829,Z877⟩,⟨Z1871,(R Z5628 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z6362 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4371 u93 93),Z7191,(R Z190 u84 84)⟩,⟨Z1121,(R (R Z5110 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2171,(R (R (R Z5732 u48 48) u102 102) u112 112),Z2171,Z2171⟩,⟨Z3230,(R Z6555 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R Z7459 u116 116),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R (R Z5231 u93 93) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5859 u117 117),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3503,(R Z6746 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z657,(R Z4836 u76 76),Z7667,Z657⟩,⟨(R u65 Z1700 65),(R (R Z5521 u93 93) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z6132 u28 28),Z2668,Z2668⟩,⟨Z3716,Z6859,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4076,(R Z7036 u116 116),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),(R (R (R Z5005 u48 48) u102 102) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1933,(R Z5658 u102 102),Z1933,Z1933⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,(R Z4404 u93 93),Z7234,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z5759 u107 107),Z2242,Z2242⟩,⟨Z3322,(R Z6596 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4668 u48 48) u112 112),Z7500,(R u26 Z452 26)⟩,⟨(R Z1469 u30 30),(R Z5254 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),Z5984,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6772,Z3546,Z3546⟩⟩,⟨⟨Z693,(R Z4863 u76 76),(R Z7716 u116 116),Z693⟩,⟨Z1746,(R (R Z5541 u93 93) u102 102),Z1746,Z1746⟩,⟨Z2731,Z6190,Z2731,Z2731⟩,⟨Z3780,Z6888,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4134 u84 84) u93 93),Z7070,(R u1 Z43 1)⟩,⟨(R Z995 u28 28),Z5031,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2021 71),Z5682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6454 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4464,(R Z7288 u116 116),(R u7 Z314 7)⟩,⟨Z1199,(R Z5155 u84 84),Z1199,Z1199⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z5796 u48 48) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3375,Z6664,Z3375,Z3375⟩⟩,⟨⟨Z515,(R (R (R Z4744 u48 48) u76 76) u112 112),Z7532,Z515⟩,⟨(R u91 Z1584 91),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2584 u58 58),Z6028,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3608,Z6803,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z7750 u28 28),(R u7 Z725 7)⟩,⟨Z1791,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z6256 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3824,Z6911,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4188 u84 84),Z7107,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5061 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R Z5704 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3182 62),Z6506,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4576 u117 117),Z7377,(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5177 u48 48) u84 84) u112 112),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2336,(R Z5828 u117 117),Z2336,Z2336⟩,⟨Z3430,Z6717,Z3430,Z3430⟩⟩,⟨⟨Z609,(R Z4776 u76 76),(R Z7596 u28 28),Z609⟩,⟨Z1649,Z5302,Z1649,Z1649⟩,⟨Z2632,Z6080,Z2632,Z2632⟩,⟨Z3651,Z6820,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z4916 u84 84),(R Z7780 u116 116),(R u1 Z817 1)⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R u120 Z2908 120),(R Z6312 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3868,Z6942,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4022 u48 48) u76 76) u112 112),Z7003,(R u1 Z14 1)⟩,⟨Z909,Z4983,Z7837,Z909⟩,⟨Z1885,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6374,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4380 u93 93) u102 102),Z7203,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5115 u84 84),Z1126,Z1126⟩,⟨Z2183,(R (R (R Z5737 u48 48) u102 102) u112 112),Z2183,Z2183⟩,⟨(R Z3234 u64 64),(R (R Z6564 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4648,(R Z7472 u116 116),(R u1 Z405 1)⟩,⟨(R u91 Z1386 91),Z5241,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2417,Z5954,Z2417,Z2417⟩,⟨Z3512,Z6753,Z3512,Z3512⟩⟩,⟨⟨(R Z677 u30 30),(R Z4843 u76 76),(R Z7676 u116 116),(R Z677 u30 30)⟩,⟨Z1712,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1712,Z1712⟩,⟨Z2675,Z6148,Z2675,Z2675⟩,⟨Z3735,Z6868,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,Z7049,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5010 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5663 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6422,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R (R Z4408 u93 93) u117 117),(R Z7246 u116 116),Z290⟩,⟨(R u71 Z1163 71),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2250,(R (R Z5768 u48 48) u112 112),Z2250,Z2250⟩,⟨Z3328,Z6614,Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),Z4688,Z7506,(R u26 Z459 26)⟩,⟨(R u126 Z1541 126),(R Z5260 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z5992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6784,Z3563,Z3563⟩⟩,⟨⟨Z702,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z7727,Z702⟩,⟨Z1758,(R Z5549 u93 93),Z1758,Z1758⟩,⟨Z2741,Z6200,Z2741,Z2741⟩,⟨Z3787,Z6892,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u84 84),Z7075,(R u65 Z64 65)⟩,⟨Z1030,(R (R Z5036 u48 48) u112 112),Z1030,Z1030⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5688 u48 48) u112 112),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6464,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4486 u48 48) u112 112),Z7295,(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2299,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2299,Z2299⟩,⟨Z3384,Z6690,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4750 u76 76),Z7553,Z548⟩,⟨(R (R Z1603 u79 79) u93 93),Z5286,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2605,Z6042,Z2605,Z2605⟩,⟨Z3613,Z6807,Z3613,Z3613⟩⟩,⟨⟨Z779,(R Z4893 u76 76),(R Z7756 u28 28),Z779⟩,⟨(R Z1815 u107 107),(R (R (R Z5571 u48 48) u93 93) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,Z6272,Z2839,Z2839⟩,⟨Z3835,Z6923,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,(R Z7126 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z5066 u48 48) u84 84) u112 112),Z1082,Z1082⟩,⟨Z2141,(R Z5711 u102 102),Z2141,Z2141⟩,⟨(R u126 Z3198 126),Z6518,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z7409 u116 116),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5185 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2346,(R (R Z5838 u48 48) u112 112),Z2346,Z2346⟩,⟨Z3443,Z6722,Z3443,Z3443⟩⟩,⟨⟨Z621,(R (R Z4814 u76 76) u93 93),(R Z7628 u116 116),Z621⟩,⟨(R Z1658 u128 128),(R Z5309 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2651,Z6102,Z2651,Z2651⟩,⟨Z3661,Z6832,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R Z4926 u102 102),Z7799,(R u65 Z840 65)⟩,⟨(R Z1844 u40 40),(R (R Z5599 u102 102) u107 107),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2939 57),Z6324,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,Z6953,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u76 76),Z7021,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4990,(R Z7842 u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R Z5643 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z6386,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4392 u93 93),Z7211,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R Z5746 u102 102),Z2188,Z2188⟩,⟨(R Z3258 u128 128),Z6572,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4655 u48 48) u112 112),(R Z7484 u116 116),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),Z5246,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z5966,Z2427,Z2427⟩,⟨Z3521,Z6758,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z7685 u116 116),Z683⟩,⟨Z1724,(R Z5530 u93 93),Z1724,Z1724⟩,⟨Z2682,(R Z6162 u116 116),Z2682,Z2682⟩,⟨Z3741,Z6878,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,Z7056,(R u65 Z34 65)⟩,⟨Z976,(R Z5017 u117 117),Z976,Z976⟩,⟨(R u7 Z1997 7),Z5667,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),Z6436,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4420 u93 93),Z7272,(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R (R Z5143 u84 84) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R (R Z5773 u48 48) u112 112),Z2257,Z2257⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4706,Z7513,(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,(R (R Z5264 u102 102) u117 117),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6000,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3569,Z6790,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u76 76) u107 107),(R Z7735 u28 28),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6226 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3801,Z6897,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4164 u48 48) u84 84) u112 112),Z7083,(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5041 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,Z6484,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4528 u48 48) u102 102) u112 112),Z7303,(R u71 Z325 71)⟩,⟨Z1222,(R Z5167 u84 84),Z1222,Z1222⟩,⟨Z2316,(R (R Z5817 u48 48) u112 112),Z2316,Z2316⟩,⟨Z3390,(R Z6704 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z555,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R Z7564 u116 116),Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5292 u48 48) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6056,Z2611,Z2611⟩,⟨Z3619,Z6811,Z3619,Z3619⟩⟩,⟨⟨Z798,(R (R Z4900 u76 76) u117 117),(R (R Z7764 u28 28) u116 116),Z798⟩,⟨Z1820,(R Z5579 u93 93),Z1820,Z1820⟩,⟨(R Z2850 u56 56),Z6294,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3858,Z6928,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4227 u48 48) u112 112),Z7148,Z160⟩,⟨(R Z1101 u30 30),(R Z5071 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2159 u58 58),(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3206 126),(R Z6527 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4619 u107 107),(R Z7421 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u91 Z1369 91),(R Z5192 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2356 62),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,Z6732,Z3454,Z3454⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4820 u76 76) u93 93),Z7636,(R (R Z646 u79 79) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6112,Z2658,Z2658⟩,⟨Z3670,(R Z6842 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),Z4932,(R Z7815 u116 116),(R u65 Z849 65)⟩,⟨(R u104 Z1849 104),(R (R Z5604 u102 102) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2943 57),Z6340,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3880,(R Z6972 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u84 84),Z7026,(R u65 Z22 65)⟩,⟨Z921,(R (R Z4995 u48 48) u112 112),Z921,Z921⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5654 u102 102) u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R (R (R Z4396 u48 48) u93 93) u112 112),Z7226,Z247⟩,⟨(R u7 Z1141 7),(R Z5130 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R (R (R Z5754 u48 48) u107 107) u112 112),Z2207,Z2207⟩,⟨Z3318,Z6586,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4660 u48 48) u112 112) u117 117),Z7490,(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5250,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u79 79) u112 112),Z5974,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3528,Z6764,Z3528,Z3528⟩⟩,⟨⟨Z687,(R (R (R Z4855 u76 76) u102 102) u117 117),(R (R Z7695 u28 28) u116 116),Z687⟩,⟨Z1732,(R (R Z5534 u93 93) u102 102),Z1732,Z1732⟩,⟨(R Z2691 u56 56),Z6176,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3763,Z6884,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),Z7064,(R u1 Z38 1)⟩,⟨Z983,(R Z5024 u107 107),Z983,Z983⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6446,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4442 u48 48) u112 112),Z7279,(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5148 u84 84) u107 107),Z1177,Z1177⟩,⟨(R (R Z2289 u107 107) u112 112),Z5788,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3357,Z6644,Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),Z4732,(R Z7520 u116 116),(R Z491 u90 90)⟩,⟨Z1569,(R (R Z5270 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2576,Z6016,Z2576,Z2576⟩,⟨Z3593,Z6795,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z4882 u76 76),(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨Z1787,(R Z5561 u93 93),Z1787,Z1787⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3809,Z6903,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z87,(R Z4172 u84 84),Z7095,Z87⟩,⟨(R Z1070 u93 93),(R Z5052 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2102 57),(R Z5698 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4551 u102 102),Z7346,(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2321,(R (R Z5822 u48 48) u112 112),Z2321,Z2321⟩,⟨Z3424,Z6713,Z3424,Z3424⟩⟩,⟨⟨Z564,(R (R Z4770 u76 76) u93 93),(R Z7586 u116 116),Z564⟩,⟨Z1640,(R (R Z5297 u48 48) u112 112),Z1640,Z1640⟩,⟨Z2619,(R Z6064 u28 28),Z2619,Z2619⟩,⟨Z3644,(R Z6816 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4911 u84 84),(R (R Z7768 u28 28) u116 116),(R (R Z808 u79 79) u112 112)⟩,⟨Z1827,(R Z5586 u93 93),Z1827,Z1827⟩,⟨(R u120 Z2859 120),Z6306,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3862,Z6934,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R Z4239 u117 117),(R Z7161 u116 116),Z164⟩,⟨Z1108,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1108,Z1108⟩,⟨Z2163,(R Z5726 u102 102),Z2163,Z2163⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6544 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4630,(R Z7446 u28 28),(R u71 Z368 71)⟩,⟨(R u91 Z1375 91),(R Z5227 u93 93),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2368 62),(R (R (R Z5849 u48 48) u112 112) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,Z6737,Z3472,Z3472⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4830 u76 76),(R Z7648 u28 28),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5516 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6124,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,Z6848,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z856 65),(R Z4967 u93 93),(R Z7821 u116 116),(R u65 Z856 65)⟩,⟨(R u104 Z1857 104),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2947 57),Z6352,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3884,(R Z6982 u28 28),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3996 u76 76) u93 93),(R Z6997 u28 28),(R u1 Z7 1)⟩,⟨(R u26 Z879 26),(R Z4973 u93 93),(R Z7830 u116 116),(R u26 Z879 26)⟩,⟨Z1874,Z5631,Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R Z6364 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4372 u93 93),(R Z7192 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1123,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1123,Z1123⟩,⟨Z2173,(R (R (R Z5733 u48 48) u102 102) u112 112),Z2173,Z2173⟩,⟨Z3231,(R Z6556 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),Z4645,Z7461,(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R Z5233 u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z5864 u117 117),Z2401,Z2401⟩,⟨Z3505,Z6748,Z3505,Z3505⟩⟩,⟨⟨Z661,(R (R Z4838 u76 76) u102 102),Z7669,Z661⟩,⟨(R u65 Z1701 65),(R Z5522 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,Z6134,Z2669,Z2669⟩,⟨Z3718,(R Z6861 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4080 u102 102),Z7040,(R u65 Z27 65)⟩,⟨(R Z943 u27 27),(R Z5006 u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1945 u40 40),(R (R Z5659 u102 102) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨Z269,(R (R Z4405 u93 93) u117 117),Z7241,Z269⟩,⟨(R u7 Z1149 7),(R Z5136 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,(R (R Z5761 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3323,Z6600,Z3323,Z3323⟩⟩,⟨⟨Z453,(R (R Z4670 u48 48) u112 112),Z7501,Z453⟩,⟨(R Z1470 u30 30),Z5256,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2512 57),Z5986,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z6780,Z3547,Z3547⟩⟩,⟨⟨Z699,(R (R Z4864 u76 76) u117 117),Z7717,Z699⟩,⟨Z1752,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1752,Z1752⟩,⟨Z2735,Z6192,Z2735,Z2735⟩,⟨Z3782,Z6889,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4136 u84 84) u93 93),Z7071,(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R Z5032 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),(R Z5683 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6456 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4465,Z7289,(R u7 Z315 7)⟩,⟨Z1203,(R (R Z5157 u84 84) u107 107),Z1203,Z1203⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3376,(R Z6668 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z519 u27 27),(R Z4745 u76 76),Z7548,(R Z519 u27 27)⟩,⟨(R u91 Z1586 91),(R Z5280 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2585 u58 58),Z6030,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3609,(R Z6804 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z758,(R (R (R Z4888 u48 48) u76 76) u112 112),(R (R Z7752 u28 28) u116 116),Z758⟩,⟨Z1797,(R (R (R Z5567 u48 48) u93 93) u112 112),Z1797,Z1797⟩,⟨Z2825,Z6260,Z2825,Z2825⟩,⟨Z3825,Z6913,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4197 u93 93),Z7114,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z5707,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z6508,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4584,(R Z7393 u116 116),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5178 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨Z3433,Z6718,Z3433,Z3433⟩⟩,⟨⟨Z615,(R (R (R Z4777 u48 48) u76 76) u112 112),Z7617,Z615⟩,⟨(R Z1654 u128 128),(R Z5303 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2634,Z6092,Z2634,Z2634⟩,⟨Z3654,Z6822,Z3654,Z3654⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4917 u84 84) u117 117),Z7781,(R u1 Z823 1)⟩,⟨Z1838,(R Z5594 u117 117),Z1838,Z1838⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6314,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3873,(R Z6944 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4023 u48 48) u76 76) u112 112),Z7010,(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4984 u48 48) u112 112),(R Z7838 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5636 u48 48) u112 112),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6376,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u93 93),Z7204,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R Z5119 u84 84),Z1127,Z1127⟩,⟨Z2185,(R (R Z5739 u102 102) u117 117),Z2185,Z2185⟩,⟨(R Z3235 u64 64),(R Z6566 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4650 u48 48) u112 112),Z7473,(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),Z5242,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,Z5956,Z2420,Z2420⟩,⟨Z3515,(R Z6754 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z679,(R Z4844 u76 76),Z7682,Z679⟩,⟨Z1714,(R Z5526 u93 93),Z1714,Z1714⟩,⟨Z2676,Z6154,Z2676,Z2676⟩,⟨Z3737,Z6870,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u48 48) u112 112),(R Z7051 u116 116),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5014 u48 48) u112 112),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6424,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R Z4416 u93 93),(R Z7253 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R (R Z5140 u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2251,(R (R Z5769 u48 48) u112 112),Z2251,Z2251⟩,⟨Z3333,Z6618,Z3333,Z3333⟩⟩,⟨⟨Z462,Z4691,Z7508,Z462⟩,⟨(R u126 Z1542 126),(R (R (R Z5261 u48 48) u102 102) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z5994,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z6785,Z3564,Z3564⟩⟩,⟨⟨Z703,(R (R Z4870 u76 76) u107 107),(R Z7728 u116 116),Z703⟩,⟨(R Z1759 u102 102),(R Z5550 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2744,Z6208,Z2744,Z2744⟩,⟨Z3789,Z6893,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u84 84),Z7076,(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5037 u48 48) u112 112),Z1032,Z1032⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R (R Z5689 u48 48) u112 112) u117 117),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6466,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,Z7299,(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5163 u84 84) u107 107),Z1210,Z1210⟩,⟨Z2304,(R Z5805 u107 107),Z2304,Z2304⟩,⟨Z3385,(R Z6694 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z4751 u76 76) u84 84),Z7561,Z550⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨(R Z2607 u116 116),Z6044,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3614,(R Z6808 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4894 u76 76) u117 117),(R (R Z7757 u28 28) u116 116),(R Z780 u48 48)⟩,⟨(R Z1816 u107 107),(R (R Z5573 u93 93) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2840,Z6284,Z2840,Z2840⟩,⟨Z3839,Z6924,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4208,(R Z7133 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1083,(R Z5067 u84 84),Z1083,Z1083⟩,⟨Z2145,(R Z5712 u102 102),Z2145,Z2145⟩,⟨(R u126 Z3199 126),Z6522,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4595 u48 48) u107 107) u112 112),Z7412,(R u71 Z361 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5186 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2347,(R (R (R Z5839 u48 48) u112 112) u117 117),Z2347,Z2347⟩,⟨Z3445,Z6724,Z3445,Z3445⟩⟩,⟨⟨Z623,(R (R (R Z4815 u76 76) u93 93) u102 102),Z7629,Z623⟩,⟨Z1659,Z5312,Z1659,Z1659⟩,⟨Z2652,Z6104,Z2652,Z2652⟩,⟨Z3663,Z6835,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R Z7801 u116 116),(R u65 Z843 65)⟩,⟨(R u104 Z1845 104),(R Z5600 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2940 57),Z6326,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,Z6955,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4033 u76 76) u117 117),Z7023,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R Z4991 u102 102),(R Z7849 u116 116),(R Z915 u90 90)⟩,⟨Z1897,(R Z5649 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6392,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4393 u48 48) u93 93) u112 112),(R Z7213 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5125 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5748 u102 102) u117 117),Z2194,Z2194⟩,⟨(R Z3259 u128 128),Z6576,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4656 u48 48) u112 112),Z7485,(R u65 Z424 65)⟩,⟨(R u91 Z1392 91),(R Z5247 u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2441,Z5968,Z2441,Z2441⟩,⟨Z3522,Z6760,Z3522,Z3522⟩⟩,⟨⟨Z684,(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),(R Z7690 u28 28),Z684⟩,⟨Z1726,(R Z5531 u93 93),Z1726,Z1726⟩,⟨Z2686,(R Z6164 u116 116),Z2686,Z2686⟩,⟨Z3753,(R Z6879 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u117 117),Z7060,Z35⟩,⟨Z977,Z5019,Z977,Z977⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5668 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4422,Z7274,(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z5774,Z2258,Z2258⟩,⟨Z3352,Z6630,Z3352,Z3352⟩⟩,⟨⟨(R Z488 u76 76),Z4707,Z7515,(R Z488 u76 76)⟩,⟨Z1557,(R Z5266 u102 102),Z1557,Z1557⟩,⟨Z2560,Z6004,Z2560,Z2560⟩,⟨Z3570,(R Z6791 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7737 u28 28),(R u7 Z713 7)⟩,⟨(R Z1764 u102 102),(R (R Z5557 u93 93) u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2780 62),Z6232,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3803,Z6898,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u84 84),Z7084,(R u65 Z69 65)⟩,⟨Z1046,(R Z5043 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2093 57),(R Z5694 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6486 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4536 u102 102),Z7309,(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R (R Z5168 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,(R (R Z5818 u48 48) u112 112),Z2318,Z2318⟩,⟨Z3412,Z6708,Z3412,Z3412⟩⟩,⟨⟨Z557,(R (R Z4762 u76 76) u84 84),(R Z7566 u116 116),Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5293 u48 48) u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6058,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,Z6812,Z3620,Z3620⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4904 u84 84),(R Z7765 u28 28),(R (R Z805 u76 76) u79 79)⟩,⟨Z1821,(R Z5580 u93 93),Z1821,Z1821⟩,⟨(R u120 Z2856 120),Z6296,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3859,Z6929,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4228 u48 48) u112 112),(R Z7150 u116 116),Z161⟩,⟨(R Z1102 u30 30),(R Z5072 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2160 u58 58),(R (R Z5723 u102 102) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),(R Z6528 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4622 u48 48) u112 112),Z7427,(R u71 Z365 71)⟩,⟨(R u91 Z1370 91),(R Z5222 u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2358 62),(R (R Z5845 u48 48) u112 112),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,Z6733,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4821 u76 76) u93 93),Z7639,(R Z647 u79 79)⟩,⟨(R u1 Z1677 1),(R Z5513 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2659,Z6114,Z2659,Z2659⟩,⟨Z3674,(R Z6844 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u117 117),(R Z7817 u116 116),(R u65 Z851 65)⟩,⟨(R u104 Z1851 104),(R Z5606 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2944 57),(R Z6342 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3881,Z6976,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,Z7031,(R u65 Z23 65)⟩,⟨Z924,Z4997,Z924,Z924⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5655 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2964 121),Z6404,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z262,(R Z4397 u93 93),Z7227,Z262⟩,⟨(R u7 Z1143 7),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,(R Z5755 u107 107),Z2210,Z2210⟩,⟨Z3319,Z6590,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4665 u48 48) u112 112),(R Z7491 u28 28),(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5251 u48 48) u112 112),Z1459,Z1459⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z5976,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3531,Z6765,Z3531,Z3531⟩⟩,⟨⟨Z689,(R (R Z4858 u76 76) u102 102),Z7698,Z689⟩,⟨Z1736,(R (R (R (R Z5535 u48 48) u93 93) u102 102) u112 112),Z1736,Z1736⟩,⟨(R Z2692 u56 56),Z6180,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3775,Z6885,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4123 u84 84),(R Z7066 u116 116),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5025 u107 107) u117 117),Z986,Z986⟩,⟨(R u71 Z2016 71),(R Z5674 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6448,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4443 u48 48) u112 112),Z7280,(R u7 Z308 7)⟩,⟨Z1182,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1182,Z1182⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3359,(R Z6646 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4734 u76 76),Z7521,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1574 u27 27),Z5272,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2579,Z6020,Z2579,Z2579⟩,⟨Z3594,Z6797,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7744 u28 28),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z5562 u93 93) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2792 62),Z6248,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3818,Z6905,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4176 u84 84) u117 117),Z7096,Z88⟩,⟨(R Z1072 u117 117),Z5056,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),Z5700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6498,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4562 u48 48) u112 112),(R Z7355 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1235,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1235,Z1235⟩,⟨Z2322,Z5823,Z2322,Z2322⟩,⟨Z3425,Z6714,Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),(R Z4771 u76 76),(R Z7590 u28 28),(R Z572 u28 28)⟩,⟨Z1643,Z5298,Z1643,Z1643⟩,⟨Z2620,Z6068,Z2620,Z2620⟩,⟨Z3645,Z6817,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z4912 u84 84) u107 107),Z7769,(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1828,(R Z5587 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2860 120),Z6308,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3863,Z6938,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z166,(R Z4240 u117 117),(R Z7168 u116 116),Z166⟩,⟨Z1113,(R (R Z5107 u84 84) u93 93),Z1113,Z1113⟩,⟨Z2164,(R Z5727 u102 102),Z2164,Z2164⟩,⟨Z3211,(R Z6546 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4632,(R Z7447 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1376 91),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2380 126),(R (R Z5852 u48 48) u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z7649 u28 28),Z652⟩,⟨(R u65 Z1694 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6126,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,Z6849,Z3712,Z3712⟩⟩,⟨⟨Z864,(R (R Z4968 u93 93) u102 102),Z7822,Z864⟩,⟨Z1859,(R (R Z5621 u107 107) u117 117),Z1859,Z1859⟩,⟨(R (R u57 Z2948 57) u58 58),Z6356,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3886,Z6986,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35390 ok35390)
